import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b6e2c08a0c2b13d7cf573d5a2b18a722813c4ce2b05ec17938845d3250c58b1628ad316a88ff2f685ba16e491624545762ac4ab08a6c428107c9bb108a29a89fc2a026ce27e1ec87b105ac5d210984191048411054827f09f43490cec3360cd427509c423608a0222088414a0520147 else (if page < 2 then 0x9094f0090551b04354ff53f410a53d54f38c2a3028be22ed8b7a2c38ada2a18a180004440c6f3124ccb456515c3330bf02fa0be94314bfa4358bea4990bef4320bf2433524e8c049918b7229f1e087981f2c6143c345f5180900d1804eec181d0ba1818ef817b4ef717f0ff23b6e2ea else 0x5ea50ff5f01021408102d57917be3c9cf263cbd57e3cacf253cb557c5e9a3418c5e2f18b862c78ae62a48a28c1f30296555945708594caea2bd0ae957695d82bc9705575c96825d096755d897125c157418b8625189157018a0627574c629188e316102040e0d594fe0d54354090d4f4)) else (if page < 4 then 0x76a5e3a677d9e26d1db396cd5b346b65acd67ed9e9525949752714985d954a15da14995279766528a3698da235c8c6e3098bfe28e8d9635b8c6a2f48af228d4db170a4dc170d5f0e3648d6a3308c662f38b8e2bb8a9a28c5be16fc49d92795b957ac8d663188bf22f28b8a28b43a10fd else (if page < 5 then 0x846a13654495105439ea1533d4ca53614cb53694cc536d4cd535d4d97a0dfe48119fe17a35fe979f60487a09fe28265e857f9a0454c7531e812522548b12267d8dfb37d31fdf7d59f8e7e3df877e19f1e7c7df177c4df127b25bfc7739bcd78e5bde76d9db56fa9dc8771de2d78b1bd8 else 0x881e1fa82da0b888d6057816a2267fe5ff886ba1aa88ddfc57f11fce865a19588c1f757dd1f7c7dee1667de9e9a7a661a37945e5a794218b77bdc458615c48711dc41855e156711217e6cc1630586d621587961c59cd67459d5ae86b9e1296b9a1278499ae584961248489a09847da08))) else (if page < 9 then (if page < 7 then 0x14a4521146450913a04da12e448b11ca116539986d6181858611184160a182360257de5f3d7c45edd7ad5db57315c716fd5a795e555fd52e50253bd4b0d1a14424f6f3cc0e3b37b4cfc3088af525e06f618d84470d6c24a841e108842e109843220a843a20c842a10d882e110890624e else (if page < 8 then 0x3f60fcf3f14fbd3eccfa83e00d9c365cd8a360cd7c35d4d6c3500bb62ec8bad2ea8ba52e68b8d2e0cb7a2da4b4d2cf8b2d2a58a922a38a8a2a14a7929c0a682968a4b28c8a2528589f323548d223348ca23148bd22c48a7227c88f21bc85d213c82920587f8153054a151c54414f4534 else 0x53814905140df03523ab60cd82d60497f05fb17e65d4d74f5d297475d0960a581d60458055fc57b95c757155c256fd5b15685560557955c5565556553d54654f14525139448511143e50c141b504d20a48151fe47cd1e7477d1d6472d09e426108f420107341ad05c4100fe63f88fdf)) else (if page < 11 then (if page < 10 then 0x7449ca9724dc92694196d63e98203db17bf5ef4e3854b17aa37a150554117935e309ca5c107d21f456e01f415035400ae44eb4ae240553362584f1a254d2b22580f19493095b3c5924a1d8cdec1d6875f379d2c01d78de64ab475d37951b346c4ddc3544d2534907500a0027a09d026e else 0x67c4c3c7369b036c09cce85551391dc8cac1fa0caa44f544775993526ed156a8929f977e6df9985d623188bdf267ca61467c9e2217bea13184c22228859d2c74a1d2774998d17929e3e8321e497eea096790dfb78255dd78205de57da9dde7d96041750defd8335ef9821a07e7bc9ef0) else (if page < 12 then 0x80fd85e615639d8e7239b8e663988e5e3968e563948e4e390769546e7acc5c8776c1a630c5948706de900ed89956e61fa42ecdd196c8d9a9487962a3360ce852cd3168349d2974894b018c61646169cf566a94b452bc33e3b29cc8315dba272c0c437495c997329b04735121574b5267 else 0x32ec55a7ebe1975875f03495da776222006323d82f428910d7c590f644c539433fd6612fe1cb45ebd00659897df25adedd4395f626ef9e28799da2e873c00e1978651004d23d42acfeb52097625b696362a808dc5e9178a5e25702572d7e15ef0031558d839603148583b542558bd331)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8ea16ef37144a72d9dc07236855173ad775748d7a22a74bc145d57fc5dc583772c9cb725d5b69175454f36f12897aa5d3043d44eb76f101831013bf82ed2a7634d8717f20ce460fdcb950cd46373f43e36a28f2e0cf1f767b68fd316fa1bd5de608a635cbd32a888de67b9d956ca5883 else (if page < 15 then 0x67259c17e09abb81f570f835e1fc83020de7681d9d8529d9c07d16ea7889b0d6655f04806a1b0804de6c67619ae667da78805586f6dca0d88365b0b61c19c07b5586e7e89aae6aad8856211b9972f5bab68a61056ab61f361741e481c1d6f613c1242f01cbf6d8dd2f083d84011dc48f else 0x4969cdf2b349381c4c711329c229057c2ac0a502ef6c30b86046020a4a897224e7d3960f84cab32c0ca93694dbe07b81eb0c6929e063d3d60edc3db5a2113f450039c0f683ed06a818e0b181c31bf81c0065db2a7f01b0e74eda906a3d92f797de5e7af20ee6a3a0f18305b6f64b59cc)) else (if page < 18 then (if page < 17 then 0x2dbd22308393125abcbbf2e3e18001ed5615fe9ca16e69c9e3b4dfbc75a81cc2428df3073495d386871c40713c88025f71430df6c7f1c15b72698684d952a57091b266f54f23072e09e04adb9f6e91b9d669dcbb8401c986a360a778f5ba366d994468a9945632a03b87a208e8700c78 else 0xfa5f1037097a1067143438d0f68154c95f182d78454f953f16e01ea39689408e988905784acf15616b059943707309abd0a3816403881638ea522a4f245df5dbc5cf17382c50d4de370659624569979c86f95cd3fb56385b0548448fd0ad55956fe569108272f1092485185b421175e) else (if page < 19 then 0x49a1dad61257f551004a611d481922fddd350750755a89c9b61317fb47dcda36ea409001693a00f7c3ac062cc770800cbc40307140c70c3636d87bb16fcace0b00ad00ef82f80fec3cd0e14f202f25d0d0e8935807bc2737ab8dc41724a9c48808fb674522e24cc5d00695e7a03910fa else 0x319031837d436409ec35c31f818c24c4da80d9c37423b0963249c1d237d82cc180c3124cc85ef72981e217e493052940f31c1c1cf1e18efe326ce1b17c0db036bc28a0a2c9091e650e206a52961c7c8f21c143b00c58aa840652956729c024ae1da680e876875956e123c5d6207dc8e1))) else (if page < 23 then (if page < 21 then 0x2408c565f881135e18f7215c064424b4c610234c5930814ea5e1d1261240c1132591f40f4c38c58c97803224c991c8cdba448d12407a5b273c14c6332454bc4fece3c30bc1036cbd3ea4f9ded724403717a81b2c8541cdd43ccb4e7d4577d0d7c36b2564c3844b059943451410e8128a else (if page < 22 then 0x725165a72cd75d4c5521159145a90dcd3cd1881cff7399b6815bc0b17311cc16d8406c0b68077743dd2082e9d1046246485254c154aa1b5f0db5cfe486dcee487c07c48843c858fc30572d8c046d91ce848696d20ef42d62b7816a751a18e0c4da1952252107275cde3db9baf7a89cb8 else 0x691c974c610b8745870c04493194090c2745ed3200e413f44bf95d94fe93f02ff93484e1cc75454929f3c45fdb60d88d97b9dee68029af46eb51846bccbbe2a69edc3c4054e381d77e6e55a165fe5ed44618f1245cd1647420f0f673dd097d0d7f66bc51724ec518073a5cf031b40aa)) else (if page < 25 then (if page < 24 then 0x3359cd12f754ad741dd0a6191b3252f89190ec94c0411406e01bd5f972950dd5b5165b488930e498406b08503910b217340159cd274552245965ba8590c478020121640b979a3c216444c6dba16bc83aa43793c1437cefd437062b6d956f10e0110788795fb2815ba54865455183c613 else 0x3c243994630c2a0e2437f031c37a31fc5c7156493770e0eda70e9da48014aeb25b518e80208eb801030d30f8db236c529c52501bb2418ee936e090549448f8475d82e84721483375314484d83e01c54585158b4033ad17d53052b74ecca65522c1ce2339ee12f953475dfd317271931a) else (if page < 26 then 0x72b162958ad61948a221c0dd457763102ed18ec63c3135cdc300c7f9289a0470e390e70d9496c3284405833d01d3139d3481e4ce94fb93ed2a616112cbdb2856ec7dd2e7085f2f14b6b18f58cf7d85ffc7fedf5086a0d22348caf986a5ff5800e210671db2e7da57ed751c37d071d11d else 0x23ae06c057a30c88aa30d548c16093af588c567159837e7aa0b70294050c18b5b60335cb6c589d3102ab948d16c8bc816cd62c30b14b8728893b6ecd31357d019a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x34bc05501511082744f2023b88272af892157740b802e438045945a5405d22302a58da4eb0b0e4c6d31d7468c1934293204860c8a4e0169f2538b27173d67f0db00560f592ec488169e53c85f73cf1b87175c087073c4305a554f7338ccf40e591870ea95af19345e70e5169a18e0647 else (if page < 2 then 0x303586b17b4b1810c8afe4bce43690da4366ca820890da436199a43690d966f90d83c117add431919126195d1f690d944a247a4364afa43674924362f1146644a0508146865e4a74582165062d440d487081d5072a1c3a817916993385c2590d9d400000f5f19203a117546653dac5d6 else 0x33883a06c26436322c3873d4941790d85f53279a2590da43690da4363230f8b90d9c24257e43690d84f190d9d6390d8c3890d834a90d936d4cb64364ca934b4d7d48876ad64962dd64a212952d5330989706c4c234c91792f2c5842ee0ce40e215ef0ea56cb338186c596112d59ae436)) else (if page < 4 then 0x90da43690da43690da43690d820690da43690da43690da43690da43690da43690da43690da436343643690da43690da43607b243690da43690d9a4c90da4366d0a43690d9c1490d94fa90da43690da43690d88cf53e1d8b33c81ef90da436542243690da43690d83a2623a43690d9361 else (if page < 5 then 0x90da43690da43690da43690da436477a43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436597243690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436))) else (if page < 9 then (if page < 7 then 0x90da43690da43690da436230a43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690d8b0790da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else (if page < 8 then 0x90da43690da43690da43690da43690da43690da43690da43690d859d90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43656ba43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436)) else (if page < 11 then (if page < 10 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436063643690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436) else (if page < 12 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else (if page < 15 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436)) else (if page < 18 then (if page < 17 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436) else (if page < 19 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436))) else (if page < 23 then (if page < 21 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else (if page < 22 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436)) else (if page < 25 then (if page < 24 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436) else (if page < 26 then 0x90da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436 else 0x243690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da43690da436)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e12997847e5e111d602f015802f580ec05e02bd602f01680afb01780b40572908eca423329088f103480c40539c06e02f013ee02f013801f7014809c00fb80bc052027c2041010804708104042019c202100c804608084032011c204101080760808403a0118202100e80670810404201fc202100f80460808403e011c202100f80660808403e0198403e019008e1010807c03b0404201f00ec7c2337c07e01f007fe01f00b803ef80fc03e01bfc03e01b007c742331d088f601f00d802fb00f807403719088d700f806402fb807c032017f806402e007820310108046780bc03e00f9e02f008803e7807c02200fbc03e011007fc02200f003cf008803c017f008803c0173405a01d006cd016804401b3403a011006da01d0088036d00e80340173402200d005c9014806401324052011004c900c804401348064022009a4032009003c9008802400f48044012007,0xa7a0a640a4e0a380a0a09dc09ae0981096b0955093f091108e308b60889085c082e080007d207a407760748071a06ec06be069006620634060705d905ab05950567053a050c04df04c904b3048604590443041503e803bc038e03600332030402d702ab027d0251022301f501c7019a016d013f011100e300b50088005b002d0000) else (if page < 2 then (0x144092045004d9028812408b2408e045004e7027812408f8a04d0228017140ca04d022e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c00418204101880870408203d018e0810407e0318203f01c8087f80fc06e01ffc06e02f00ffe03b017807ff01d80dc05ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05f0407e03b00fc101f80ec05f0407e03b01bcec26f3a05d00f807803b01900a803537094cdc2333605b00f8070037019009802d3605b01d807c03801b80c802ddc07e03700bf102080c4023c4082031014c101880a4023c406202d008f102080c405b0406202d008c101880b4053c406202f008f102080c405f0406202f008f101880bc053880bc0520118203101780a7101780b40230406202f016e202f01680a65e12d,0xbc50b970b690b3b0b0d0ade0aaf0a800a510a2209f309dd09c709b1099b0985096f09590943092d08c908650801079d076e073f071006e206b40687065a062d05ff05d105a305750547051904eb04bd048f0479041503ff03e90385032102f302c502970269023b020d01df01b101830155012700f900cc009e0071004300160000) else (0xfe071037819f881bc0d602ffe07103781afe81b409a02de206d02680b7e81c40da02dfa0710368137e81c40da06bf206902480a7881a4092029f207103480a7c81c40d2049f206903280a74819c092029f206903380a7881a40ce049f2071034819ec214fb08506c212db084a6c211fb08476c2119b08447f81840be01fc205f027807ff81840be04fc205f02b813ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b604dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640ae019c205902b8067081640ae049e2061028804788144092011c20510248047881840a2049e205102680470814409a011e206102881370814409e011a204f02480469e141a703380bc050027812808c00ea703380dc05e028013c09400eba04d02280376817409a045a204d02280366812c08a00db2049022802748164092045,0xb140ae60ab80a8a0a5c0a2e0a0009d209a409760948091a08ec08be089008620834080607f007da07c407ae07980782076c0756072806fa06cc069e06700642061405e605b8058a055c052e050004d204a404760448041a03ec03be039003620334030602d802aa027c024e022001f201dc0178011400e600b8008a005c002e0000))) else (if page < 4 then (0xa104f8274133c20dd05082768412208d044d0824411e089cf057827c11f9e0af048823f3c13e091047d7827c12208fcd056827411b9a0ad048823724152099044d48264122089810388184083020790308106040f2071020c081f40c20418103e81c40c30207d03c8106040fa079030c081fc0c20418103f81c40830207f0388186040fe079020dfc2fb7f0bcdfc2c37f0a0dfc26f7f097dfc2237d0b8df42c37d0a0df425b7d08edf4223fc0f606b01dfd03d81ac0b7fc0fa07b01dff03e81ec0b7fc0fa07b035de42e3790b0de4293790a0de425b79094de423b7908cde4223e40ee06902cc081e40ee059f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e2141b884bee212db884a6e2111de06702780bf881bc0ce02f,0x8f808c9089a086b083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf04a90493047d04670451043b0425040f03f903e303cd03b703a103730345031702e902bb02a5028f02790263024d02370221020b01f501c70198016a013c010e00e000ca00b4009e00880072005c002e0000) else (if page < 5 then (0xe9064831c18bce0cf064831f9419a0c5022f2832418a045cd064831408b0006082f81780b80580282020c10508107041620a1020c041820b9020e082e414204180830417a041c105e82840830106082fc083820bf05081070417e0b9020e082fc17a041ff05f82dc13ffe0bf05b82bffc17e0bb05bdf82ec16e0afff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403afa05e02ec1640aa04d00ebfc1ee0bf05bdf02e016e0b2053025806dec0be05c02dc16409601b7b02e016e0b2053025806de20c105882a7c41820b1056e082c415a0a9f106082c415f820b105782a6fc1760af055f582ec15e0abeb05782b4157760af05682aefc16e0af053f382dc15e0a7e705b82a414fce0af054829edc15e0a9053c041c20c1050f08304142091e10608284133820a104c8247841820a104ee0828413a091e10508274133820a104e82670414209f048f0828413e099c1050827c133c20a104f82770414209f04ed0827c13a091,0xcb00c810c520c230bf40bc50b6e0b3e0b0f0adf0ab00a800a510a2109f209c3099409650936090708d808a9087a084b081c07ed07be078f07600731070206ac0656062705d1057b052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107f83ec1bf0107e83d41bbfe0fb07582effc1fa0fb05dff83f41f60ebff07b839c16ffe0f907b82dffc1f20f7073ff83bc19e0aff1077833c15ffe0f1077833fc41de0e7067c041fa0f1076fe83b419a0adf1076833415bfa0f107682b7f41e20ed066fe83b41d60cdfd07883b41d7f20e906482a7c41d20c9054fc83c41d20a9f9074839c153f20e90738327c41d20e7054ff837c19e09fe106f833c13ffe0e106f833ff41ba0cd04efe83841ba09de106e833413bfa0e106e8337e41b20c904cf0834419a091f1070834419be20d10678247841a20cf048e8833c192091f1068833c193c20d106783274419e0cd048f0834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04ecf063823c09f9e0cb047813f4419e08f027f6833418a08ddd066831411bda0dd06683174419a0c5046f6834419a0c5dd068833418b9a0cb0628237b419a0cb062ee83341960c5e906c832418ba20c90628227641a20c9062e4831c18a089,0xcad0c7d0c4d0c1e0bef0bc00b910b620b330b040ad50aa60a770a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f4049e044803f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x67024c12004e00866024c12004c00864024c12004800860024c12004000857024c12002e00856024c12002c0084982400460109c0498240038010980498240030010e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eec8167440a39a04dc9024e3811efc07f7a03db901cd880c6bc05f5602ba9014d3809e9404b420219f00fce8076640332601391008c7803e3401b120098083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083fc1c20c18083fc1e20c18083fc1e20e18083fc1fa0c18083fc1fa0f18083fc1fa0f9,0x80f07d30797075b071f06e306a70678063c060005ea05d405be05a90594057f056a05550540052b0516050104ec04d704c204ad04980483046e04590444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a002700240021001e001b001800150012000f000c00090006000300000) else (if page < 8 then (0x3c015809303800b38015809303000b33815809302700b33015809302600b32015809302400b30015809302000b2b815809301700b3f812607e011fc024c0f0023e004981800479c093027008f3012604c011e4024c090023c0049810004758093016008ff813c09303f007bf013c09303e007be013c09303c007a7812607300f78027812607000f70027812606000f67027812604e00f66027812604c00f64027812604800f60027812604000f5b027812603600f57027812602e00f56027812602c00f7f027012607e00e7e027012607c00e7c027012607800e4e024c0e601cf004e024c0e001ce004e024c0c001cce04e024c09c01ccc04e024c09801cc804e024c09001cc004e024c08001cb604e024c06c01cae04e024c05c01cac04e024c05801c9c049808c039fc09804981f8031f809804981f0031f009804981e0031300930398063c01300930380063801300930300063381300930270063301300930260063201300930240063001300930200062d813009301b0062b81300930170062b013009301600626012602300c4f026012601e00c4e026012601c00c7f024c12007e0087e024c12007c0087c024c1200780084982400e6010f004982400e0010e004982400c0010,0xe4a0e0e0dd20d960d5a0d1e0ce20ca60c770c480c190bea0bbb0b8c0b5d0b2e0af20ab60a7a0a4b0a0f09d30997095b091f08e308a7086b082f07f307b7077b074c071006d40698065c062005e405a8056c0530050104c50489044d041e03e203a6036a032e02f202b6027a023e020201d30197015b011f00e300a70078003c0000) else (0x8e009003dc012007f004801e2803400b14012005e8072dfe07c024c0fc078fc07c024c0f8078f804981e00e7f80f004981f00e1f00f004981e00e1e009303981c3f81c009303f0183f01c009303e0183e01c009303c0183801260730307803801260700307f033812607e0277e033812607c0277c033812607802767024c0e604ef0067024c0e004ee0067024c0c004efe066024c0fc04cfc066024c0f804cf8066024c0f004ccc04981cc099c00cc04981800999c0cc0498138099fc0c804981f8091f80c804981f0091f00c804981e0091900930398123c01900930380123801900930300123381900930270123301900930260123f818009303f0103f018009303e0103e018009303c01030012607302078030012607002070030012606002066030012604c0206403001260480207f02d812607e01b7c02d812607801b7802d812607001b7002d812606001b6702d812604e01b6602d812604c01b6402d812604801b6002d812604001b57024c0e602ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002ec0057024c08002eb6057024c06c02efe056024c0fc02cfc056024c0f802cf8056024c0f002c,0xde80dc70da80d8a0d690d480d300cf40cb80c890c4d0c110be20ba60b6a0b2e0aff0ac30a870a4b0a0f09e009a40968092c08f008b408850849080d07d107950759072a06ee06b20676063a05fe05c205860557051b04df04a30467042b03ef03b30377033b02ff02c302870258021c01e001a40168012c00f000b40078003c0000))) else (if page < 11 then (if page < 10 then (0x1660939b049cb824e541272608b93043c98217e81e40ebbc0d602bf606d035ef03681af7819c04fbc0ce047ee06f033e502280976819408ba40ca045e6065ce065be05b00ddf02e816fb815c02f7c0ae017ee05f02bd902b805fa815408b640aa045fa03d00efd02080f6080f403b0407a02d8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea015ea0259402be8057d012f501cf2015e404be80e7300ae6025f4067d80dc067680a404b9808e7011ca023e806402bb007802e58034017b006802fc01a00b,0x6f506e006cb06b606a1068c067706620641062005ff05de05bd059c057b055a05390518050404f004cf04ae048d046c044b042a040903e803c703a60385036403430322030102e102c0029f027e025d023d021d01fc01e801d401c101ae019b018701740161014e013b0128011500f500d500c200af009c007d005e003d001e0000) else (0x3201500980498227881b80d806102f01600a004101680839815c0a8053824ffc19e0a004f824c11d7c0a004f824c11df00e006c83141700a0049f1419a0c9b801e40e206e03401840a00308f017807c02000f806802d6004001840bc05c02800830014209f0498100038018b001e40e206102f01600a0020b802000e206c0340140061f00c004502181080780206f02f814009f04d025b0417604101dd4828013209604a02478a04d024fe83e41ebd60cb055fd83ac157da0eb055f683ac197f60ed075f783b41d7ce0c7053fb839c14fee0e7063f4839c14fee0e9073f2831414bda0e5062f4839418bd60e7eb072f9824f6c127ae093d5049f203501980c80628213f417a09dbd0568277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbb90548267e41820b9c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea0a5f505ede8297d41737a0b9e50548296b41520a5,0xb2a0aee0a720a3609ed09b1095b093808d4087d082607d0076c071506bf0676064705fe05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03c803b3039e03890374035f031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600ad00980083006e0059004400220000)) else (if page < 12 then (0x1c405b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affb80c104e82681330006082b41520a00204001fe0e106e033c19a0a0a002000e204101f00f0070020008c001c20c105f02f01600998801c40c2029010004401c008a001c40c204101f00f0052020e606b032018e086f106782f815e0aa048c041f80f806f833c18009f8003081780b005001f008003e01a0074e80f403e01e00ec05401ad805b8264126091fc076839c1980acfc06782f814009303e007b9418a0bc05c024fb817c0b0057829811df00c805c0264126088e705f02e016e09301b7f03b81c00d0067832818c09302767027813809302701040433c09c04c024c082021fe07c03c0126081020ff03f017c0bc05d824c0750007f83d81ce0e106782fbfc1e20ef072024e000f807083781b80d0064024ff81f00e00498204083c00c804981c40a2011e28394193c507f033019009303f7502b81580ab049f082e01320930447f03f01f00930408107f01f00e00498204083c20cc05e024c05a011006d4024c051fe0cf057827c12740060020008203e01800837017809d0498247f41c209f04e824e800c004001040780380178083c41de0e4067824ffc1bc0c104f8264127fe0e1060827c127bc0a004f824c11d8a0ac05402941277c0b805b82b815009301b554049e082dc082037,0xfd50fbf0f9a0f750f5d0f450f2d0f150efd0ee50ecd0eb50e9d0e850e6d0e310de70d900d1f0cc80c640c000bc40b7b0b240aa70a500a1409d80982094608fd08b4086b07fb07a5075c071306bd0666062a05c6057d0534051104c7048b044f040603bd03670345030902b20276023a01d6019a0151011500d9009d0047002f0000) else (0x7003781800be04f827013409804b00823006102480e0032014008f883b01d00d006782bc15bfc0e006f83681ac0ceee06f033c19a0c6047013b3c17c0b005782a814dfc0fa07a03c813c09a03e01e00df241600a00488238119a00c805802a01400980488230109e20ec07403841a00c105858010006102f017009204501076b08083040f8078f806d03581a80ae03c00ba800c0040010407c03b01c00c3c81d40e405b82a414fd58e06071037819005f7004001c40dc06802680c2f808003e81d00d805c01e7e03901bc0d4066032013805c022eac70303881bc0c804fbf02000fe07d037017807601fcd05e028013a093eac70307201e40e206a034f5638185c01c808003881b80a004901800b7ab1c0c1c807f037819009fd042020f206081f80e4070bc01f40f207102480679c18e0b805802a4149d58e060e4037819009e02ff1076039c1a00cf05802a73c17c09f04d026412c091fc07003741b40d404e70037c1b40d6067027ba81b40cc065822bf81f00f7073035b901680ac054011004801400600257c0e405a02b01500251703901680ac05400943c04401200500180098d8bf20b601b6362fc82b805d7e8ba20ac01665e31a8300081c08dda0e00306d836183580adac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6b03438330099da8e7e0f207801c80e1d58e5a0ea03557e045021810800a0030013441974190048ed60f803c75707901cb8a0ce02071419c0c0e28138081c5060013b8803a,0x11c3114610ef109910500ffa0fb10f420ef90e890e330dcf0d900d3a0cd60c8d0c410bea0b930b240ad80a740a3809df095208f908a00856080d07b4075e070806bf0676063a05fe058f054504fb04b1047f044d041b03e903b703850353032102ef02bd028b0259022701f501a90177011e00ec00c700a2007f005c003900160000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x1d00e07abc1c009303c81680b30007d03a01ac0760300168092e8030414209300f0043fc19e0c005f024c11c04000f78833c17c0af0530246e80260126018ba00930480043f41ca0bc05c02a4127abc12606a0330193c41d40e9064824f8183e012607d03a819ae8027012601cba009e049807b1a02b812609002080c7a083c0126070f804981e00d406603274107c024c0f19a0bb0500274127f80e005e028013a093e0064024c0f205900cff038019c0be057027c126090f905c027012604101080478a0e504982400212c02680f006002d01500938a0b701bfe83841bc0dc0680304141b00b8050026412c094e806ed03881bc0c802fb604800d80210006082f816009d04cf5638185c01c808003881b80a004902080b68007f030810407803801800bc0410007f03e81b80d805e02d813407d0007e83e81e80cd06282f2f008003e81e40ec06801c7e83d41980c806282132015009804482181090007e83d01e20dc056ce02601260900208087f818009304081e7f41c20cc0560274127c5060024c0ca040e283941800930207f83ac17c0bb056824e5c03e01b80c005e02a014803bf01980bc04e824c119d58e060e403c81a80d2029fd07002f0126060016804401b0007883b81d80d0054f883a016e0af05482938a0ac04981940594003c81c408203b00f8047811abc1b40d606a74037681a80cc064ff07b03b81ce0de06d02f8175e20e406a034419e0c504258010006102c013c09202000fda604e0072d30260031c80d40660314152091044c001f00e106e03501a00c80500263b817c0b005782a811d9809c0480234114084,0x12891271122511c21176111310ca10981066101d0fde0fa20f560f240ef20ea60e740e2b0df90dbd0d740d2b0cc80c720c350bde0bbb0b650b1c0ad00aa10a5709ca095908e90892083b07f207a9075f071606da06910654061705ce056a052104c80465041b03d20395033e02ff02c0025d020701a3017e01590103009200490000) else (if page < 15 then (0xe805c02c01520a40447402c01520a60520223e81dc0ec0758328155d80dc068033419408c8003e41ec0f407402e2f808003e81e80d805cff07d03d81dc0de05f4001fe0fa07b03b81bdfa0fa07a03b01b80bc8003fc1f40f607702fbe01c00d906b0350131f00d906b0350190098f807003641ac0d40647003641ac0d406402625006801800a404c008bc02000f20760340163801ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702f81600af055029a000f107703b01d00b08003c41dc0ec0740343c41dc0ec0740340161fc0e006f83681ac09ee806c03401920c60446c02e013209604a0223401600a00488238111a00b0050024411c08c8003c41dc0e806802c3201300900448218109c00c005082781380908003fc1ec0ee06f02fa000ff07d03b81bc0bede050027c1340960476402a01200890430212e01600a90530290111d00b805802a414c0a4a804c02401120860427e03b41d40e406602b3b01780b005682a8119d80bc05802b414808ccc056027011a08a0426602b012008d0450213601700990498247f41c20c104e824f8419e09f0498247a81740ac055822bf41f40f906e0307b01820ad0548232000fd07d03b01b9dac2000fa07b03b81bc07e8c01d40b002000c8022000ff07c83d01ce0d805c7141fe0e705f02e016e0b204b74107e024c0f95f812601d008803400d69c13c09300f71013a093bb056028013a0930486b1049d7e049806402200a004f10126079ba00c1050824c030010ba00c1050824c038010,0x118c114310fa10b11068101e0fd40f8b0f410ef80eae0e650e1c0dd30d8a0d400cf60cad0c640c1b0bd20b880b3e0af50aac0a630a1a09d10988093e08f508ac0862081807cf0786073d06f406ab0662061905d00587053e050204c6048a044e041203d60399034002f6029f023b020901bd018b0168011f010700bb0098004c0000) else (0xa081fc0fa07a03c818407c03c01bc001fa0f406e03341780b8054024ec008003881840bc04d0100076c0080030817809e049010006630069024811407002000c80523006102b80dc04001900a58010006102e015c0a0020e106402e01260290088026300370100064028011003cb80dc03e01800bc04c00b8e017007802000e80500171c03e818404001d00a0033fc19e0be04f826812c08eaf01f80be05a02b013803d0e02700b803c00f005001a9006802c01400920460045e010007903b01d00b0038bf02000fe07a03b01b80bd7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc02000f2074034016007110028008002200e0060022fc08003f81e80dc05e01f4780bc03e010007c03400e9701b806002f015009801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111002800c00400110060023b81820bb05782b411d0007e83d01b80cd056f082f813e09a04b023b701780a004e8268129b80bc04e826812808cdc05002741340940466702b812008f045021bf81800bf05b02b813dfc0bf05d02d815c09e8003841bc0dc0680282020fc07c03c01c00c0bc05002741340940464041fc0fc07c03801810007e83d01d80dc05e70030014209e04c0242b813c090047822810dd00b805802a414c088,0x153014bf144e13ea1386132212cb1274121e11c71170111910c2106c10150fbe0f670f100eb90e620e0b0db40d5d0d060caf0c580c010baa0b530afc0aa50a4e09f709a0094908f2089b084407ed0796073f06e80691063a05e3058c053504de0495044b040203b90370032702de0295024c020201b8016f012500db009200490000))) else (if page < 18 then (if page < 17 then (0x1fc09e049810403d7e41ce0c105f024c06d5f81260450078028013760b705782b412603ad5e09303f81840be054e2839413c09300f71413c09302a807a000fd07083781b00cf066c9824009e01f0078012d38320126048b4e0f004981c3841920a904c824f841920990498247241820a004c824e5804d01e00bc05a02a014c001e20ee06803341820ade2830416e0b2057829812d1803c818408201d00c8023e81e40c20490228074033280340194070030014809a3005801b808003e0190045e00fe079038812406e019bf81d80dc068033811804d1c02e00ec04001f00e8052f808003e81d00c204d016df80fe076038818409e03e8003c41ca0cf06282c2000f907a03601920a9f006002b0126031017fc83c41dc0ec06082a6000f107703a01a00ad9401a0060029007801fe01c00a90500264127f80f80780300126081be01fc0fa07902e00eef008003c81cc0d00388003c41dc0cd0568247b817c0af05502a411db80cd0608274134091bc01f40f206102480a6300580208074032008ff07e83b81bc0c105dc580ac03600f005c00d820ad04e824c123fa0cd04e824c1235a0a004e824c123b00b704c824c111c20cd0568274127fa0f90740360183f20e104e8264127fa0e104e824c119fe0fd07c8334177e20cd05682a413bc20cd04e824c1238209d04c8258111cc0b6054029c10dd40ba05702ac115cc0b6057029c10dc80ac0540294109f00f7073035816dfc0fc07d83a81b5fc0fb0750368175f80f807a83901a90007903b01d00c205e02c0140070020,0x11bd1181113510e910a0105410170fda0f830f3a0f080ed60e9a0e5e0e220dcb0d740d1d0cc60c710c1a0bc30b6c0b150abe0a670a1009c6097c093308ea08a00856080d07c4077a073006e6069d0654060a05c00577052d04f104b50479043d040103c50389034d031102d50299025d022101e501a9016d013100f500b9007d0000) else (0x25c07103700f806e02f014803b1c15c0a8053cb00fa07101d80bc05a024eac70303e81c40da066a0038018008003201600a004401c008d600cc06002b00fa06d02063405702a006e027c680ae05600ec0575f8120010bc01fc0fa07903080dc0337004001c40dc06702480c0023d58e0607f03881bc0c9ac0cba1c50260123570714098048b004782200b804f0264128080030813c07c030010007c0232801c00c00520230047802f812607001b00b80516004001fc0c20570280080033cf8ddbc507c83301800a00498100031d58e0607d036819809b6004001fc0c205b02c008003b1802c012407002000c8050023abc1b40d606a01fc0c205f02a74037681fc0de064027c4009e049018008003201100770833c15e0a004f824fc41d60dc067833411910028013c06002d0100044017100278124060020008801e20050018008002200e002c400a004f01800a4040011003f6a381fc839c16e0b2057825806d7e04001fc0e604f01f4a00d004901800a404c011e060e403901a80cc064b002000fe06102b8124040011b002000c205e02b81240400118003081780b8050018008002200e0065f010007d03a013408a03c006ff83c41c20de066828013b1002780c00400110060023fc1bc0d0067832815e0910276ae070834409c04cd5c1c5032eec06d03581a9ab819804cbf00ac0166ae067013b6103500a9970180040c680b601b63405700bb430320091b641c00da030016b58033819804e0266b006702b809c02ee1066830413a093e2832015c093035019805d8d01ec0b8053024c06dd041fc09303f71415c09302a80bb578380126060,0x12a61242121311bc117010f4109b105c101d0ff80fa10f3d0ef10eb20e800dc10d770d210cbd0ca50c410bf50b910b2d0ac70a7b0a1709ce0985092108ca0873080f07f707a10757070006b4065005ec056f050b04b5045e03fb03bc039703650340031b02f602d102ac02870262023d01fe01bf0180014400ed00a1006f00320000)) else (if page < 19 then (0x5e00fe07d03c812406f9a0bb04f8274133cfc1fc0fc03f01f39f83f81e007e03874107803000e0040ba409e048007802174813009000c0042e9027813001e00c55507002600c0018f106482b4152099aaa0cc06001300815541980ae02600bb57824c0b405602a6482e0140099049c041e20c104981f35783c0126070b6049819406dc0c047bc0be04f824c1234105d01fc0e405e02a00f0076037011008003e01a00900125c0ae03901b80c803e01b80c005e02d00900380097c07c038013809304001f40f406c01e4001c40dc06802680f806002f013003ad80bc05801f00dc04c02000f806401dc00c0052026012008002200e0060022000f207403401840bc05802800e00417809402000f207603400c0052008e006c030017a09e04e026412c020be04b010007d03881bc0d6030016c001e40e8051024811404001900a6801e00e006002d01500a404c00cba04001e808203b01b80c00540208003e81e40ce03701800a40496004001f40c2057010007402f6004001fc0c2058024807c0236003e81c40c2058028008003b10038818406001f00880380196004001f40c205e02c008003b1e02f00f807602000f807401d0007d03081780a001d00c80325c07103580f8076030017803a5c06e01b80c005e02900f803a2004f02480c0052020008803ae008003881b80a004902080a680080038810406e02d010007ff41f20f1068033c18a0b0049c780bc03b010007c02c00ebe02000fe07d03a01340772803c812406002901200223c03e010007c02c00d005c001c20de06c033418a0a09601c40d603b01800b40494003e81c408203e01c00800235fc13809300e63407f83e417c0b804980da820f004001f40e2049022810405a02000e8066000f907b03a01700b005482231a03d817c0b8059025806d80080030817809e04902080f807802000cd8010006102f0160092020008ee02800f806002f013008002200e0044001c20c105e02e01600af04fc6007002000c8058022005e806ed03f81bc0c802f,0x170f16c51689164a160b15cc158d154e150f14d014941455141613d7139b135e132c12fd12e512a911ea114510c7104a0fcd0f520ed50e640df40d830d130ca40c340bd10b6d0b090aa50a4109dd0979091608b2084e07ea0786072206bf0668061105ba0563050c04b50451041f03c6032e02ca027101e70183010700a3004c0000) else (0x14104001c40dc06102f013408a0300104001c40dc06c02800f006002d0120032f012804001e40ec07101c00c0052026f205002480dc06002000f806402200ea003c018007c03a0140088038017f40a004d018008003a014008803a000fa07403081780b605001d8083400c0052026010004401c00c0044001e40c205e028012405202000cc001e40ec07403400c00520260125e02c00f806e02900f806402200ea80340184092030014806402200ebc04901f00ec06e02000f80740338007903a01a00c204101f00f00335008003c812406002901200800334104c01a00b00300148080032008bf82000f207603880e00600290136e01f00ec06002f016809001c00c8003e81e80e8071037014005a0118002080ec07002f016809004000cbe02000fe07d032811407803b9701fc09e03e01b80bc052011fd07203841bc0cf0608264127e40e206102f01240400190045c010007903881b00c2029008c001e40e204901800a4040019fd06683041780ad04e81f008350030014809804001900b00163006102480e006e01f00c80525e05801800a404c02000c80226c0b602080ec06e02600b5c0100071033814005e029b001fc0fa06102781340417103b01c40ce04f024809a5006802480dc05e029008ca00d003701800bc05202494012406e03001780a40491c01d808003a014008802e3803b0100074032011005c7013806102d80ec03a019e284d80ec04101d80dc02d7003f81c40d806802080be20050016808002200e0045e00f207403881840920388e01f409a02d01000740291c02e010407601f00e80663005801b808003e01900a4780bc04101b807c03200e9601b008202f01680900191c030815407602000f8076e007d03881a00a0041016de00fa0790388160092038f907882c01520a40447883341760ad0520246d303e419209302080e7f41c20d904e8268133ee0f107483581920b68c016008201d00c805be41920a9053026412d7803f81e40d006102bc600b003700f8074033920c506082741320969400dc05e02d01480223805c0208074034019,0x17c1174316c6164815cc155d14ee147e140f139f132f12c0125011e1117111011090101f0fb00f400ed00e6c0e080da50d430cdf0c7c0c190bb60b520aee0a970a4009e90992093b08e4088d083607df0788073106da0683062c05d5057e052704d00479042203cb0374032b02e20296024d020401ba0171012700dd0094004a0000)))) else (if page < 23 then (if page < 21 then (0xf204902080c005202400e8066e208003c81a00b004101f00c0041c0c1e00720386ae0e280178183c81e00e403801932e02f817209a01d00b80591802c012408201d00c8046fc0fe04001fc0fa06e03201780a8037011007c025a00b005002481180600290100067f01f20f00608104060020afc12e045021810806e01f00c005e0260088013f01f20f00608130082030010702361824c0c205f00fe7031412604e026012008babc12607303275638185c010007d03881900a004f02480c2e803f01c00c10498070021abc12606102f815003fabc2c009304001f40c205e02a0140092020ff07c838018209303000dac014e06702000dc06102f013c092045010003b3810006e030817809e04902280c00400110077703981bc0d6068033c1940c80277e024c0fe07c03881bc0c9abc2c00c8060824c10007d03081780a00480228082e8058019a0c104982000fa06102f0140092020b082000fa074030813408a03c010007402928037819c0700300148092e008003881940a00450185c0100071037019408a03080034010407c03c01800a404c02000477030417c0b705782a411dd00dda17004001c40dc0640280134060029bf82000e206e03081780920450180082c008003081540a004501077034019e0ca063030411c041c680b6057010407f8d016c0ae054009fc0100071037018409204101f00f0052020940114070030014809800bee0e705f02c015e08efe05b02b813c04101fe3605b02b80fe04101ff403981700b605802b81520a4a082d80ec05801f00e006e02000f80662007102480c0040019008803a000c105f02e015a0a90507703ac1820be05782b411d0007f83f01c20da06c035019e0cc064f1417c0b805b82b8150093dda0fe04981c40de064017ff83841820b604980d803da20cd062830415a0a9eac70307303900cc06488030413a09a04c825806002000c004401d2006e02800f806e02f01480800320110076002000c205e027812408203c0178066e810007a02080ec06e03001780b4041d58e0617004001f40e206e02801240610007d03a01c40b802d0100074034011eac7030bf02000fe076032017807602feac7030b803900fa07903881b80a0030dc05e01f00c005e026010007c02c00efe07d03c81d80bc05802080f8076038,0x1a2019be194d191b18f618aa185117fa175516e6169015f61593154714f114bf143213d9138d130012aa1212117b110b10b5100e0f740ee90e920e3b0de40d670d110c840c060baf0b4c0b0d0ace0a4409ed09a4095b090f08ac082e07ca0773071d069f064805ef059905500504047903ef037202f5027501f8017800f8007c0000) else (if page < 22 then (0x10007c83d01e00e006403141700a804c024f8a0e004981fc0be04ffc07002ec14009d049f141ca0e00498182e812603ac680af054827c126036d5e093030817c0a804fcba1c50b0024c10006102f014004001d008df82d304401c209302800c0040019008803b5785f81c809304001fc0f207203701900bc05401f5801000790308178092041008fe83e41e20e4067832418a0ad049fe83e415a0a9049ff038019c0c1050027c12609080030817809a03c00e80640235f825c093037013c07c03001780980099e0be050027c1279e0c1057828013e093fd078839018a0c104f8274126090afc09300f804401e004afc110049814008a030010007c02200cafc093017807c01e0048003e41e20ee072034018a0b0049fe83e41e20e406883141820938003f41e80f1068833418a0bc8003f41e20ee072034018a0b0049df808003c41dc0e4070831418209302080c78185f82f817807201fc0fa07903901900bc05402080f8044012be02000fa0790360170083abc12607f02f815003fd042f00ff07603ac18209304001e40ec06801c6282e01500a004c824c12110038814005202000c804401d00078839019e0c506082b41278d01820af054824c06d00078839019e0c506082a4127fc0f805f02e016e09301b57e049813c03e00f00263407f83e41820b804980db5785fc12608003f81840bc05402800f804001f0076b032e87140c2051027c700b802000e80680190107a83801780a004e824f57824c0be054027807f041780ac05002741260908003c41dc0e406783141600a9049e3405f02bc15209301b6b032e87140ababcafc1c508f024c0bc03e01b808003e01d0074400a004101800a403201100650010006102080f807003000ec600b00380100064028007f405e02dc1640ad0548252000fd07d03b01c20cdcbc5d105d02b010004101780a404000ccd06082e815c0ad0520244115f00c8060827c12208f02601070416e0ae054027c126036f807003141820a004c824f8a0c105f02dc15c0a8049e5c0e2830415c0ac04f824c057f00e4066830415a0a90498247fc1fa0c105f02e01600a0cd060828013a093,0x186517da17901747170a16e8169c165015c31536148f142b13bb137f131c12b9123911fd11b4114410f81078102c0fbb0f580ef40e830df60d280cd10c850beb0b950b310acd0a810a1d09c7097b0922087b082f07e5078e074206ec067b062f05fd056304ff049b044403ee03a4032402c1025e020801b2015b00f50092003c0000) else (0x88014006001d0088038011f00e0064030017009e04e0264127f40be05e024c075d58e066b032e87142e00e404001e40e206e02800c005f0007f83f41dc0e406f02f816e0938c01600920290100064029ac0cba1c5002ff03f017c0bc04980eb5783c012606d033019005bd58e060c004001f40cc04101c00b405402901078037817c0ae04f824c082031fa05f02ec15409a01d5e028013a09a04a02000c205e02800c00400110077f837c1a80b6057010407fabc1fe0be05e02ec12607c01d75639685f01fe0fb05d82000fa05c026e362fc82d815c04101fdd02d815c04101fe3605b02b808203f00fdd02d815c04101f80eef808003e81e80f204d02280f2000fa07903b01840bc05c02480e0041f00cf066830016c0ae056026012608003e81a80d004101f00e00637804001f40f206802c00e2b815809302080c4053e20ec074034019e0b0057f141f00cc064024c0f1c5066032013009300c68833418a0bc05802b41499a0cb06282f01600ad0527883b81ca0d006282c3b41a00cd06403141600a8049824411dc5078834019e0c905b02c015e0ac054024c1237e0b80498104063c506803341600ad054024c12208ebc03f01f00f0064027813009300f5e01f80f807803201380980498200039a20c906282e01600a905278024c12004101880a6f00fe07e03e01900b604982400213605b01fc0f203e01d80e006e026fe05b024c0f20770350193e01900b80548264126091ee074839c1600af0560238115c50780394126070c906282e01600a905302930417e09302080c7c015c09302080c4053e00ac0498240082031f007002b012606002080c6000f106783141820bc05c02c01275c0930480104062029e805c02c015a0a90444001e20ee068032418a0bc05c02c012700078832418a0c105c02d81600ae05682a78a0d1067824c122070f107203401900c505802b4150093048823ab815809304801040635809c049810407be00ae056024c082031ff07c83c419e0c505802a4127f20e90660314152093c004001fc0ec06e02f010407c03c01c008357974023c09e04e024c0bc05402780f8040004,0x184417ed177d1741168d161c15c51593154a14f1145713f413ab130712b1124b11cb117f114310f710ae104a0fcd0ef50e9e0e550dff0db50d6b0d150cbf0c760bf90b610b250ab40a4309c5096f092608b5084407ee0798073506f806a20666061d05d4057e050d04c4047b03fd03720328029e0255021901d0016d0124009a0000))) else (if page < 25 then (if page < 24 then (0x17009e04e024c090041010fe03e018a0bc05c0290127748130090020808403ff80f0060824c1020418003fc1e20e4070833018a0be05b02c01270007f83c41c20cc06282f01700b0049fe83c419e0c5058024c1037c0ae050024c12008ff106082f81620930478106d810004101f00f007003701900c004c01f00ce340bf04781700a604982000fe06e02f010407c01f00c803b4019e0cc06082fc15e09304881071a030417e0360174f024c05e0110078012bf024c05e0110078012000fe06283041780b8058024c0fc070027708324182099049c981fc08002fd5c1c502ae5d0e2824c0fe05f027f141ca0c105d824c06df40c1055024c0750007f03c81d80e806e034017807c03793048013c05e01000780132e96a038a11004e0260126050018004401c00d004dd008802e01380980498140060022008803ae8044017009302800c002200e00672038012606a03301900c15f838a12e06082dc15009303700f805e0110070013f41f20c105c0290127c507f03e01820be05b824f1a03d81820be04980db8a0cf04982440fe05f027e7830417c09f04982478a0e004981c40a204fba00f8070031418209300c0042bf024c09e02f0078013f81f00e605c02dc15c0a804980db5783f01e009303680b758197438a065cba1c50b8024c100071037013c060029d6065d0e281c40a204ffe07e030417c09301d7e03801820bc04e824c123c506783341600ad054024c12208ec6811e06082fc12605e01f008003e01d00c803b0012607f02000bf5785f81c809304001fc0fa06e032015009e03ef8060024c0fe040017f563819ac0cba1c50b802000f2071032013c05e029c004982400fe040017eb032e87140a204f008fe83e41e20dc04e824c12197438a0e004981e40c205d02ce5d2bf071422009302800c004001d008803a4c0fe06f017eae0e2839743840018a0c105e02e0160093038013a500b605702b013809303400a4039fa0dc04e824c1237e417c0af054824c06dfa0f8078030012608002075638185c01c808003c81c40dc04d0180047f41920c005e026412607102000d8062011,0x180917b3175d171116c8163d15bf1569152014ca14331372130212c3127a122e11a311671138111310c7107d10410fc40f6e0ec70e3a0dc70d710cca0c810c2a0bde0b870b3e0af40a8e0a4209d20986095408d40888083f07e9077806de06a2060805bf051804cf0483042d03c7033a030b02e6026601f501b9016d0117008a0000) else (0x5c010007903881b80a0030014de02e00f807602000f807402800ebf00ac05401040630006102f013408a04101f00c005a0290104400c204d01800b40400110074400c204d018008003a0110074501c00c004001900b004401c008002c400a0041016808003a011007500180079030810407c03c0105000fe07102080f80780380100046000c205e02480e0032014008d8010006102e013c09202000cff83c41c20de06e033418209194012406e03001780b4053fe0f1076033c182091cd062830413a09a04cff83c41d80d006783041617c04001f40e806c0268076c008003081780b805000ce3405702a00820318003c41dc0ec0648314161a00b0050024410005c02c010407c03c018008003e01d00cfc83c41d80d006483041617c08e02000fa06c02680f004001d0065041740b604001fc0fa07902080f807603801b80c005e020d5c1c509402d809803001780a40492803c819c07003001780a40497804001f40f206802b80e2f808003e81e40d805b020c001c40dc068028010407803801780a40400110046ae0e285f023808003e81e408203e0180074033ab838a14104001f40f203c01c00c005a029a082000fa07902481140700300148092000fa079024811408203e0180074033c509b017c0ae04101d80de3006102480a404001d00cf141fc0f8064030417c09302400dbb583b01b80c103e01e2000f907b03d01d00e006b032018bac0cba1c50660322e902601200610208087fc1d60be057824c075fe0b805b8298126036f8072038419e0cd064031418009304081e6bf024c09e0110078013c41d00cc06483141800a90498244081e00e0064830016e0990498204081e00ac04f024c08203100f7002781380930208087c01580a80498104063fc0fd07d83a81c20cd06082c015c093020fc02d812604101cf0830416009302080f7841980c104981f009801ce1060824c09a0418c02d813809302c010404001f00c80230417209303c0063f41d60bc05802bc15a0a4a083f81f00b604c024c10007f03881bc0c803e01c00dc06002900fff02d812604101f80eff81f00b604981dc0d4064fd07582f817809301d67027813809302700ec037fe0fd05f02f012603a,0x191718b318441805177b171716b3163715d3156f14fe149b143713d4137d133412eb1295123e11e711a811511093103d0fbf0f000e8d0e290dd20d7b0cd70c3d0bb00b320ab50a5e0a070996094a08d9089a084e080507bc073206e6066905f905a3055a05110487044b040203ac037002f202b602600187013e00e8009f00490000)) else (if page < 26 then (0x4001fa0fa07c838018a0c105e02701270007e83d01cc0e4070033c1900c505e024c09dc5072833812604eee06e833c19a0c6062823809dec0be05b829812c036d6065d0e283962006102480c00320110074a023009801b80c005202600f8064023f60f807203741a80bc05c02c81580a804a02123805c020808003a0140064041f20f10600047f81f20f50600047c81840bc058028010407c03c0180083dc1d40c505e02dc14e093bf02000fe07a037013c08201fba00de05f02ec13e09600e00631a037819e0be04f825805c01c8003fc1fa0f207703901bc0be05bc001c40dc05d028013408a030010004401dd58e0606f032013c05f5006802800c005202400f806402200ee0617807e03e01e0072024806758197438a16004001840bc05802780832e871423e0e406702000fe06e02f01500a004f01f003bfc1f80fa07c03d81c00de067830017d7c04001f40f206102680b680079030810407c03c0180083601820b704f82641290007f83f41f60f907903bc1c80b8ba009c04c024c082021c680b604f010407f8d015c09e02080feaa83f813807e00e7d83c81dc0e607203781ac0d0067832010c04eaaa0ac04f00b003d0007f83c81c80de06082f815e0a904755507803300e004cba40c10508078038018aaa0e004f018003d55415c0980170062e8027803d55418009e020007bf81f80f90600046000f207883a01a80cf06282c01090007903c41dc0e406803341600a9ff07903bc1c80aff207883bc1c80aff2078839019e0cd05d82b4153e40f1077839019f740b4e022ba45a90115d22d3827804401eff07903bc1c80cff2077839019e0af8003e41e20e806c03401700b0f207503981c9f00f007203201700b00548290111fc0f807b835817c0b0057823a000f907a03c41b00b8054f3f07c03c81e00780387a03041700b205682a412910027813406002000e804401d1803c818404001900b00231a02d815008003f81e40e206e02f014007c030,0x167315f5155d152014bd1474144213eb136d12d6127f12421206118a113410d0106a10040f930f090ebd0e400dda0d5a0ca60c290bd20b6e0b250ab40a680a2909ea09ab091408d50857081807cc078d074e072906ea06ae063d05cc0590055404f104b50490046b042c03f003b40350032102b1024e01f701ab015500f1009a0000) else (0xa003c81de0cf06082bc12604802080f80780380180082d80f205e02080f807803801b80c004001f00c803801174038a09303c817809203e01c00dc06002900f806402397438a10006782f816c0af050026012609003c81800bc04e01e00a4041c508002f816c0a004c024c0c004e00c7142000be05e02d815e0a004c024c1200880308138052020f806282c0126081030813808397438a10004982000f206102f013805202000c8046f81780af050024c12004101ef141700af05402801260900277141f80be050024c11008003081380780290100074032011c204d02080f005202000e80640230006102f017009a030010007402200eff07083601a00cf06082830417e0af049810403d980c104e024c0c004100e6603041260900300104021e00e0066024c0c0051008e283041500a004c824c1218a0c105782a01260900270104043980c104f024c0c004100f7141620930275f02f015c0ac04980eb2e87142c009304001c40c2051010007c03bfe0f8078037c126081027010670130093040010407c03701800bc054029010007c023c507802b8130093048013807603001700a404001fba05b02b815809e04e026012609002080c005e029010007c023c507c824c09d9c0ba05702b013c09c049824009c03e01800a4041c20ce06683201820b0057024c122088020c001f20f106483141700b004c824f57858012608003f81840a80500268080033e20e40688314126091be05e02bc15a09301d71419c093032813b1a02d815c0ac01d80a4018008,0x119010de102d0f790e910e130d540cf10c4a0be70b830ac40a5509d80982093908e3088d083707e10771071b06eb06a2061505b20501045c0391036102bd023301c2013500ec00a300660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1701 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9134 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000004800000008002000080000008000000000000000001025101000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9135 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9135 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9135 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9135 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9135 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9135 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9135 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9135 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9135 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9135 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9135 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9135 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9135 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9135 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9135 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9135 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9135 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9135 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9135 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9135 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9135 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9135 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9135 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9135 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9135 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9135 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 37, refAt (1664+i.val)<9135 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1701) : refAt i<9135 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9135, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1701) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9135, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1701
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27300cdc12d40337053900cdc17dc0337089d00cdc17cc03370b1b00cdc3254033705ef00cdc17ac033705e700cdc1bcc0337020700cdc1b940337006500cdc0c8403370ad900cdc170c033705e500cdc0cc403370c9d00cdc21ac0337048b00cdc25740337016b00cdc1f3c03370a6700cdc055c0ff50065809e80196002a006582628019618ea0065869880196006e0065806d80196155a0065801e8332a00730605001cc180c0073001b001cc099400730273001cc09b400730269001cc0db400730d23001cc166c00730d1f001cc344400730537001cc14d400730533001cc1b7400730459001cc0fbc00730387001cc1bfc00730b1b001cc027400730695001cc11ac007305f7001cc29e400730bdb001cc17cc0073089b001cc17bc007305eb001cc179c00730c9d001cc1794007300390032c118c00cb0d3d0032c048c00cb006500cdc23940337019b01a0c0e9c068306c301a0c081c068303c301a0c0f740683001501a0c04f406830a6701a0c2b641161019b81f78066e0a6e019b82998066e0a6a019b836e8066e0dfe019b834a8066e0bee019b82f98066e0bde019b82f58066e0bce019b864e8066e0bca019b804e8066e000e019b80568066e0786019b81018066e07ba019b85338066e15b2019b83d78066e029e019b83ea8066e18b6019b80938066e0266019b830c8189a015b04c50699401961a2200658302801960c060065800d8019604d20065868f8019606da006581398019604da0065822c8019616360065823580196070e006582cd801961a460065801c8019608c600658091801961a7a0065804e801960a72006582e280196192a006581328019609ea00658279801960686006580b6801960e76006585a5801960b82006581d380196025a006584f48019614de00658190801960682006582e1801960cee0065819880196069a0065845c8019602ae0908801cc3444007303ef001cc14dc00730533001cc14d4007306dd001cc1bfc00730695001cc17dc007305f3001cc17bc007305eb001cc179c00730c9d001cc179400730a79001cc181400730603001cc09a400730d1f001cc0db400730273001cc09b400730459001cc2c6c0073046b001cc027400730265001cc12d4007304f7001cc13d4007304f3001cc176c00730c13001cc305c00730905001cc084c007303a7001cc2394007303dd001cc0f0c00730007001cc048400730ad9001cc1224007309f7001cc23dc0073002b03084006e06da001b83018006e0c0a001b86918006e0b36001b86888006e06d6001b829b8006e0a6a001b827a8006e09e6001b82998006e1a4a001b839a8006e1a6e001b82828006e0a22001b81318006e04de001b869f8006e1a82001b800d800e60dba0039822c800e608c600398211800e60dfe0039856e800e618260039834a800e607ba00398226800e611ca00398453800e601720039813b800e6111600398342800e60ed2003981e1800e605820039848d800e61a5e003981a6800e613ce0baa800dc0db400370603000dc349400370d37000dc144400370605000dc098c0037026f000dc166c00370d23000dc13d4003704f3000dc1cd400370505000dc34fc00370d41000dc0cdc0037036b000dc1c24003704f7000dc13f40037001b001cc0fac00730625001cc0dfc00730453001cc1074007305f3001cc027400730007001cc304c007305ef001cc29940073088f001cc17ac007300f1001cc04c40073016f001cc222c007305e7001cc0eec00730c9d001cc122400730a7f001cc20bc007305e5001cc1244007300390032c01bc00cb0a750032c22e400cb09b50032c01940c21001b82cd8006e06da001b83018006e0c0a001b86918006e1a4a001b827a8006e09e6001b839a8006e1a6e001b82828006e0a22001b81318006e04de001b869f8006e15ba001b800d802b6069a00ad8057802b60bde00ad82f5802b60bce00ad8372802b60c0a00ad82cd802b606da00ad8301802b61a4a00ad869b802b604de00ad8691802b609ea00ad8279802b60e6a00ad8282802b60a2200ad8131802b61a7e00ad800d802b6069a00ad8057802b60bde00ad82f5802b60bce00ad8378802b6013a00ad856e802b6198600ad844b802b61a8200ad869c802b6096a00ad868f802b606d600ad80568066e005a019b823b8066e01e2019b84818066e06420c728057c3444015f06050057c180c015f036d0057c1c24015f05350057c14cc015f05f30057c17dc015f08810057c304c015f08e70057c185c015f03430057c1da4123500ad856e802b61a7200ad825a802b609ee00ad827a802b609e600ad82f5802b6112e00ad8661802b60bce00ad8016802b60de200ad804e802b6000e00ad800f802b6193a00ad82f2802b615b200ad8246802b6066200ad8032802b60cea00ad8308802b6066a00ad8247802b610ae00ad83d2802b6093200ad8253802b6091200ad8345802b6154e00ad8682802b6044e00ad80cc802b6006a00ad8056802be015e00a480ccc12d40333019900cdc066c0f9700d903e5c038c0f95048f80188123e0086048f848e81eb2091b05e70246c1bc4091b00070246c0274091b002d0246c12d4091b00ab0246c270c091b00a70246c2bdc091b0d050246c125c091b070b0246c227c091b094f0246c004c0dcd00ab8054802ae01560cf0800fc1234003f048f000fc2384003f00ab00534006e0c06001b856e8006e06da001b86928006e1a6e001b82888006e0c0a001b81318006e04de001b82cd8006e1a46001b827a8006e09e6001b839a8006e0a0a001b869f8006e1a82001b869c8006e096a001b868f8006e09ee001b86a18006e0bde001b82f58006e112e001b86618006e0bce001b83728006e0de2001b80168006e013a001b80038006e1a8a001b86a38006e0642001b800f8006e00360d498481835260c220d4982f283526193a0d49824683526091e0d49847083526015600a68481c166c1207009d0481c12d4120705390481c27241207090306a4c0cc41a9300dd06a4c35240b85) (ReplayFast.packedGroup 3 0x3b8134800ee002a003b809e800ee0336003b801d801c618ea00718698801c6006e007180a7801c6155a007183e8801c609b206fc801dc14dc00770533001dc14d400770695001dc25740077009d001dc0d3c00770337001dc12d4007704fb001dc0c94007704fd001dc0c840077003b0038c15b400e307d10038c0d3400e308d10038c297400e306fd0038c1d7400e303e10038c136400e303d50038c0bbc00e307410038c2ab400e30b1b0038c170c00e3035f0038c01c4034301a101a0c25840683033104fd400ee098a003b80a9800ee02b6003b80a7800ee155a003b8665800ee0f46003b8243800ee00760341823d80d060c6607e280cdc02740337026d00cdc09a4033705c500cdc09940337))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x119001dc00ec03430cb500d0c01c4034305e700d0c17ac034305ef00d0c17cc034305f700d0c2e3403430a5d00d0c066c0343015b00d0c063c0343069700d0c273c03430d0500d0c05dc0c59019b81a78066e0ada019b85ca815a200e306f30038c1b0c0dcd003b8299800ee1136003b808c800ee013a003b81a7800ee04ca003b8139800ee04da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd1f001dc34f400770603001dc099400770273001dc09b400770269001dc0dac00770709001dc17e4007705f5001dc17c4007705ed001dc17a4007700f7001dc03cc0077) (ReplayFast.packedGroup 0 0x1dc0db400770605001dc34440077))))))
def a0 : List (Nat × Nat) := [(13,0x71415e0a8050024c12004e), (15,0xb601f00e006e030014808c02c008), (28,0x71415e0a804982400f004e), (29,0xe282bc14209303c818409c04d0148080030011), (50,0x2000f2061026810406002000f807402200e), (56,0x2e804001820be058024c038018), (85,0x13704c00dc060029013007c032011), (86,0x3081340820290100074032011), (87,0x65d0e284001bc0a004c024c0c004e), (204,0x1e40ee05902080f80780300148090040008), (205,0x197438a16004982000f207103081780a0020), (583,0x23203e018008003e0160088038016008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1f00bbc0db402ef036b00bbc085c02ef06c300bbc081c02ef088100bbc114c02ef03ed00bbc112402ef0d2b00bbc0f5c02ef05f700bbc2c6c02ef001500bbc17cc02ef045f00bbc349c02ef05ef00bbc17ac02ef05e700bbc327402ef05e500bbc2b5c02ef00db00bbc061402ef069700bbc159c02ef0d0500bbc05dc113d01a1827a8068609e601a1839d806860b82039a80cfc1814033f059b00cfc0db4033f060300cfc348c033f001b00cfc09a4033f026d00cfc09cc033f026500cfc00e4033f003b00cfc0424033f009d00cfc0cdc033f04b500cfc347c033f0d1100cfc0dac033f070900cfc17e4033f05f500cfc17c4033f05ed00cfc17a4033f058300cfc13d4033f04f300cfc0d0c033f00ef00cfc03c4033f016f00cfc1cec033f05c100cfc055c033f096f00cfc1bcc033f039100cfc0e7c033f03a500cfc305c033f090500cfc084c033f05e700cfc326c033f0b1b00cfc25c4033f038d00cfc17ac033f062100cfc0e8c033f05ef00cfc2b64033f012100cfc2e4c033f00db00cfc01b4033f018500cfc0364033f08b900cfc31fc033f056700cfc0304033f04e900cfc13ac0cb5015780b78055e13c6015780988055e094e015782548055e16ea015780cf81f1202130d1f0084c1814021306030084c0db40213036b0084c1c24021305f90084c17d4021305f10084c17b4021305e90084c0dcc0213037f0084c23bc021303810084c34a402130c9b0084c2c6c021305e50084c176c021302770084c188402130b330084c0e0c0213086d0084c078c1399003b801c800ee0c0a003b8301800ee0036003b8136800ee06da003b8134800ee0b8a003b8139800ee1a46003b82cd800ee1a3e003b8688800ee06d6003b8384800ee0bf2003b82fa800ee0be2003b82f6800ee0bd2003b827a800ee09e6003b8299800ee1a7a003b801d80426068601098078804260e7601098298804260b82010980848055e06fe015784b98055e1636015785998055e139a03828084c166c0213016f0084c04ac021304b50084c1c24021305f90084c17d4021305f10084c17b4021305e90084c13dc021304f50084c13cc0213009d0084c047c0213000b0084c028c021307d10084c0d2c0213010900abc067c02af019d00abc068c02af07af00abc1e8c02af091f00abc238402af084100abc120402af04a700abc326c02af061100abc19f40c41010982cd8042602de01098095804261062010983e2804260952010981ae8042613c6010983fe80ea20147016f0051c055c014701ab0051c247c014704a903e2400ee06da003b8302800ee1a22003b868f800ee1a7a003b8301800ee04ca003b8139800ee04da003b8134800ee096a003b827f800ee09f6003b801d8028e025e00a380d08028e013a00a380038028e021200a380ad8028e02a200a380d58028e190600a383d48028e0e3200a383ef8028e094a00a383e28028e06be00a386658028e02d600a38051811ee171a047b8486811ee0be605ee8084c18140213009d0084c04bc0213036d0084c344402130d1f0084c34f4021306030084c09b4021302690084c1714021302650084c09cc021303370084c0dac021305390084c13ec021305330084c11ec021305f70084c2274021308a50084c2f6c021308e50084c17cc02130b1b0084c226c021301190084c02b4021305ef0084c1f54021307d10084c17ac0213034d0084c042c021301090245c179c09170cdf0245c2a74091706e50245c061409170a670245c273c14ed047b8097811ee06da047b8302811ee1a22047b868f811ee1a7a047b8301811ee04da047b8134811ee0b8a047b8139811ee06d6047b829c811ee07c2047b85c6811ee12c2047b82f9811ee1126047b8651811ee1636047b858a811ee0bde047b8532811ee068e047b82f5811ee01e6047b8056811ee0faa047b82f3811ee0dce047b852e811ee04060cae81f0c001c07c3012f01f0c05ac07c3012301f0c15a407c30a3b01f0c1f4407c304d701f0c259c07c304d301f0c134407c30c8301f0c067c0ec101a180978068606da01a18302806861a2201a1868f806861a7a01a183018068606d601a18384806860bf201a182fa806860be201a182f6806860bd201a1829b806860a6a01a182998068606fe01a183788068606f601a1858d806860bce01a182b980686166601a181c1806860bd601a181be806860bde01a1807a8068601e601a1808b806860be601a182fb806860d2a01a1837f8068602e601a18684806860ad201a184428068614ba01a182cc825d202e7016b00b9c063c02e701ab00b9c31fc02e7056700b9c1d8402e704eb00b9c13940dd9003b81b6800ee0c0a003b8688800ee1a3e003b869e800ee0c06003b8132800ee04e6003b8136800ee04d2003b825a800ee06d6003b8384800ee0bf2003b82fa800ee0be2003b82f6800ee0bd2003b829b800ee0a6a003b8299800ee0076017381b9805ce06fe01738477805ce0e06017384b9805ce06f60173858d805ce0bca017382f3805ce0d8601738103805ce0ae601738599805ce0706017382f5805ce122a0173864c805ce06fa017380b5805ce0bde01738079805ce022e017382f9805ce0bee0173834a805ce14ba0173837f805ce0336017380ad805ce031e0173854d805ce0ace01738060805ce016a017380b980686110a01a185b182bda0077036d001dc181400770d11001dc347c00770d3d001dc180c00770265001dc09cc0077026d001dc09a4007704b5001dc0dac00770709001dc02740077003b00d0c2994034308e500d0c239c03430b1b00d0c17bc0343096100d0c17ac0343012300d0c179c034306f300d0c01c40343020700d0c1b94034301a101f0c056c07c3034101f0c28ec14b9034181a780d060ada034182b480d06026e06fc80d0c17ac034305e700d0c1b940343036d00d0c181403430d1100d0c347c03430d3d00d0c180c034304ff00d0c13ec034304fd00d0c2a6c0343069700d0c02e403430cc300d0c2bdc0343090d00d0c217c03430ce500d0c08ac0485) (ReplayFast.packedGroup 3 0x9d001fc0c84007f0ad9001fc170c007f0331001fc2724007f003f0521412060912048182ce812060e22048181fc81206005604818682812060f4a0481806e81a5a08f70d1f023dc181408f70603023dc0db408f7036b023dc160c08f70217023dc304c08f70a65023dc2c6c196d021782298085e1636045e80bbc067c02ef060500bbc166c02ef036d00bbc180c02ef0d2300bbc006c02ef026900bbc09b402ef027300bbc099402ef003900bbc00ec02ef010900bbc027402ef0d1f00bbc344402ef01a100bbc15cc02ef037300bbc085c02ef0177023dc114c08f7016b023dc2c6c08bd037382c180dce12de0373860980e7202ef060500bbc180c02ef026500bbc09cc02ef026d00bbc09a402ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e9868f80fa606d603e9838480fa60a7203e9827f80fa609f603e9860980fa6182e03e9848280fa6042603e9853280fa607a603e9847380fa607d20481869581206192a048182f7812060bd6048182f381206193a048182f2812060902048b801f8122e0f5a048b84f88122e01b6048b81988122e01b2048b842f8330a007f059b001fc001c007f) (ReplayFast.packedGroup 1 0x3e982cd80fa60c0a03e9830180fa604d203e9813680fa604e603e9823d80fa602d603e9800380fa6013a03e981b680fa60b8a03e9813280fa6096a))))
def a1 : List (Nat × Nat) := [(29,0x71415e0a804982400c204e), (31,0x2bf03b817c0b005782a0126080034010407802000f806402200f), (81,0x16104001e40b004901c00c0052008), (132,0x1c508002f81780b804982400f206002700a4040010), (171,0xa804001e409203801800a4040019), (185,0x1abc2c209304001e40e206402c0140060029), (187,0xe282bc150093048020009c018), (207,0xe282bc150093048020009c049), (208,0x7c03201700a80498240090018), (267,0x4001c00c506082f01700b004981c00c004e), (416,0x1abc2c009304001e40e206102f014004001d), (441,0x3301820980498180082018), (496,0x357858012608003c81c40c20450148080032011), (500,0x7141c20cc05782a014209304001e40c004e0240080032011), (573,0x38a10006602f0170093038018009c048)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b868a800ee01b2003b8071800ee037e003b8626800ee0d2a003b84b0800ee0dfe003b836e800ee0e26003b8442800ee1896003b80d9800ee13ae003b8278800ee0fb6003b80b881bb200730605001cc347c00730603001cc305c00730c13001cc166c0073001b001cc2c64007304b5001cc34440073036d001cc0dac00730533001cc00e400770527001dc147c00770529001dc14ac00770269001dc098400770af7001dc349400770bf1001dc2a24007706b1001dc15dc00770b59001dc350400770d0f001dc00ec007f0277001fc09ec007f02ad001fc02ec007f0685001fc1684007f087f001fc0d2c007f00d9001fc037c007f01a7001fc2694007f0b31001fc344c0761003b8358800ee1632003b8206800ee1a52003b868980f4a00730605001cc347c00730603001cc305c00730c13001cc166c0073001b001cc2c64007304b5001cc34440073036d001cc1c24007304f3001cc14cc007305c5001cc00e40077003b001fc1034007f0d29001fc1134007f0531001fc223c007f0617001fc0d0c007f0bdf001fc0ac4007f05f3001fc11ec007f0373001fc17bc007f016b001fc016c007f0007001fc00fc021304510084c02fc02130c6d0084c290c021300e30084c069c021303310084c23cc0213094b0084c0d7c110d003f82cd800fe1632003f829c800fe09ee003f827a800fe0b16003f864b800fe0592003f83c1800fe1982003f8151800fe1486003f847e800fe11e6003f8615828d200770039001dc166c00770605001dc006c00770b19001dc12d400770d1f001dc344400770603001dc0db40077036b001dc13d4007704f3001dc09dc0077088b001dc1cec007705c1001dc1ac40077003b001fc00fc02130b8d0084c05dc021308930084c2c6c0213015701cf400fe0b36003f81b6800fe06d6003f813b800fe0c0a003f825a800fe0036003f858c800fe0072003f8688800fe09e6003f827a800fe0e76003f82e0800fe0c06003f8445800fe0d62003f801d800fe0242003f83f8800fe0b8a003f868f800fe182e003f8609800fe007e010980848060601760a6480bbc166c02ef03a300bbc055c0879012182cd804860e12012182fc804860bea012182f8804860bda012182f48048606f6012180ab825ca0213059b0084c05ac021304b50084c1c24021307f10084c00fc0213040b0084c239c021305ef0084c1114021300bf0084c31b402130a430084c038c021301a70084c0cc4021308f30084c252c0213035f0443402ee055a00bb829c802ee09ee00bb827a802ee0b1600bb864b802ee059200bb83c1802ee0b5e00bb814480a92007f059b001fc05ac007f04b5001fc0db4007f036b001fc03bc007f0157001fc0484007f0395001fc1bcc007f0c45001fc179c007f017d001fc0604007f05eb001fc1bb4007f05ef001fc17dc0be5003b8302800ee1a3e003b8301800ee182e003b825a800ee1a22003b81b6800ee06d6003b829a800ee0a66003b829b800ee1146003b836e800ee08b2003b8333800ee070e003b8220800ee1636003b83f8800ee01de003b8235800ee0d8e003b8090800ee02da0c44801cc181400730603001cc304c0073059b001cc006c00730b19001cc347c00730d11001cc0db40073036b001cc14d4007304f5001cc13cc00730533001cc00ac00730277001cc1cec007305c1001cc1da400730039001dc116400770b1b001dc2fe4007705b7001dc346410e100398301800e606da00398302800e61a220039868f800e6182600398015800e61116003982e2800e60a72003980f1800e603a6003985c6800e617c2003982f9800e60bde003982f5800e60bce00398379800e60dce0039801f800e6192e003982d881152005707090015c11340057088f0015c2284005701e30015c2c6c12c1001b82cd8006e1a3e001b83028006e0c06001b81b68006e0b06001b829c8006e1a46001b800d800ae04d2002b8136800ae04e6002b8132800ae0b8a002b801c800ae0076002b8084800ae013a002b8015802ee03c600bb80e9802ee171a00bb810b802ee17c200bb82f9802ee0bb600bb8609802ee042600bb8652802ee0bde00bb82f5802ee0bce00bb8379802ee0dce00bb801f802ee17ea0cb6801fc180c007f036d001fc347c007f0605001fc078c007f0b8d001fc17cc007f05ef001fc17ac007f01d3001fc2f84007f0d11001fc0dac007f0277001fc224c007f0a7f001fc0cbc007f0491001fc2ff4007f089f001fc0b04007f0b47001fc2184007f0d1902d7400ae0c0a002b82cd800ae06da002b8301800ae1a46002b800d800ae04d2002b8136800ae04e6002b8132800ae0072002b801d800ae0212002b804e800ae0b8a002b825a800ae1a3e002b81b5800ae0e12002b829c800ae033e002b80bb800ae000e002b805d800ae068a002b813b800ae14ca002b8473800ae0876002b8436800ae1126002b864a800ae0bde002b860b800ae120a002b8109800ae055a002b82f2800ae171a002b81e8800ae076e002b80b5800ae007e002b8244800ae07d2002b806c800ae01b6002b806e800ae0f5a002b83d2800ae0056071081f4c0f4407d3053901f4c14d407d304f501f4c030407d300b501f4c02e407d30cc301f4c111407d30b7b01f4c16fc07d302c9065e402ee0c0a00bb82cd802ee013a00bb8301802ee04ca00bb8139802ee04da00bb8134802ee1a3e00bb8688802ee0a6a00bb8299802ee0a6e00bb8451802ee0b0600bb829c802ee09fe00bb827d802ee09fa00bb823d802ee06b600bb81f4802ee110200bb8314802ee08a600bb8230802ee1a4e00bb82fb802ee114a00bb853c802ee0c1600bb82f9802ee0bde00bb8240802ee196600bb82cc802ee03ee00bb8233802ee191a00bb85e1802ee0eba00bb8474802ee121a00bb81a6802ee01760c808240c0fb4090308810240c17dc090305f30240c17bc090305eb0240c179c09030c9d0240c17940903059b0240c05ac0903009d0240c2b6409030abf0240c335c090300db0240c1244090306970240c341407f9) (ReplayFast.packedGroup 3 0x3b806c800ee1a22003b8301800ee1756003b82b0800ee0076003f8211800fe00c6003f824982fb20077059b001dc12d400770709001dc14dc00770535001dc14cc00770157001dc2394007708e7001dc1a54007705ef001dc1bfc00770897001dc1c4c00770c4f0442400e60c0a0039868f800e60c060039860b800e61826003982cd800e600360039858c800e6096a00398688800e606da003981b5800e60e12003982fc800e60bea003982f8800e60bda003982f4800e60a6e0039829a800e60a660039801c800ee06d2003b810d800ee04d6003b8133800ee062a003b818d800ee0616003b8692800ee17e2003b8544800ee17fa003b85d5800ee1812003b82bb800ee065e003b843f800ee17f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f82fc800fe0bea003f82f8800fe16b6003f806c800fe01d2003f8609800fe1a22003f829b800fe0a6a003f8299800fe0ac2003f801f8042602ae010984728042611ce0109834a804260bde0109837f80426112e0109844280426005a010980ca826ba007f0b19001fc0e1c007f044d001fc344c007f02c103cf400ee0c0a003b82cd800ee096a) (ReplayFast.packedGroup 1 0x3f8301800fe0e4e003f8302800fe1a3e003f860b800fe0b36003f800d800fe1632003f825a800fe0e12))))
def a2 : List (Nat × Nat) := [(13,0x38a0af054024c12004e), (21,0x10007c033018a0c105e02e01600930408138098041), (28,0xe283841700a804982400c004e), (29,0x1c507f03f017c0b6054024c10004e02600f8078030017808003e019), (31,0x7142000fe07e83d01c20b60540278130093048020009c03b017808003e019), (93,0x2000ff07c03901c20cf066832018a0c1057024c12004e), (144,0x320150098049824010007901c00c0040010), (187,0x3c01900a804c024c10007903800e0060020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa781bb8029e0de200a7858d8029e024200a780978029e0bce00a781c18029e0ae600a782f58029e02d600a781be8029e0bde00a7853e8029e01ea00a7808b8029e0be600a7832f8029e138200a782fb8029e02fa06ec8037c00e400df06050037c1c2400df05f90037c17d400df05f10037c17b400df05e90037c0db400df06030037c099400df0d250037c30bc00df02670037c098c00df02610037c344400df0d1f0037c34f400df059b0037c006c00df0b190037c0dac00df05370037c14d400df05330037c01bc014f05ef0053c17cc014f0bb10053c17dc014f0b8d0053c1a54014f01230053c1bfc014f06dd0053c04bc014f017301f0401be0b36006f8003801be0072006f8302801be0e12006f82fc801be0bea006f82f8801be0bda006f82f4801be06da006f8301801be04ca006f8692801be185e006f8133801be04c6006f8130801be067e006f800d801be1632006f868f801be1a22006f829a801be0a66006f829b801be1146006f846d801be0a72006f82f5801be112a006f82f3801be00de00a7836e8029e08b200a781f78029e08de00a783068029e0dfe00a7858d8029e193a00a7830a8029e0d2a00a782f28029e024600a784528029e14f200a783638029e17c600a784838029e0bb200a7851a8029e00f60bc68037c00e400df06050037c1c2400df05f90037c17d400df05f10037c17b400df05e90037c0db400df06030037c099400df0d250037c30bc00df02670037c098c00df02610037c0cfc00df0d110037c347c00df0d3d0037c166c00df001b0037c2c6400df04b50037c0dac00df01570037c04bc00df005b0037c239400df0a650037c2c6c00df09610037c048c00df016b0037c0f8400df0a7d0037c291c02e5005b827c8016e09fa005b808c8016e015a005b83738016e0f16005b83cd8016e063e005b81a58016e153a005b80a781f420073059b001cc18140073001b001cc2c6400730d1f001cc344400730603001cc0db400730535001cc14cc00730537001cc228c00730583001cc14e400730039002dc2be400b70463002dc104400b70381002dc220400b70629002dc0fb400b70461002dc17dc00b708a5002dc29e400b7060b002dc17cc00b705ef002dc17ac00b705e7002dc327400b705e5002dc2f8c00b7006f002dc098400b70263002dc099c00b70265002dc085c00b70d25002dc078c00b70661002dc25bc00b7005b0053c2734014f08e50053c046c014f0b830053c0614157d006f801c801be0702006f800d801be0822006f8440801be14f2006f81f6801be0bee006f82f9801be0bde006f82f5801be0bce006f864e801be0bca006f85f1801be0a72006f8230801be0c16006f8452801be08a6006f829a801be0a66006f829b801be1146006f8314801be1a22006f8231801be0b36006f8302801be1632006f825a801be1a3e006f8301801be06da006f82c1801be1512006f851a801be146e006f8053801be1966006f856f801be065a006f8134801be04da006f8139801be042e006f8037802be03c600af84e6802be02d600af8330802be12a608e48053c107c014f04630053c12d4014f05830053c013c014f003b0053c0c9c014f05190053c2a2c014f02690053c09cc00df08810037c17dc00df05f30037c17bc00df05eb0037c179c00df05390037c118400df060b0037c14d400df05330037c14dc00df08a30037c18a400df00710037c131400df02170037c078c00df05dd0037c198400df00e703eb400ee12de003b8003800ee005a003b8055800ee014e003b824c800ee092e003b83d2800ee00de07c8801cc006c0073059b001cc181400730603001cc1c24007305f9001cc17d4007305f1001cc17b4007305e9001cc304c00730039001dc146400770511001dc09b400770263001dc09bc00770d41001dc2fc400770577001dc02ec007700af001dc2fec007500af8384802be0bf200af82fa802be0be200af8302802be16b600af858c802be096a00af8688802be0a6e00af829a802be0a6600af8333802be112a00af8317802be06ee00af8203802be0bde00af82f3802be015e0109847380426069a0d44805dc344401770605005dc180c0177036d005dc0dac01770d21005dc21d4017703d5005dc21fc01770277005d400ee0c0a003b8301800ee0072003b8137800ee04c6003b8136800ee0a22003b828c800ee0a0a003b800d800ee0b36003b868f800ee1a22003b81b6800ee0076010980cf8042602e2010880cfc1684033f05b700cfc2fcc033f045900cfc074c08b9017186a0805c6005a01718031805c60e12017182fc805c60bea017182f8805c60c0a017185ad805c60c0601718609805c6163201718688805c602e2019f86948067e089a019f84508067e0156019f80ee8067e1386018185b182bda02e3060500b8c180c02e30c1300b8c344402e3036d00b8c0dac02e3053500b8c14cc02e3027700b8c09ec02e3076900b8c02ec02e3091b00b8c116402e3037f00b8c299402e3034d00b8c008402e3013104f5400ee0036003b8301800ee0072003b8288800ee0e12003b82fc800ee0bea003b82f8800ee0c0a003b85ad800ee04da003b828c800ee04c6003b8137800ee1a82003b868f800ee182e003b82cd800ee1632003b825a800ee1a22003b81b6800ee06d6003b806c800ee01ba003b8071800ee007601718084805c600c601718678805c6070e01718694805c604ee01208084c1814021306030084c304c02130d110084c0db40213036b0084c106c0213041d0084c09dc0213027b005d400fe096a003f8031800fe09260bec801dc006c00770603001dc00e400770511001dc1c24007705f9001dc17d4007705f1001dc181400770b5b001dc098c0077026d001dc2fc400770577001dc14640077026f001dc350400770507001dc141400770d1f001dc305c00770c13001dc166c00770b19001dc13fc007704fd001dc00ec007f0727001fc00fc02130af70084c2dec02130c050084c090c02130c1b0084c0cd402130d290084c345c0835) (ReplayFast.packedGroup 3 0x5330037c0cfc00df02610037c098c00df02670037c099400df05c50037c349400df006f0053c0e9c014f03950053c0dbc014f06f30053c0e44014f039f0053c0e94014f05e70053c326c014f0b1b0053c182c014f05eb0053c1884014f03a30053c17bc014f01230053c17cc014f0b730053c2ec4014f05f70053c2f8c014f06950053c1984014f0b790053c062c014f08ff0053c2f1c072d006f801c801be0c0a006f8384801be0bf2006f82fa801be0be2006f82f6801be0bd2006f81b6801be0c06006f8132801be1a4a006f8617801be04ce006f8131801be04c2006f819f801be1a22006f868f801be1a7a006f82cd801be0036006f858c801be096a006f81b5801be00de00a781bf8029e070e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa782fc8029e0bea00a782f88029e0c5e00a785af8029e0c6200a783308029e16f200a780c68029e030e00a786658029e094609b88037c0db400df06050037c344400df0d1f0037c00e400df0d3d0037c166c00df001b0037c2c6400df06030037c1c2400df05f90037c17d400df05f10037c17b400df05e90037c14e400df05370037c14d400df) (ReplayFast.packedGroup 0 0x29e02d6))))
def a3 : List (Nat × Nat) := [(28,0x38a0a804982400c004e), (29,0xaaa0e005b02600c003e01c00dc060029013008003e011), (31,0x5b020008203e01e00ec06e03001780a403e019), (45,0xba00bc050024c10006102c01340820300148080032011), (55,0x38a0bf054024c12004e), (83,0x1d58e066b032e97e438a0e405b02b810007903881900c205002080c0052020), (93,0x38a10007082b813c093048018009c01e), (192,0x1abc1fe0be05e024c0f803a), (207,0x7f03e018a0b0049820409c041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b869e8046e0c06011b83848046e0bf2011b829c8046e09e6011b82f98046e1542011b867a8046e11ce011b83078046e1a76011b83128046e0b1e011b855e8046e068a011b81598046e18ae011b843b8046e1952011b85668046e0e66011b84428046e131e011b82a881db2021306050084c00e4021300210084c017c021303270084c180c0213001b0084c01bc02130a890084c0db402130d110084c347c02130d3d0084c0d3c0213059b0084c2c64021304b50084c0dac021307090084c14e4021305370084c14d4021304f30084c14cc0213037f0084c0e14021303870084c0ddc021306f10084c1b44021306c50084c04840213060b0084c04bc021300b70084c179c021305730084c17ac0213037d0084c17bc021300f30084c17cc021305f70084c1a54021300730084c0e0c0213068f0084c163c021300af0084c32a402130c570084c09fc021306eb0084c263c021305510084c154c0213076d02de402be0a6e00af8299802be0a6a00af834a802be0dfe00af829c802be0c9a00af84b1802be061200af8189802be032a00af843b802be14020baa8039c0db400e7036b0039c03d400e705eb0039c17bc00e701170053400860c060021800d8008600de002185448008606da00218302800861a220021868f8008600720021869e80086069e002182cd8008616320021825a800860e12002182fc800860bea002182f8800860bda002182f4800860042007381bf801ce070e007381bb801ce0de2007384b9801ce0d8a0073805b801ce0bce0073828c801ce151600738103801ce041a007382f5801ce065a00738134801ce04e6007384ba801ce06e2007382f7801ce16360073854d801ce0be600738550801ce0706007380ad801ce0bee0073868d801ce14ba019a8010c180c0043001b0010c01bc00430a890010c0db4004306050010c344400430d1f0010c00e400430d3d0010c0d3c0043059b0010c2c64004304b50010c14d4004305330010c14dc004308a30010c0184004301090010c01cc004306dd0010c1164004306670010c303c004303a70010c108c004306ff0010c02dc00430a8b0010c081c0043020d0010c1a54004302730010c0f74004303c30010c229400430b1b0010c0084015f0a9b0057c11ac015f00e70057c1b1c11fd007381b6801ce0c0600738302801ce003600738688801ce1a3e0073801c801ce1a7a00738030801ce021200738037801ce1512007382cd801ce163200738039802ba0213059b0084c1c24021305f90084c17d4021305270084c147c021305290084c09a402130d250084c0e54021306f30084c0e4c0213038d0084c004c152500af8302802be00c200af81b6802be1a2200af868f802be1a7a00af81a7802be096a00af8301802be0bee00af853c802be0be600af82f7802be0bd600af844a802be112e00af851b802be0bce00af8379802be151600af8103802be041a00af8372802be17ca00af8373802be153600af8032802be01c600af8472802be02de09ba8039c00e400e7034f0039c347c00e70d110039c181400e706030039c0db400e7036b0039c1c2400e700730057c048c015f01190057c047c015f09610057c239c015f0a650057c17bc015f05eb0057c179c015f06f30057c1464015f0a8b0057c09cc16350073829b801ce0a660073829a801ce0d2a007384ae801ce0dfe00738302801ce007200738030801ce0c060073800d801ce00de00738544801ce06da00738688801ce1a3e0073869e801ce0b360073858c801ce0e12007382fc801ce0bea007382f8801ce0bda007382f4801ce0a7200738192801ce00e600af8137802be04e600af82e2802be1a4a00af85f8802be072a00af8379802be0d1200af81d2802be072e00af82bb802be016e00af82f3802be0c1600af864c802be0bd600af8010802be0bde00af85d8802be154200af8053802be14ba00af8326802be14f600af81b3802be172200af8558802be14e209628039c14dc00e705330039c14d400e706950039c257400e706050039c00e400e700610039c180c00e7001b0039c01bc00e70a890039c0db400e70d110039c347c00e70d3d0039c166c00e70b190039c1c2400e705f90039c17d400e705f10039c17b400e705e90039c14e400e704f90039c13f400e700af0039c146400e7026d0039c0e5400e706f30039c1a2400e7039f0039c0e9400e703970039c2b7c00e700b70039c179c00e7060b0039c326400e705eb0039c008400e705ef0039c2ec400e70aa10039c33d400e700a70039c297400e70a7b0039c2d9c00e70abd0039c345c00e70d1d0039c01cc072500af8301802be003600af8037802be151200af81b6802be0c0a00af8688802be1a3e00af801c802be1a7a00af82cd802be163200af825a802be06d600af8384802be015e010980b3804261762010986818042612be010982f7804261636010984798042612c20109842c80426030e0a468057c0db4015f05c50057c180c015f0d1f0057c09d4015f05370057c14cc015f05350057c1a54015f06050057c0184015f0d110057c34f4015f04b50057c0dac015f0a630057c02bc02130b8d0084c29ec021305f30084c2c6c021305ef0084c103c0213039f0084c17ac02130a370084c1b0c021302070084c179c021306e70084c1b9402130a9b0084c0084021300db0084c019402130b7f0084c002c14c900af829c802be14c600af8305802be0a6e00af8299802be0a6a00af834a802be06da00af8302802be1a2200af868f802be1a7a00af825a802be0c0600af80b5802be015e010982f7804260bd60109844a80426146e010982f3804260cc201098038804260ae2010980c682a6a015f05390057c298c015f060b0057c14dc015f05330057c14d4015f06950057c1814015f00610057c0db4015f0d110057c347c015f0d3d0057c12d4015f06030057c1c24015f05f90057c17d4015f05f10057c2a84015f00a70057c179c015f06f30057c01c4015f02070057c1b94015f0b5b0057c2974015f0a9b0057c056c15e1) (ReplayFast.packedGroup 3 0x6d825a801b606da006d8688801b61a3e006d869e801b60036006d858c801b600be006d80ab801b60212006d8003801b60c06006d8037801b61512006d81b5801b60a72006d827b801b609ea006d8279801b60236006d82f7801b60bd6006d844a801b6112e006d851a801b6146e006d82f3801b6138a006d864e801b60bca006d80b3801b619f6006d822b801b614ca006d8305801b601ee006d808c801b617c6006d8535801b60d4a006d83d7801b609de006d8036805c60d42076280b3c14e402cf04f300b3c14cc02cf0ca900b3c212c02cf035300b3c2af402cf0a4300b3c130c113d011b829b8046e0a66011b829a8046e0d2a011b837f8046e0c0a011b802f8046e06da011b86888046e1a3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd110036c347c00db0d3d0036c0d3c00db059b0036c2c6400db006d008dc09ac02370273008dc258c02370309008dc0c4c02370bf1008dc15dc023704c7008dc28b402370bab008dc34d4023706d9008dc21fc023703b1008dc00fc0765006d829b801b60a66006d829a801b60d2a006d84ae801b60072006d8010801b6025e006d82cd801b60c0a) (ReplayFast.packedGroup 1 0xdb01090036c13d400db04f30036c008400db03270036c1cd400db06050036c00e400db005f0036c180c00db001b0036c01bc00db0a890036c0db400db))))
def a4 : List (Nat × Nat) := [(16,0x38a0a8049824009c018), (54,0x35787141e20a804982400f204e), (57,0x7563819ac0bf21c507202d815c08003c81c40c204d02080c0052020), (87,0x35784041e20c105f024c0f207203801840b005402080f8070037), (132,0x38a0a8049824009c010), (179,0x2fc04001e20cf0628304160093040010407c0300148098040008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc95000cc2fa4003305c3000cc006400b70811002dc14f400b7054d002dc18f41471001982fb800660be6001982f7800660bd6001982f3800660c060019844e80066004200198302800660b360019825a8006606da00198688800661a3e0019869e80066069e001981918006617720019802f80066000a001980ab8006611260019815a8006611ca001981a28006617d2001985de80066195e001980fa800660a72001985c780066192a00198341800660b86001981b58006617860019811180066192200198616800661442001982ac80066016a0019844f800661152001981a6831e2000b05f70002c17cc000b05ef0002c2e3c000b089d0002c0084000b0d1f0002c3444000b06050002c180c000b05390002c0014003301f5000cc325400330019002dc0cfc00b70bbd002dc170c00b703dd002dc330c00b70223002dc02d400b70bc3002dc30b4192100198002800660032005b81ad8016e0a72005b844e8016e171e005b864a8016e0042005b80fa8016e066e005b83018016e0c0a005b86888016e0bee005b82f98016e0bde005b82f58016e0bce005b80368016e0dba005b823a8016e06da005b81a78016e0646005b85dc8016e00be005b829a8016e0a66005b829b8016e1146005b84528016e0c36005b868f8016e1a7a005b82cd8016e096a005b827f8016e09f6005b806c8016e01c6005b802d801be00de010985f3804260846010985e1804260a220109838a8042619220109830f8042614420109852480426092204008037c14d400df05330037c14dc00df08a30037c181400df059b0037c0db400df0d110037c347c00df0d3d0037c0d3c00df06030037c008400df03230037c17dc00df05f30037c17bc00df05eb0037c179c00df0bb90037c017c00df06dd0037c001400df00190037c01b400df035b0037c016c00df04b50037c036400df00e10037c037400df05390037c227400df0b8f0037c325400df01f50037c0fbc00df0c9d0037c179400df06ff0037c0c9c00df0bdb0037c226c00df08a50037c0dac00df06cd0037c01bc02130bbd0084c170c021303dd0084c0cc40213002d0084c299c02130bed0084c15bc021309a10084c1264021304870084c21ec0f49006f825a801be04aa006f8696801be18160472800cc14e40033089d000cc2e3c00330c95000cc0084003301f5000cc347c00330d11000cc181400330603000cc0db400330535000cc14cc00330537000cc228c003308db000cc322400330b11000cc006400df06cd0037c00e400df06f50037c098400df02630037c099c16350039829b800e609ee0039827a800e610220039829e800e60a9a003982a3800e6054e003983a9800e60516063c800cc227400330b11000cc14d400330533000cc14dc003308a3000cc236c00330d11000cc14e400330c89000cc0cdc003305f7000cc17cc003305ef000cc2e3c00330d1f000cc180c003304ff000cc13ec00330be7000cc108c00330bc3000cc174c00330511000cc317c00330715000cc1554192100058301800160c0a00058688800160042000582fb800160be6000582f7800160bd6000582f38001600da0005836e8001606da000581a7800160646000585dc8001600be0005844e800161a3e0005869e800160b360005829a800160a660005829b8001611460005846d800160a720005844a80016000a00198211800660a2200198546800660b0a001986608006604c2001981338006600de0019858d83222000b05f70002c17cc000b05ef0002c2254000b06030002c1814000b0d110002c0084000b05eb0002c179c000b006d0002c0fbc000b0c9d0002c1794000b06dd0002c0db4000b034f0002c0c8c000b0bb90002c017c000b0a790002c2e3c000b08a50002c2274000b0d1f0002c34f4000b059b0002c12d4000b05350002c14cc000b05370002c228c000b08db0002c14e4000b04f70002c13d4000b04f30002c1b34000b08f30002c02dc000b00d90002c037c000b00e70002c06fc000b006f0002c3224000b0b110002c163c000b00390002c0034000b0005000cc239400330611000cc1fb400330901000cc11cc00330c5f000cc0c2400330357000cc2b3400330abd000cc11c400330a5f000cc1004003300190628401be114a006f81ad801be0d8e005a8036c0c8c00db04c50036c130c00db03c30036c1c0400db082502004016e114a005b825a8016e01b2005b85198016e031a005b84728016e022e0a3e801cc02dc00730167001cc09cc00730267001cc258c00730309001cc0c4c00730adf001cc131c00730bab001cc00fc10fd002182cd800861a3e00218688800860c0a002183018008606da0021829b800860a6a002182998008600360021858c8008600720021869e8008600de00218544800860042005b802f8016e0212005b80038016e00b6006d836e801b608b2006d81f7801b60cce006d8211801b60dfe006d8031801b6016e006d834a801b60bee006d8452801b614f2006d82f9801b60bde006d82f5801b60bce006d864e801b60bca006d85f1801b600da01198508804660232011b808f8239200db05370036c14cc00db05350036c1b7400db06ff0036c1a5400db05f70036c17cc00db05ef0036c17ac00db08a30036c236c00db05390036c1b1c00db09010036c322400db04730036c0c2402cd005b80108016e0b36005b80848016e000e005b83028016e0072005b802f8016e0c06005b800d8016e00de005b85448016e06da005b86888016e1a3e005b869e8016e1632005b825a8016e02ae005b80978016e00da005b82fb8016e14f2005b84728016e0be6005b808c8016e015a005b82f78016e0bd6005b844a8016e112e005b82f38016e0dce005b82948016e00b6011b81018046e17ca011b86578046e0f5e011b80188215a00db00390036c008400db012f0036c042400db06050036c017c00db036d0036c344400db0d1f0036c34f400db059b0036c006c00db0b190036c0dac00db006d008dc258402370123008dc0f840237018f008dc291c02e5) (ReplayFast.packedGroup 3 0x9d90084c036402130bd50084c0394021303350367401be00be006f82f3801be0646006f825a801be09f2006f827e801be177a006f8657801be00da006f8380801be0dce006f8294801be104a006f844f801be0f16006f868e801be0922006f818f8276200db0a9b0036c0374130d005b829c8016e0a6e005b827b8016e1922005b831e8016e04fa02a6800cc227400330021000cc17dc0033059b000cc1814003304b5000cc0db400330d11000cc347c00330d3d000cc0d3c00330603000cc0c8c003305f3000cc17bc003305eb000cc179c00330bb9000cc017c00330005000cc055c00330893000cc0ad4003308e5000cc0d1400330b8f000cc14e400330537000cc13dc003304f5000cc07d40033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x107825a8041e112e0107851b8041e00de010781308041e04c6010781328041e0212010783738041e09120107854d8041e027a0107806f8041e02b6010786768041e020e07d08084c166c021304b50084c13fc021304f90084c13cc021305330084c13f4021305950084c20940213078b0084c33bc0213089f0084c0c7c021304c30084c12440213) (ReplayFast.packedGroup 0 0x41e112a0107802f8041e0bd6010782f38041e0b36))))
def a5 : List (Nat × Nat) := [(2,0x357071415009303c018409c030), (12,0x357071415e0a8049818409c030), (16,0x1c5054024c12004e), (28,0x7883b81a00cf06282d81600a8053824c11c04e), (45,0x1dc0ea072034019e0cc064824c11c04e), (54,0x2000c205802080f8070037018007c03a019), (55,0x5f8067830417c0ae049824410006102c010407c03701800bc052019), (131,0xc680f8072033c1820b605702a012609104001840b004d0228104060019), (132,0xbf00f807203041780b8054028013a093048820009a04101f00c005e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d805a805f6034e0cca80b8c17ac02e3033700b8c34b402e30be700b8c29740245016783848059e0c4a016782f98059e0bde016782f58059e020e0167808d8059e02460167844b8059e0a2205be8091c017c024705e70091c0c8c024704b50091c02e40247006d0091c31e4024707010091c1b9c02470825044f4046e0e12011b83128046e0be6011b82f78046e0bd6011b82f38046e0646011b81ea8046e0df2011b80f8815da020f034d0083c2974020f095b01ea403461a2200d1829b803460a6600d1829a80346000a00d1834a803460dfe00d1836e80346069e00d1801080346064600d182cd803461a3e00d18302803460c0600d181b68034606d600d1829c8034603ea00d1864a80346007200d184b08034602d600d180688041e0bde010782f58041e0bce010785dc8041e064e0107808d8041e0b86010780838048e19220123808c8048e0a9a0123813b8048e055e012382bf8048e14720123814681d6a0237012f008dc017c02370337008dc12d40237033f008dc091c02370255008dc093402370d2d008dc2f9c02370af7008dc221402370195008dc130402370a2702eb4041e0a7a010780108041e03ea0107800c8041e1a220107829b8041e0a660107829a8041e000a0107834a8041e0dfe0107836e8041e06da010783028041e1a3e0107869e8041e069e010782cd8041e096a010783018041e09fe0107827d8041e09ea010783418041e0b86010785108041e0aaa010781988041e020e011b84088046e113e011b82888046e0b02011b811d8046e0922011b81af8046e0f9e011b80d182b0a01a3059b0068c344401a305370068c14cc01a305350068c001401a306950068c1bfc01a306dd0068c00e401a309610068c05ac01a305390068c325401a300210068c07d401a300190068c0db401a306050068c347c01a30d3d0068c0d3c01a304b50068c180c01a307090068c160c01a304ff0068c13ec01a304f50068c2ec401a30aa10068c034402370bbd008dc1a0c023705c3008dc0cc402370107008dc046c0247053d0091c30b402470a210091c1554024708110091c1304024705110091c16040247023b0091c0d7c02470ac30091c069c024701a30091c1f3c024704910091c32ec024700530091c02d401b1011b83848046e1762011b86888046e0a6e011b82998046e0a6a011b80028046e0d2a011b837f8046e0dba011b81b68046e0c0a011b868f8046e1a7a011b81a78046e0042011b82cd8046e0c06011b829c8046e09fa011b86488046e0a9a011b808c8046e068a011b833b8046e19f2011b84738046e069a011b84198046e0256011b808e8046e183e011b80b98066a023304f3008cc14cc02330531008cc0ad400b5010783018041e0042010785de8041e1a220107829b8041e0a6a0107827b8041e09ea010783a88041e1786010784088041e0a7a010782a68041e05420107833b818f201a305390068c298c01a3060b0068c14dc01a305330068c14d401a306950068c1bfc01a3033f0068c091c01a302550068c34b401a30af70068c221401a300530068c297401a304c10068c23a401a300d90068c072c15d90039868f800e60c0a00398301800e606da0039801c8034604c200d181318034604ce0b1a801cc0db400730021001cc341c00730539001cc3254007301f5001cc347c00730d11001cc180c00730683001cc170c007300390068c2f0c01a302230068c317c01a30555064840066000a00198010800660b360019868f800661a2200198302800660c06001981b6800660e120019829c8006616460019804f8006612c20019800c803460bde00d182f98034619ea00d1831280346194600d186838034603ea00d182e9803460dea00d1801c80346178600d181118034618be00d182aa8324200330005000cc18140033059b000cc027c00330961000cc347c00330603000cc0db4003305eb000cc31ec00330527000cc006401a305c50068c33ec01a3026f0425400660bd6001982f3800660c0600198010800660c0a0019863d80066105200198373800661a22001981b680066069e0019819180066177200198002800660b360019804f8006612c200198591800660a6e00198299800660a6a0019834a800660dfe0019836e8006606d600198384800660a72001982798006619460019800c803460c4a00d180688041e0a62010784498041e106e0107842d8258a01a306050068c180c01a30b230068c001401a3059b0068c027c01a309610068c17ac01a30c7b0068c006401a304570068c0db401a300210068c341c01a30d110068c0d3c01a303230068c179c01a30bb90068c20a401a306e70068c122401a305370068c14cc01a305350068c1a5401a306ff0068c1b7401a3012f0068c149c01a30d050068c033401a300d10083c12d4020f0d1f0083c0dac020f03430083c2994020f00f30083c04f4020f0107008cc0c84023301f1008cc32bc02330a5d063e4041e12c20107829c8041e1946010785108041e0b86010786488041e0dd6010781118041e0e8e010780578225a0033036d000cc008400330d07000cc14e400330ca3000cc347c00330603000cc07d400330ba7000cc28840033005b0587400160042000582cd800161a3e00058302800160c06000581b6800160a7200058279800160a66000582fb80016113a000585c7800160be6000582f7800160bd6000580028006616460019862c8006618f60019804f8006603ea0019864a80066174e001985108006616220019802d814c2000b06050002c3444000b036d0002c0d3c000b06030002c0084000b03230002c17dc000b05f30002c17bc000b05eb0002c179c000b0bb90002c017c000b0b8f0002c2274000b0d1f0002c34f4000b059b0002c12d4000b036b0002c001400330157000cc04bc003308e5000cc224c003302b5000cc0064020f08950083c041c02330511008cc160402330a8d008cc2a2402330245008cc330402330caf008cc098402330265008cc2bdc02330109008cc1304023306e7008cc04f418a9) (ReplayFast.packedGroup 3 0x87500b3c297402cf012300b3c2f5c02cf089700b3c2f0402cf0c3700b3c217c02cf0ce500b3c0bbc02cf052700b3c1c8c0d0500d1800c803461a2200d1829b803460a6600d1829a80346000a00d1834a803460dfe00d1836e8034606da00d18302803461a3e00d1869e80346069e00d1801080346064600d182cd80346096a00d183018034606d600d18384803460a7200d180688059e1a060167822b8059e0c4a016783058059e0be6016782f78059e0bd6016782f38059e17720167802f8059e02ae016780978059e14ca016780798059e02e2016780838059e0236016780b3805f60246017d8648805f6142a017d844b805f61782017d80b1805f61786017d81af805f6185a017d83b0805f60982))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1f000cc34f40033034f000cc008400330323000cc166c003304b5000cc180c0033036b000cc1c24003304ff000cc13ec003304f7000cc006401a300d100b3c14ec02cf027b00b3c09e402cf0cf500b3c33ec02cf05ef00b3c07d402cf05eb00b3c179c02cf0bb900b3c017c02cf015700b3c04bc02cf043700b3c03cc02cf017100b3c2ef402cf) (ReplayFast.packedGroup 1 0x330d11000cc14dc00330533000cc14d400330005000cc1a54003306ff000cc1b740033036d000cc18140033))))
def a6 : List (Nat × Nat) := [(2,0xd5c1c5054024c0c204e), (12,0x38a0af054024c0c204e), (28,0xe283c41c80cf05782a012604e), (131,0x6af06702f8126091030817c0a804e), (140,0x1dc0ea072033c1980c5049824411c04e), (141,0x67030417c0af049824409c01e), (145,0x2fc030412609104001840bc058026811408203701800a403e019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f82f6801be0bd2006f82c1801be0a72006f8037801ce177200738658801ce12e2007381d2801ce0bce0073812b801ce049e007380f9801ce0492007382c4801ce0c16007382f5801ce0c6200738442801ce15ee007381a6801ce0bde00738031801ce032a007385d8801ce13be0a068037c166c00df0d110037c14dc00df05330037c14d400df00050037c1a5400df06ff0037c1b7400df0d1f0037c0db400df06030037c181400df000d0037c099c00df02610037c098c00df0b1b0037c258400df016b0037c2c8c00df02650037c0cfc00df00210037c0d3c00df01230037c017c00df012f0037c01bc00e701f30039c092400e705890039c2bdc00e7034d0039c130400e70ccb0039c339c00e709e10039c0d1c00e7031d03a5401be0c0a006f802f801be000a006f868f801be06da006f8301801be001a006f8133801be04c2006f8131801be1636006f84b0801be0b8a006f8591801be0032006f8688801be0a6e006f8299801be0a6a006f834a801be0dfe006f836e801be1a7a006f82cd801be0e12006f829c801be0dca006f843f801be07b6006f82f3801be04a2006f8305801be00e601668006c0db4001b06030006c3444001b00210006c0d3c001b01230006c0064001b05370006c14cc001b05350006c0014001b06950006c1bfc001b06dd0006c2574001b06050006c347c001b0d3d0006c166c001b04b50006c1c24001b05f90006c17d4001b05f10006c17b4001b05e90006c14e4001b0a890006c2ef4001b000d0037c21d400df03cb0037c21cc00df06e50037c21fc00df0c990037c0f6c00df03cd0037c022400df05e70037c0d9c00df0c970037c182c00df00b70037c029c00df06890037c017c00df01670037c055c00df03450037c01cc00df03d10037c258400df0b110037c193400df006f00b8c318c02e30acd00b8c1d1c02e3073300b8c154402e3098f03b64048e042a0a8a8053c1c24014f05f90053c17d4014f05f10053c17b4014f05e90053c0d24014f012f0053c25c4014f05190394400360c06000d800c800361512000d8688800360a6e000d8299800360a6a000d8002800360d2a000d837f800360dba000d81b6800360c0a000d868f800361a7a000d81a7800360b36000d825a8003606d6000d8384800360bf2000d82fa800360be2000d82f6800360a72000d80298003616b6000d80068029e0bce00a782f58029e0c5e00a783188029e0bde00a780448029e176200a785508029e19ea00a785318029e14ba00a783058029e014e0123863c8048e00e6012383168048e12c2012380378048e157a0123837e8048e12c6012383268048e0362012382638048e0ffe06be8053c14e4014f00050053c1c24014f000d0053c179c014f05eb0053c17bc014f0bb10053c298c014f060b0053c33d4014f0aa10053c17cc014f06050053c166c014f00190053c17e4014f05f50053c17c4014f062f0053c0224014f06030053c2a24014f06310053c2d6c014f00530053c3444014f05370053c14cc014f05350053c1a54014f06ff0053c1b74014f036d0053c347c014f0d3d0053c0084014f04b50053c0dac014f05ed0053c239c014f06170053c04ac014f02af0053c029c024709610091c01bc024700af0091c163c0247062d0091c2b34024704c30091c1244024707130091c30fc199500a782f58029e0bde00a7867a8029e176200a782fc8029e0bea00a782f88029e0c5e00a780448029e023a00a68037c258400df00af055e400360032000d81a7800360042000d8191800361a22000d83018003606da000d81b5800361772000d8006801be1106006f8079801ba001b0d110006c14dc001b05330006c14d4001b00050006c1a54001b06ff0006c1b74001b036d0006c0d3c001b06030006c0084001b03230006c2ee4001b012f0006c0064001b0a890006c1c24001b05f90006c17d4001b05f10006c1814001b0b5b0006c014c001b0d1f0006c34f4001b059b0006c12d4001b036b0006c160c001b0a5d0006c048c001b006f0006c2254001b04150006c101c001b09690006c17bc001b027b0006c239c001b000d00b8c055c02e309d100b8c2c8402e30b4f00b8c02bc1579006f8384801be0c0a006f82cd801be06da006f8688801be1a3e006f869e801be0a6e006f8299801be0a6a006f8002801be0d2a006f837f801be0dba006f800c801be00a6006f80b3801be025e006f8301801be1512006f82fc801be0bea006f82f8801be16b6006f8010801be096a006f8044801be02ae006f8037805c611ce017182f78225a02cf04b500b3c17e402cf05f500b3c17c402cf05eb00b3c18bc02cf05ef00b3c022402cf015704734048e000a0123852e8048e0a6e012382998048e0a6a0123834a8048e12ba0123864e8048e0bca012386888048e0dfe0123836e8048e06da012381a78048e0c06012380108048e0646012385dc8048e025e0123800c8048e1512012383848048e0bf2012382fa8048e0be2012383028048e16b6012380298048e0b36012381b58048e01ee012380918059e0c5e016783188059e15aa0167803182542024700050091c297402470d110091c14dc024705330091c14d4024706950091c1bfc024706dd0091c04bc024700190091c180c02470a890091c1c24024705f90091c17d4024705f10091c181402470b5b0091c014c0247036d0091c347c02470d3d0091c00840247059b0091c12d40247036b0091c048c02cf040700b3c022402cf0c7900b3c227c02cf082900b3c0ecc02cf0a9b00b3c04f402cf015b03e94048e0e12012381b58048e0c06012383028048e0042012381b68048e1a220123868f8048e1a7a0123800c8048e15120123829b8048e0a660123829a8048e000a0123834a8048e0dfe0123836e8048e025e0123852e8048e01a2012382f78048e19ea0123807a8048e14c6012382fc8048e0bea012382f88048e16b6012382cd8048e096a012380918059e013e016785908059e169e0167805782af201a3059b0068c17ac01a30c590068c048c112d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x73836e801ce1a7a00738191801ce0b3600738384801ce0bf2007382fa801ce0be2007382f6801ce0b060073829c801ce177200738658801ce074a007382f3801ce0c16007382f5801ce0bde007385d8801ce154200738330801ce14ba007380398029e098a00a782618029e071a00a78412818b200e7036b0039c332c00e70a330039c27fc11cd006f8002801be1a3e006f81b6801be0c06006f8302801be001a006f8133801be04c2006f8131801be1636006f84b0801be1646006f8132801be1a22006f8010801be069e006f8091801be0032006f829b801be0a66006f829a801be0d2a006f837f801be0dba006f869e801be0646006f82cd801be096a006f8384801be0bf2006f82fa801be0be2) (ReplayFast.packedGroup 2 0x738302801ce00de00738029801ce000a0073868f801ce06da00738301801ce001a00738133801ce04c200738131801ce1636007384b0801ce164600738132801ce067e00738688801ce0042007381a7801ce02460073800c801ce0a6e00738299801ce0a6a0073834a801ce0dfe))))
def a7 : List (Nat × Nat) := [(6,0x71419e0be054024c0c204e), (55,0x71419e0a8049818409c01e), (57,0x71419e0a8049818409c018), (104,0x31a030416c0ae054024c12208003081780b004d022810403e019), (145,0x3e01c00c50608264126091), (179,0x35817e438a0ae05402000f204c02080a4040019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11785de80f4a021306050084c180c02130c130084c00140213036d0084c13cc021305330084c012c021300450084c0424022f0373008bc0ee4022f0519008bc2194022f0529008bc17140a610109830280426008a01098195804260c0601098609804260b36010980318042600420109825a8042606da010981b5804260a6e0109829a8042609f60109827c804260a660109813b8042604f60109840a80426078201098373804260b72010981db80426122a010982f3804260a3201098364804260b46010980778042601e2010980b78042615aa010982f58042606920109818e804260bde01098079804260be60109803f804260346010982fb80426125a010983d9804260ec20109834a8042609ca01098277822da01d307090074c17e401d305f50074c17c401d3041f0074c18c401d3041d0074c304c01d307250074c179c01d3041b0074c0f3401d308150074c01140dcd00d1819b803460e1200d182fc803460bea00d182f880346145600d185ad80346016e00d18212803461432041e800cc180c00330337000cc2a2400330005000cc008400330605000cc166c003304b5000cc347c00330d11000cc0db4003304fb000cc13e4003300190068c00b401a300730068c305c01a300d90068c038c01a300e90068c069c01a300d10084c1464021306c90084c2194021305a30084c0d240213031d0084c03cc021304190084c05bc0213091f0084c12a40f8900f3819b803ce09ee00f38031803ce130600f383b1803ce0f9200f380b7803ce02d600f38197803ce086e00f381fb803ce087a00f384ca82a4201a3036d0068c180c01a30d110068c008401a300050068c01cc01a303370068c2a2401a306050068c166c01a304b50068c350401a303970068c0c5401a3030b0068c018c01a303ab0068c2cbc17550073809180e82005b03450016c304c005b012301b9400660c060019819b8006615120019800280066004200198302800660b360019825a8006606da001981b5800660a6e0019829a800660a66001980ab80066001a001985de800660032002d8265800b60252002d844d800b60c4e002d8037800b6068a002d807b800b61826002d8690800b61102002d81f6800b6083e002d8448800b60bee002d8016801ce0be6007382f7801ce0bd6007382f3801ce02e20073864e801ce01b2007382f2801ce01c20073856a801ce0f6a0073826c8268200df00190037c0d2400df00050037c166c00df06050037c12d400df01570037c003400df03370037c008400df06030037c0dac00df07090037c14dc00df05350037c14cc00df08e50037c059c00df08e70037c1a5400df08810037c179c00df01710037c17bc00df06ff0037c257400df02b70037c327400df06e50037c036400df0a350037c34bc00df05e50037c038c00df00e70037c28c400df08850037c2b5400df0b9103eb400660b360019830280066096a001980ab80066066e0019800280066004200198301800660e120019800c801be02ce006f8473801be0bce006f80b8801be0bde006f8372801be01b2006f844b801be146a006f806e801be17da006f824c8268a003304b5000cc0d1400330c13000cc348400330881000cc107c003305f7000cc018c003305f3000cc17bc003305eb000cc05c4003300d9000cc2fb4003300dd000cc12641345000d8302800360c06000d81b68003606d6000d82298003618260a648002c0084000b03230002c1814000b059b0002c12d4000b0d1f0002c3444000b06030002c0db4000b036b0002c1c24000b05370002c14d4000b05330002c0d3c000b0d3d0002c0014001b06950006c1bfc001b095d0006c1b74001b00190006c048c001b000d0037c0e7c00df0cfb0037c189400df040f0037c017c00df012f0037c17cc00df00890037c17bc00df01570037c17ac00df0a650037c179c00df00f70037c03cc00df0c9d0037c179400df006f0039c2a2400e701070039c28dc00e70c790039c034400e7089f0039c1be400e708290039c05c400e703bb0039c332c00e7013d0039c056c0fa5006f8384801be0c4a006f82f9801be0bde006f82f5801be0b36006f8044801be025e006f802f801be096a006f827b801be09ea006f8279801be067e006f8130801be04c6006f8132801be0212006f80b8801be0776006f8665801be0912006f809e801be01be006f806e801be1532006f83f581842001b05390006c0014001b01870006c182c001b00190006c3444001b05370006c14cc001b05350006c1a54001b06ff0006c1b74001b036d0006c1814001b0d1f0006c34f4001b00210006c166c001b04b50006c180c001b036b0006c003400df033f0037c098400df02630037c099c00df02650037c2c8c00df0b1b0037c258400df016b0037c01bc00e700530039c01cc022f012f008bc055c022f011700bec17bc02fb05eb00bec225402fb017100bec05f403630ccb00d8c2974036301a700d8c13340f89011780298045e14fa0117829c8045e030e011783058045e0a6e011782998045e0a6a0117834a8045e0e12011785508045e014e0117852e8045a030f04dd05314045e0e12011782fc8045e0bea011782f88045e112a011783178045e0bde011780b88045e11ce0117808b8339a02fb0d1100bec14dc02fb053300bec14d402fb000500bec1a5402fb06ff00bec1b7402fb036d00bec181402fb0d1f00bec34f402fb006f00bec014c02fb059b00bec180c02fb000d00bec099c02fb026100bec098c02fb0b1b00bec258402fb016b00bec2c8c02fb033f00bec01cc02fb012f00bec29f402fb04b500bec055c02fb026500bec008402fb034f00bec048c02fb095d00bec0dac02fb070900bec029c02fb05ef00bec17ac02fb05e700bec327402fb05e500bec05c402fb0ccb00bec038402fb015b00bec069c02fb09e100bec1f4c02fb0b5100bec11dc02fb034b00bec1c4c02fb0ad500bec2e2402fb0ba50373405c60bce01718262805c6098601718373805c6104a089e8053c2ec4014f08e70053c19840cbd) (ReplayFast.packedGroup 3 0x17d80b8805f6068a017d8338805f60232017d818f805f61442017d84a180ff200330005000cc008400330d11000cc181400330603000cc0db400330583000cc0cdc00330a89000cc03440033001900bec05f40363045300d8c01cc03630bbd00d8c012c1965017d8301805f60c0a017d8010805f6000a017d819b805f61512017d8068805f60032017d8074805f61a22017d81b6805f606d6017d829c805f60a6a017d827a805f61826017d8084805f6022e017d813b805f604f6017d815e805f60252017d81ea805f610fe017d8185805f60592017d864b805f60bbe017d839f805f60e82017d8144805f6197a017d82a480aa202530c130094c13ec025304fd0094c2a3c0f39011783848045e111e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17d82cd805f6096a017d868f805f61a22017d8301805f606da017d82c1805f60a72017d857c805f60822017d8440805f608a6017d8039805f6192a017d801c805f615ba017d82fb805f603ea017d82e1805f608be017d8659805f60be6017d8341805f60662017d80b5805f60096017d82f7805f6066a017d80ab805f60bd6017d8472805f60876) (ReplayFast.packedGroup 0 0x17d800c805f6000a017d8010805f60c0a))))
def a8 : List (Nat × Nat) := [(2,0x1c5054024c0c204e), (6,0x38a0ce049818009c048), (12,0x38a0be054028012608003c813806002f), (22,0xf806283041260910300134082018), (55,0x71416c0a8050027812608003c813809803e01800bc040019), (57,0x7c038018a0c104982440c0018), (83,0x3ab1c0cd6065d0e285c0100071034012006002f), (104,0x30416c093030010407e02f), (116,0xc105b024c122060027010406c021), (121,0x128064030412609103c813007003701800bc052008), (132,0x38a0e1054028012608003c813807c03701800bc04201f), (139,0x66030417c093048813809801e), (148,0xf807083201820be04f824c122041), (184,0xbf00a0049824408203d), (190,0x38a0e005f02a014009304001e409c030), (195,0x1abc126073)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603001cc008400730019001cc0864007303ed001cc2204007305f7001cc17cc007305ef001cc17ac007305e7001cc3274007305e5001cc166c00730605001cc12d400730583001cc08540073096f001cc344400730463001cc02540073032d001cc0db400730d1f001cc09b400730273001cc09a400730217001cc078c00730157001cc23940073016b001cc14e400730461001cc182c00730a79001cc22940073020b001cc32cc00730535001cc14cc00730537001cc228c00730629001cc1c24007305f9001cc17d4007305f1001cc2a2400730895001cc2d6c00730a35001cc2b540073066104a940066000a0019868f800661a2200198302800660c06001981b6800660a6e0019829a800660a660019800c800e60dba0039822c800e608c60039837f800e618260039834a800e6089a003985c7800e6013e0039801c805f606d2017d80cf805f602fa01b182ef806c605820bf8804fc0db4013f036b004fc0064013f0d11004fc1814013f0603004fc0014013f0463004fc304c013f044d004fc09dc013f0021004fc1164013f02b7004fc347c013f01f5004fc06c4013f074b004fc0c9c0afd00398688800e60072009f82358027e07de009f829b8027e0a66009f829a8027e0dba009f837f8027e0d2a009f82fb8027e0be6009f82f78027e0bd6009f82f38027e193a009f82f28027e0c06009f80108027e08b2009f85de8027e07ba009f83028027e000a009f82318027e1826009f82268027e102a009f81e18027e008a009f853c8027e114a009f868f8027e182e009f804a8027e0b36009f825a8027e0e12009f82fc8027e0bea009f82f88027e1146009f83338027e1512009f85ad8027e15aa009f83638027e146a009f806c8027e01ce07d6801cc344400730603001cc008400730459001cc2ef4007303dd001cc181400730005001cc118c00730c13001cc113400730815001cc0f0c00730045001cc14dc00730533001cc14d4007306dd001cc1bfc00730695001cc239400730b8f001cc0adc00730d1f001cc305c00730095001cc166c007304b5001cc1c24007305f9001cc17d4007305f1001cc163c00730039004fc0c6c013f0861004fc199c013f0a89004fc2d6c013f0401004fc108c013f00d9004fc038c18c90019804a8006603e60018804ac0014012b0021004ac166c012b0605004ac180c012b0539004ac0224012b0095004fc027c0437021b013fc33ec04ff0453013fc115404ff040f013fc0fec04ff0c13013fc0c6c04ff0ca3013fc20dc088d021b83028086e0b36021b804f8086e000a021b80108086e1a3e021b83018086e06da021b85888086e0436027f813f80a060a820281829f80a060cda0af8813fc086c04ff0605013fc166c04ff0089013fc001404ff0603013fc0db404ff0709013fc17e404ff05f5013fc17c404ff058f013fc00e404ff062f013fc104404df031b05654086e0c0a021b82cd8086e013e021b80028086e0042021b868f8086e0c06021b822f8086e183a021b85908086e12c2021b86098086e03ea021b85d38228203e7000500f9c008403e70d1f00f9c344403e7060500f9c180c03e7036d00f9c0da403e7019f00f9c078c03e701dd00f9c046403e70b1100f9c07cc0437084b00be407ce08be01f384b0807ce17f201f3868c807ce182601f38450807ce058206ca80bec0db402fb060500bec344402fb0d1f00bec067c02fb036900bec008402fb060300bec2fcc02fb003900bec318c02fb059f00bec2a2402fb02c900bec2fdc02fb02950633404661a3e011981b68046619f60119822a8046608b601198683804660b620acc800cc008400330603000cc00640233017d008cc046403e7032b00f9c1c9403e7011b0207404660c0a011983018046602fa011986098046600320119801080466023201f380e9807ce03e6021b82dd8086e102a044680f9c181403e7060300f9c304c03e7002100f9c347c03e704f500f9c13cc03e702b700f9c07d403e701b100f9c1d2c03e7032700f9c012c03e706b500f9c15cc022d01d383848074e0bf201d382fa8074e0be201d382c18074e0c5e01d384b48074e079601d382f38074e102a01d3802281b9a02330605008cc180c0233017d008cc304c02330019008cc0084023301d3008cc045c023303cb008cc0f54023302bd008cc0464036101d383028074e1a3e01d383018074e02fa01d3860b8074e182601d3800c8074e0b3601d3825a8074e1a2201d381b68074e06d601d383848074e0a7201d3827f8074e09f601d3827c8074e03a601f3867d807ce0c4a01f38207807ce14ca01f382f9807ce02ae01f382f7807ce073e01f3828c807ce0d9201f382d1807ce069201f3818e807ce03e201f3806c807ce198601f3805a807ce10be01f385e1807ce044601f386168324203e3016f00f8c038c03e301a700f8c247c03e304a903e24074e0c0a01d3868f8074e0c0601d380be8074e182e01d386098074e003201d380108074e0b3601d3825a8074e0e1201d382fc8074e0bea01d382f88074e0b0601d3827d8074e09f201d3815b8074e023201d380d88074e151201d3844a8074e16b601d386588074e0bde01d3806c8074e0a3201d383648074e0b4601d384738074e01c601d380d38074e069201d3818e8074e02de01d3848f8074e095207c480d8c00140363002100d8c347c0363060500d8c180c0363036d00d8c0dac0363053900d8c14d4036304f500d8c07d40363074900d8c06c403a7027700e9c09ec03a7028d00e9c325403a705c300e9c28e403a7054d02ea406c609ee01b18279806c60a6601b181b9806c60a3201b18432806c60a6201b182e2806c60a4e01b1829481cb202330021008cc05f4023302b7008cc181402330603008cc304c02330019008cc166c023304b5008cc347c0233036d008cc1c2402330539008cc13d4023304f3008cc0c9c02330157008cc239c023305ef008cc2254023301f5008cc1d2c023306b5008cc0a0402330573008cc16a402330c95008cc1a0c02330a39008cc15640231) (ReplayFast.packedGroup 3 0x605001cc180c00730019001cc09840073036d001cc098c007305c5001cc001400730021001cc13cc00730533001cc0d140073055d001cc14c40073000d001cc0ad417d10019804a80066000a00198010800660c0a001982cd80066096a0019868f800661a22001983018006606da001982c1800660a720019829b8006609e60019829980066003200398196800e604d200398136800e604e600398108800e6042a0039810c800e60b8a003984b7800e608c600398440800e608a60039810b800e603c6003980ab800e611ca0039821d800e6068a0039815a800e60ebe0039801c8016e03ea005b864a8016e0d06005b802d8027e1442009f82aa8027e0aae009f84058027e0e3a0bfc801cc00140073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5c5002dc099400b70267002dc001400b70021002dc347c00b70d11002dc0dac00b70539002dc14dc00b70535002dc13d400b704f3002dc07d400b70c95002dc016c013f0277004fc0abc013f0ba7004fc2d04013f0749004fc202c013f0297004fc0a34013f0bfd004fc28e4013f071d004fc1754013f053d04024016e0892005b815b82fa20073) (ReplayFast.packedGroup 1 0x2dc00e400b70019002dc180c00b70255002dc091c00b70605002dc098400b7036d002dc098c00b7))))
def a9 : List (Nat × Nat) := [(12,0x1c505f02a012604e), (28,0x38a0af054024c09c04d), (45,0x38a0cf05782a012604e), (74,0x1c5054024c09c031), (140,0x1c508003fc19c09304881f00e004e), (233,0xe10570278126091026010405c021), (248,0x14104001e40b004901c00c0052008), (311,0xbf00f107703901c20c5060824c082031)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ae800cc0da400330459000cc118c00330ab9000cc0ab4003302c9000cc2fe4003302c102d7400161a3e00058688800160c0a000583018001606da000581b580016004200058002800660032002d8130800b604c6002d8133800b604ca002d801680116033e0045812a801160496004580228016e04ee005b802d801be08b2006f8231801be055e009e802dc0db400b7036b002dc011400b70277002dc180c00b70019002dc181400b70d11002dc347c00b7002d002dc067c00b7024b002dc095400b70265002dc099c00b70263002dc098400b70005002dc008400b701e3002dc077400b70217002dc046400b702b7004f40116005a00458301801160c0a0045800c8011604ce004581318011604c200458002801161a3e004586888011606da00458015801160aba004586098011608f6004580f18118a005b06050016c180c005b00190016c0994005b02670016c098c005b02610016c0cfc005b00950016c0014005b00210016c166c005b04b50016c3444005b036d0016c0dac005b05350016c14cc005b05370016c228c005b05390016c00e4005b00450016c0d14005b055d0016c03d4005b0c130016c00b400b7047b002dc118c00b70881002dc18a400b70461002dc048c00b70411002dc05ac00b705f7002dc182c00b705f3002dc198400b705ef002dc197c00b705eb002dc063400b70189002dc179c00b70171002dc036400b70cc5002dc012c00b70825002dc0f5c00b70a87002dc218c07f90045801c801160c0a00458301801160032004581308011606da00458131801160b8a004581328011604ce0045819f80116012a00458002801160042004582cd80116096a0045868f801161a22004581b5801160b060045829c801160a6e0045829a8011609e6004582998011600b60045858d80116008a006f8206801be089a006f8450801be0892006f8225801be196e006f8298801be0d2a006f860b801be0e4a006f8305801be02d6006f8433801be07a6006f81b9801be0096006f8037803ae01b200eb82c0803ae048a00eb8128803ae01d600f380c6803ce176a00f3857b803ce08a200f381a8803ce172200f384d6803ce148a00f3847c803ce116e00f3860a803ce006600768022c1814008b06030022c0064008b02630022c347c008b036d0022c099c008b02610022c016c008b0b1b0022c00e4008b02650022c0cfc008b00950022c0014008b00210022c166c008b04b50022c3444008b036b0022c14dc008b05350022c13ec008b04f90022c14cc008b02770022c1954008b02af0022c07b4008b0c170022c06c4008b017d0022c1b24008b05a30022c0914008b03490022c0c74008b00450079c036401e700e90079c108c01e7046b0079c110401e706670079c018c01e7016d0521403a601c600e980f8803a6083200e980798102a008b005b0022c0084008b036d0022c180c008b06050022c3444008b00050022c0254008b036b0022c09dc008b00190022c0984008b02650022c1954008b01ed0022c1c94008b017d0022c092c008b087f0022c0914008b00390022c0cfc008b01d30022c011401d300e90084c0424078501ed82cd807b6096a01ed8231807b600e601ed821d807b6077a01ed802a8055a02fb060500bec2bdc02fb04c100bec008402fb005b00bec0abc02fb060300bec006402fb026100bec099402fb065500bec0db402fb036b00bec09dc02fb003900bec098c02fb05c500bec099c02fb033f00bec025402fb059b00bec12d402fb0d1f00bec344402fb053700bec13ec02fb04f700bec13e402fb072500bec027c02fb087f00bec1e4402fb058100bec2ed402fb053d00bec203c02fb080500bec06c402fb06c900bec168c02fb034900bec0c7402fb01b700bec1d2402fb032100bec05f403db00d900f6c038403db01c700f6c24cc03db034d00f6c1e3c03db09d300f6c0a5403db0bfd00f6c1cc40b0d01c781e18071e03e203b680bec016c02fb002100bec1c9402fb060500bec180c02fb001900bec098402fb026500bec195402fb036d00bec0dac02fb027700bec00e402fb026300bec025402fb0d1f00bec344402fb0bff00bec03b402fb00ef00bec03c402f901b782e2806de09e601b7814c806de03da01b7854a806de10160bfc80d8c13cc0363053300d8c19bc0363029703424027e0a6a009f82998027e1a5e009f804f81da200ef01b7003bc01dc0b99017d8392805f615ee017d8157805f604c2017d8132805f60caa017d8131805f604ce017d858d805f60b8a017d819f805f60a6a017d8299805f60a6e017d8451805f603a6017d82dc805f6013e017d843f805f60f22017d8022805f60b02017d85da805f60786017d81e0805f60dce017d848a805f6077e017d81e3805f606a2017d82f3805f615aa017d850d805f60bd6017d82f7805f60be6017d82fb805f6158a017d8376805f615da017d80e3824ba013f05c5004fc14e4013f0535004fc13dc013f0c97004fc0b24013f05df004fc274c013f0297004fc0a54013f0289004fc2ff4013f0a53004fc161c013f053d004fc203c0e61005b801c8016e0c0a005b83018016e0032005b81328016e04c6005b819f8016e012a005b80028016e0042005b82cd8016e096a005b868f8016e1a22005b83848016e09f6005b827c8016e0c4a005b822c8016e08a6005b80068016e088e005b82f98016e182e005b815e8016e102a005b81a18016e0bde005b86868016e063a005b82bf8016e0d92005b81a48016e03e2005b806c8016e0b76005b81278016e0492005b85478016e15ee005b859d8016e0e92005b818f8340200730019001cc0cfc00730095001cc001400730021001cc18140073059b001cc12d400730603001cc0db40073036b001cc0c9400730247001cc094c00730255001cc093400730d2d001cc2bdc007304c1001cc00e400b7005b004fc115c013f03eb004fc2274013f0453004fc0034013f045d004fc1074013f0447004fc2054013f00ed004fc03c4013f0ac5004fc16ec013f0c03004fc256401b1) (ReplayFast.packedGroup 3 0x3d9002dc056c00b70151002dc011400b70abb002dc02e400b70987002dc2a6c00b7009705dc401161612004586608332a005b09610016c17dc005b05f30016c17bc005b05390016c14d4005b05330016c14dc005b08a30016c236c005b04690016c1854005b03670016c0aa4005b082d0016c294c005b05490016c1534005b0af70016c1a44005b071b0016c221c005b0b230016c0954005b03630016c28340825001981b4800661a7a001980cf800660032002d80f1800b6005a00458229801161572045e8016c34f4005b019f0016c0064005b01dd0016c078c005b03690016c00b4008b04550022c116c008b05b10022c0aec1599002d81b4800b61572002d8156800b60592002d85fc800b60582))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5350016c14cc005b05370016c228c005b08db0016c3444005b05390016c3224005b045f0016c09dc005b043d0016c04ac005b06050016c12e4005b0c970016c347c005b00190016c145c005b034b0016c0a5c005b02950016c0b1c005b02890016c1c7c005b03bf0016c2c2c005b089f0016c0164005b002d002dc0d3400b702cd002dc19ac00b7) (ReplayFast.packedGroup 1 0x5b036d0016c0dac005b027b0016c0014005b06030016c2ae4005b09610016c17dc005b05f30016c17bc005b05eb0016c179c005b))))
def a10 : List (Nat × Nat) := [(2,0xe282a012604e), (12,0x7c039019a0c806283041600a9049820409c041), (22,0xe284001fe0fd07003741a00cf066824c0e004e), (28,0x38a0af054024c10004e), (34,0x31a05001e00ae05602781260790308104078020), (59,0x9d01fc0d603e01e00ec05e01a), (116,0x5041900c105b02b812609104001e40b004c01c00c0052008), (216,0x10007c03841a00cd06403141600a80500260126091), (219,0x8003e81f00e106683141780b8054024c12208d), (227,0xa083e019009c04982000b003801800a4038008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4430022c0fdc008b06d70022c1a54008b060b0022c13c4008b0b510022c0d4c008b04df0022c057c008b06530022c1e04008b0a150022c1bec008b021f068e4010609f200418002801060c060041828b8010609fe00418299801061a22004181b68010606d60041813d80106100600418643801060c0a0041858f801061a3e0041813b801060032004181a2801060e12004180d380106008200458473801160876004581e8801160886004581fb801160bde0045849380116098e0045855180112008301ab0020c0674008301a70020c12e40083036d0020c0dac008305830020c14cc008300ed0020c226c008300f30020c0dd4008303fd0020c32ec008303930020c100c008309170020c2bac008300410679403ce02d200f380d6803ce01d600f381c0803ce08ca00f382d58266a01d701690075c06ac01d701ad0075c047401d7012b0075c1f5401d7099b0075c17ec01d703df0075c22fc14cd009f81e18027e077a009f81db8027e078a009f81d78027e0972009f80b48027e023a009f80958027e1332009f80d68266a012b002d004ac0d9c012b036d004ac0dac012b027b004ac0014012b0603004ac2ae4012b0605004ac3444012b0d1f004ac09dc012b0019004ac145c012b0539004ac14dc012b0535004ac13fc012b04f9004ac14cc012b052b004ac010c012b0053004ac0f0c012b03bd004ac1b9c012b03c1004ac0edc012b04b9004ac05a4012b011d004ac179c012b060b004ac03bc012b012b004ac17ac012b05ef004ac17cc012b05f7004ac1a54012b061d004ac0254013f07c5004fc12a4013f035d004fc321c013f0cfd004fc0ebc013f053d004fc0d44013f0099004fc184c013f0b6f004fc2464013f018902b3402560a6e00958299802560a6a0095855c8025600a600958373802560bce009582f5802560bde009582f9802560bee0095834a802560c3a0095829c80256078200958305802560a560095800c802560a2e009580d280256012a009f86478027e0a1a009f81978027e0a02009f867e8027e075e009f829e8027e0132009f848c8184a012b031d004ac14dc012b0533004ac14d4012b06e7004ac179c012b05eb004ac17bc012b05f3004ac17dc012b0695004ac0f0c012b03bd004ac0edc012b012b004ac14e4012b03c1004ac182c012b011d004ac05a4012b03ad004ac069c012b01ad004ac06a4012b07e1004ac0254013f0a85004fc0ebc013f0099004fc1b04013f0567004fc1984013f04e7004fc13ac0cb5009581e1802560e12009582fc802560bea009582f8802560bda009582f48025609ea009582798025606e2009583a2802560d2e0095819380256196a0a8a8029c14ac00a705170029c13d400a704f90029c13cc00a704fd0029c318400a708270029c0b1c00a707450029c1e6400a70c8f0029c0a6400a7050d03c3400b606da002d81b5800b604f6002d8002800b60c06002d855c800b609f2002d827e800b612c2002d82fb800b60be6002d82f7800b60bd6002d82f3800b600de002d8295800b600a6002d8016802560dce0095814780256052607988037c258400df05f70037c17cc00df05ef0037c17ac00df05e70037c14cc00df0bdb0037c226c00df05350037c14dc00df08a30037c236c00df0d110037c14e400df0c890037c117c00df036d0037c0dac00df02770037c10f400df012b0037c11a400df06150037c29e400df06030037c181400df0d1f0037c001400df027b0037c006400df05170037c0ccc00df04ff0037c13e400df08030037c17ec00df0c870037c227c00df005b0037c016400df085b0037c04fc00df0bb90037c1bcc00df011f0037c025c00df00130037c170400df07d10037c0c7400df014f03d14016e0a72005b829a8016e0a66005b829b8016e1146005b846d8016e08d2005b830a8016e0bf6005b82638016e12c2005b82fb8016e0be6005b82f78016e0bd6005b82f38016e08be005b80958016e10d6005b82f28016e0dc2005b837f8016e09fa005b83738016e14be005b82948016e18c2005b836c8016e00c2005b808f8016e012e005b81d18016e04ca005b81018016e07b2005b85338016e15b2005b84fc8016e19ce005b805e8237a005b036d0016c0dac005b027b0016c0014005b06030016c2ae4005b09610016c17dc005b05f30016c17bc005b05eb0016c179c005b02770016c145c005b0d1f0016c3444005b04f50016c13e4005b04f30016c13f4005b052b0016c00b400b70053002dc1b9c00b70c61002dc209c00b70799002dc1d1400b70299002dc323c00b7050d03c34014e0c0a005383018014e0086005382b08014e06da005381b58014e04f6005380028014e1572005384b08014e0bee005382f98014e0bde005382f58014e0bce0053829a8014e0a660053829b8014e11460053846d8014e1a220053829c8014e19120053822f8014e04ee0053821e8014e02560053825c8014e192e0053868f8014e0032005381a28014e09f60053827e8014e00a6005b86578016e04ae005b82cc8016e0fce005b81668016e16d6005b85478016e0b1a005b866e8016e16b2005b854d8016e0706005b81d18016e01ba0a728029c180c00a700430029c258400a705f70029c17cc00a705ef0029c17ac00a705e70029c14cc00a70bdb0029c226c00a705350029c14dc00a708a30029c236c00a70d110029c14e400a70c890029c117c00a7012b0029c21ac00a705e50029c1b8400a706ff0029c29e400a700050029c347c00a706050029c0db400a70a670029c016c00a700b50029c104c00a70ad500194010e0a560043857b8010e04960c008019c1814006700530019c04ac00670d110019c180c0067036d0019c0dac006700330021c24cc008705cf0021c010c00df011f0037c03fc00df085d05dc4016e00a6005b82958016e0bd6005b82f38016e0a2e005b855d8016e04aa005b805c8016e04ea005b86008016e00b6006f808f801be1212006f856c801be0b9e006f80aa801be1342006f8019801c200b70bb9002dc279c0e01) (ReplayFast.packedGroup 3 0x4585518199a008304f90020c0014008306030020c145c008304ff0020c14cc00830d110020c0db40083036b0020c09ec008308030020c321c008306050020c2c7c008304f50020c13cc008302770020c1d14008304b90020c0104008b0b390022c011401eb00ed007ac226c01eb00f3007ac119401eb05fb007ac0e2401eb03a9007ac22fc01eb0009007ac299c13a100f38278803ce0c9600f384d480e82008b06050022c12e4008b036d0022c180c008b00050022c145c008b0d110022c2ff4008b032f0022c13e4008b04ff0022c14cc008b036b0022c09ec008b08030022c321c008b0d1f0022c09dc008b00190022c0d14008b05390022c14dc008b05350022c0e6c008b08e50022c10fc008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4582948011618c2004585d4801160db2004581968011604ca004581018011600820045836e8011608c60045822080116074e004582008011607ba00458238801160dfe0045808e8011601da0045807780116025a004580ba801160d2a0045844d801160bee00458533801160be6004583ea801160afa004582f78011602b60045836380116124e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x458688801161a3e0045813b8011600320045828b801160a6a00458299801160a6e004584518011609fe0045827c8011609fa0045804a8011610060045864380116013e) (ReplayFast.packedGroup 0 0x4580168011606da004581b58011604f600458002801160c060045855c801160c0a))))))
def a11 : List (Nat × Nat) := [(22,0x1c508003fc1c00cf066824c0e004e), (25,0x174038a0e004982000f206102f013809203e01d807c03a00e), (32,0x7141f80f0070033417c0bc04f026012609003c81c409c020), (33,0xff07e830412603a), (34,0x1c508003fc1c00cf066824c09c01c), (41,0x10007e83e01e00e4066832018a0c105802a413a093), (45,0x36183f01e00e0066831418209303c81c009204101680a0038004), (55,0xe283f01e00e0066824c0e004e), (79,0x1f80f8070032015809c04981c408201c), (117,0x6c30bc83f013c09304001e40e2061024810405a020), (121,0x178070026012607d03c81c4092038)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5860c802d6070e00b582e580e9a016700430059c145c016707090059c17e4016705f50059c17c40167033f0059c02d4016700b10059c02cc02a30a8300a8c1be402a305e700a8c2e1c0c5d009583018025606da009581b58025604f6009580028025615720095801680256008a0095801e80256008600958295802560c0a009586888025600aa00958262802561a3e0095813b802560032009581a2802560e12009582fc802560bea009582f8802560a6e0095829a802560a66009582d58025601420095804a805460bce015182f5805460bde015182f98054611ce015182fb805460d2a01518440805460dfe0151836e805460972015180758054601b20151819f8054601620151805980546170e062e8075c04ac01d701690075c056c01d7018d0075c069c01d707d10075c159c01d709a90075c0d2c01d703570075c0d740f0d0095830280256005a009580508025606da009581b58025604ee009582d5802560c060095813d80256000a0095855c80256008a0095801e802560086009586888025600aa00958262802560a6a00958299802560ece0095868f8025600320095828b802560a6e0095804a803ae0dba00eb81f7803ae088200eb837f803ae193a00eb8077803ae01e200eb834a803ae0bca00eb82fb803ae0be600eb82f7803ae00ae00eb80ac803ae0bba00eb806d803ae01d6015180a88057e15b203dc80acc14dc02b3053300acc14d402b306dd00acc1bfc02b3069500acc17dc02b305f300acc17bc02b300a100acc145c02b308a300acc13e402b304ad00acc12dc02b30c1900acc2aec02b303a700acc332402b30c2b00acc208c02b3066700acc0f7402b3033100acc0c7402b306c700acc2b54120d0095830280256005a00958050802560c06009581b68025606d60095813d80256000a0095855c80256008a0095801e802560086009582b0802561a220095802a80256098a0095829c80256192e0095868f8025604ee0095800c802560a2e009582998025609720095804a8056601da01598078805661136015980ac8057e01b2015f834b8057e067e015f86578057e0b32015f81668057e19ba0b5880acc028402b305ab00acc036c02b3015b00acc03ac02b306e500acc054402b30ad900acc179402b30c9d00acc257402b303ed00acc299c15d5015185bf80546144a0151818e805460b8206f28075c13ec01d704fd0075c095c01d707e70075c0b3401d7058d0075c0c8401d70a250379402560c0a0095825c802560142009581b68025606d60095813b802560b5600958301802561a220095802a80256098a00958194802561a3e009580028025604f60095800c80256068a0095828b802560e120095827d8025609fa009584728025611ce0095821d8025607ce009582f78025600ae009582ee8025601b6009580ad802561476009581a080256069a0095852e80256195e0095812b802560fce009582c68025606420bcc802bc02d400af00b1002bc02cc00af0caf002bc2bd41129003d81b6800f60c06003d8302800f61a22003d802a800f6098a003d868f800f6000a003d81b5800f604ee003d813d800f60032003d81a2800f60a2e003d8384800f609fe003d827c800f60a66003d8401800f6190e003d804a800f600ae003d8472800f611ce003d821d800f610da003d8221800f607ee003d85d9800f60bde003d809f800f60bca003d8278800f60132003d82f5800f6158e003d82f3800f60376003d80df800f60372003d80e0800f61996003d801e803ae0b5600eb8009803ae141200eb8638803ae0f4600eb8243821ea007b043b001ec04fc007b0055001ec0dec007b0bb9001ec047c007b06d7001ec2604007b06e5001ec00f412690057804a8015e09f2005780028015e0c060057828b8015e09fe005782998015e1a22005781b68015e06d60057813d8015e1006005786438015e0c0a0057802a8015e098a0057868f8015e04ee0057800c8015e068a0057829b8015e0a6a005780768015e02d2005780848015e1136005782328015e0bf6005782018015e023a005780958015e117e0057804c8015e0d2a005782fb8015e0be6005782f78015e0bd6005782f38015e00ae00eb808c803ae071200eb808f803ae0dca00eb80758054614ce015183b08054619ce015181af80546067e0151805c82f02023f04fb008fc13f4023f0257008fc2a3c0fcd011985398046600260119800480466006207a2802bc14dc00af0533002bc14d400af05fb002bc22fc00af0695002bc17dc00af05f3002bc17bc00af05eb002bc179c00af0465002bc015400af03a9002bc2ee400af0a8b002bc170400af0013002bc081c00af031d002bc1b9400af07a3002bc299c00af014f05754015600ae0055802c8015600aa0119803980e02021304f10084c14cc0213036b0084c0db4021300ed0084c226c021301690084c1814021304b90084c180c02130d110084c347c021300050084c09dc0213027b0084c0064021305370084c14d4021300f50084c2204021303fd0084c17dc021301750084c17cc021305ef0084c17ac021305e70084c04240233099b008cc06b4023301c3008cc312402330c47008cc22440c4d010981b6804260c0601098302804261a220109868f80426000a010981b58042604ee0109813d804260032010982d5804261772010982448251201eb04f1007ac047401eb012b007ac26a401eb01ab049c4025609f200958002802560c060095828b8025609fe00958299802561a22009581b68025606d60095813d80256100600958643802560c0a0095868f8025604ee0095800c802560a6e0095829a802560dba00958231802560882009582008025608e20095837f80256023a0095802c8025601da00958077802560d2a0095844d802560bee009582f9802560bde009582f5802560bce0095804a803d6127200f58526803d6025a00f581a6803d614ce00f581d3803d60b1a03dc804ac05d4012b0099004ac063c012b0159004ac0704012b07b7004ac266c012b0947004ac05840dbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xea80acc14d402b3053300acc1d9c02b300b500acc02cc02b3004300acc14ac02b3005500acc14e402b30c9700acc2ae402b3001900acc145c02b304ff00acc13e402b3009100acc026402b3015100acc056402bf0b1f00afc0e0402bf037b00afc0ddc02bf0a1700afc321c02bf050100afc303402bf0b4500afc047402bf012b00afc05a402bf035d00afc324402bf094d00afc192402bf034d0154405661646015981a2805660a2e01598384805660bf2015982fa805660be2015982f6805660a72015985428056616560159808f8056607ee0159844f8056607e6015983168056618420159837980566170e015980fa805661972015981a68279a02a3038700a8c2a14080100b5825c802d6096e) (ReplayFast.packedGroup 2 0xb5c14e402d701a700b5c05a402d7083900b5c182c02d7018d00b5c14d402d7053300b5c14dc02d708a300b5c03ac02d7056700b5c1ee402d7062900b5c0fb402d703a100b5c13ac02d7066100b5c196c02d706d700b5c13940ec1015f81c38057e0702015f81bd8057e023a))))
def a12 : List (Nat × Nat) := [(30,0x7141fe0fc078038019e0cd04981c409c01d), (42,0x7c038018a0c1049810404201d), (43,0x18d0ba00a9049810407e03b), (74,0x1c508003fc1c00cf066824c09c011), (89,0xff07e83041600a9049810407e010), (90,0x1f00d80498104072010), (117,0x14108003f417808003c81c40c205002480e0060020), (122,0x3e81e40e206102480e004001d), (132,0xe2838019a0ac04981f40f2071027012404001d), (140,0xb0050024810406002d0100074032011), (143,0x1fe0f8067832018209f0498244098041), (168,0xf807203341820a904981e0058010), (172,0x8003fc1fa0f8072038019e0cd06403141820b0054824c0e204e02080c403a010), (175,0x5042000fd07c03801900bc049824010007101c00c0040010), (181,0x5042000fd070032017809804982000fc07903881900a004e02480e0060020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418688801061a3e0041800c8010609fa004180af8010602060041802980106013e004182948010618c20041836c8010604ca004181018010610fe00418020805b608c6016d8220805b6074e016d8096824ea00a7052b0029c014c02db03c300b6c0ef402db00eb01db4057e01b6015f828b8057e09fe015f827c8057e0a66015f82938057e190e015f82808057e1006015f86478057e02be016d8172805b6063a016d82d5805b60e3e016d818f81e8a0207036d0081c0dac020702770081c34440207010300b6c0e1c02db038100b6c0dec02db011d00844040e031a010381b68040e0c06010383028040e1a220103868f8040e000a010381b58040e04ee0103813d8040e00320103829a8040e0a660103829b8040e11460103829c8040e0b56010385238040e0206016d8231805b60c52016d8230805b60876016d80b4805b60c16016d847481ee20207036d0081c0dac020702770081c16ac0207015b0081c180c020706050081c344402070d1f0081c00140207027b0081c0064020703450081c28ec0207010300b6c110402db08e500b6c21dc0681010382998040e06d6010381b68040e0c06010383028040e1a220103868f8040e000a0103813b8040e04f60103800c8040e02b6010382d58040e14760103844d8040e01b60103829b8040e0a6a0103845a8040e0c4e010380848040e0dba010382008040e0dfe010380098040e0c32010383d18040e020608d48084c06340213036d0084c180c021306050084c344402130d1f0084c00140213036b0084c09dc0213027b0084c00640213010900b6c14ac01d5016b81b6805ae0c06016b8302805ae1a22016b868f805ae000a016b81b5805ae04ee016b813d805ae0032016b829a805ae0a66016b829b805ae1146016b846d805ae0a72016b8644805ae08be016b84b0805ae0dc2016b821e805ae0706016b8575805ae17b6016b837f805ae116a016b80a2805ae1136016b830c8189a0023002d0008c0db40023036b0008c09ec002300050008c180c00230ab90008c14d4002305330008c09dc00230d110008c1d9c002306050008c347c002300190008c145c002305370008c228c002308db0008c14e4002303230008c2a1400230b2b0008c02d40023011f0008c056400230b0b0008c02e4002300d90008c03740023015b0008c069c0023001100b5c322402d7097900b5c117c02d7096100b5c1b8402d7043d00b5c0e8c02d703bf00b5c04ac02d70bdb00b5c1bfc02d7048900b5c235402d7089b00b5c1fdc02d7061900b5c26240c4d00b98688802e60c0a00b98301802e6067e00b985e1802e6177a00b9843f802e60172016b80608109202b3052900acc209c1751011f81968047e00aa011f85408047e071a011f802f80ef2002301bf0008c069c002306030008c0014002305170008c34440023036d0008c0dac002302770008c2cac0023027b0008c2a140023002d0008c2ae4002306050008c347c002300190008c0044023f0095008fc2cdc023f011f00acc110402b3043b00acc110c02b303f700acc04fc02b3017505634047e0c06011f80028047e0a2e011f86888047e06da011f81b58047e04ee011f85958047e0c0a011f868f8047e04f6011f800c8047e034e011f804a8047e166e011f80c68047e01ba011f85428047e01fa011f80848047e08e2011f82008047e122203a68084c0dac0213036d0084c03bc021306030084c181402130d110084c347c021300050084c09dc0213027b0084c0064021305350084c14cc021305370084c228c021308db0084c05a402130109008fc1ee4023f0a5104bd402560a520ba88008c181400230d110008c14d4002305330008c0db40023036b0008c09dc002307670008c0c8c002300b50008c09ec002300050008c180c00230ab90008c347c002300190008c14ac002300530008c0044012b03c3004ac0ef4012b03b7004ac047401d500118301800460a56001180ad8004601ba00118302800461a220011829a800460a66001181b68004606d60011813b800460ece0011819180046016a00118002800460a2e0011859580046005a0011868f8004604f60011800c800460a6e001180088025601da009580778025601fa0095844d80256008a0095836e8025608c60095823980256074e0095837f8025611ba00958096802560c4e0095846a81862008b01a70022c0634008b05350022c14cc008b05370022c228c008b05390022c05a4008b016b0022c03ac008b08390022c1ee4008b06290022c182c11d1001180028004606da001181b58004604f600118301800461a2200118542800460c0a0011868f8004604ee0011855c8004600a600118585800460a56001180728004601ba0011829a800460a66001183b38004606460011805a800460a2e0011859580046068a0011827b8004609ea0011827980046088200118472800460876001184368004607ee001181cd800460bca00118244800460dae0011842e8004615320011818e8004608ee00118647800460c220011828680046065e001180088011619fa004583e38011606a20045827082dba005b036d0016c0dac005b027b0016c0014005b06030016c2ae4005b05350016c14cc005b02770016c3444005b07670016c1814005b0d1f0016c0064005b03450016c145c005b03670016c00b4008b0045004ac0ca4012b04c5004ac0154012b003d004ac14ac012b0043004ac0254023f00b3008fc02d4023f0159008fc0364023f00df008fc0374023f015f008fc2cac023f011f00b6c05b402fb044100bec239402fb043b00bec0e6c02fb03d100bec1b5c02fb09b100bec263402fb099d00bec00bc12cd016d80ad805b601ba016d8301805b60a56016d81b6805b60c0a016d8688805b600aa016d868f805b6000a016d81b5805b604ee016d813d805b60032016d8299805b601da016d8077805b61136016d807e805b602d6016d836e805b608c6016d81d3805b607ba016d837f805b6025a016d853381f5201fb00ff007ec047401fb00fd00b6c20bc0741) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x190004c1b5c00130c110004c002402db043b00b6c0edc02db006d061b4040e00a6010380ad8040e06da010383018040e0c0a010386888040e1a3e010380028040e06d60103813b8040e04f60103800c8040e0a6e0103829a8040e0a660103836e8040e08c6010382398040e08820103837f8040e0082010380768040e116a010381358040e04e60103844d8040e0c4e0103832a8040e107e0103830c8040e0786010381d38040e025a08d48029c344400a706050029c180c00a7036d0029c12e400a704b70029c306400a703a70029c2f0c00a7026505454010606da004181b58010604f600418002801060c060041855c801060022004180ad8010602d60041813b801060b5600418016801060c0a) (ReplayFast.packedGroup 2 0x980ad8002601ba000981b6800260c0600098302800261a220009868f80026000a000981b58002604ee0009813d800260032000982c180026018200098004805b60736016d84b7805b6029a0aea8004c180c00130d110004c2f0c001300530004c0db4001306050004c347c001300050004c0dac001302770004c09ec0013))))
def a13 : List (Nat × Nat) := [(4,0xe285041fc0e006682f813809804981fc0f204e018008003e011), (8,0x1c5080038019e0cd049824409c030), (22,0xe284001fe0e0067833412604e), (32,0x1c50a084001c00cf066824c0fe04e01c00c0040011), (34,0x28210007e83801900bc04c024c10007903881900a004e02480e0060020), (41,0x38a0fe070024c09c039), (74,0x1f80e00608274126091), (92,0x7141fc0cf049824409c03f), (126,0x2300e004c024c0e2051024811408201d), (129,0xe285041fc0e0067833412607802700c0040011), (132,0x38a14108003f81c00cd056024c0f2071030814009c04901c00c004001d), (143,0xf8070033418a0c104c024c082021), (172,0x1c00cd0608274126091), (175,0x5042000f807803901c00cd06403041600ad054824c12008003880e0060020), (181,0x7142c00f0070033412609003f81c009c020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9981b6802660c0600998302802661a220099808f80266034e009980208026600a6009980ad8026601ba0099868f80266000a009981b58026604ee0099813d80266003200998192802660a66009980b68026602ea0099804c803ae01da00eb80b4803ae01fe00eb844d803ae107200eb81c5803ae08ce00eb8442803ae075600eb80ac803ae025600eb808e803ae0dfe00eb81e3803ae0ec200eb82b4803ae0fa200eb84c6803ae09aa00eb8533803ae09ae00eb831b81f92013301a7004cc01040133018d004cc03740133036d004cc0dac0133027b004cc09dc01330005004cc344401330605004cc180c0133037b004cc2a14013303f7004cc026401d700110075c09cc01d702670075c2b7c01d700eb043f403fe1a2200ff81b6803fe06d600ff813b803fe0c0600ff8302803fe1a3e00ff8002803fe04f600ff800c803fe02b600ff80d3803fe008200ff808f803fe02ea00ff82c1803fe01fe01458098805160256096e807fc069c01ff036d007fc180c01ff0605007fc344401ff0d1f007fc001401ff036b007fc09dc01ff027b007fc006401ff0041007fc014c01ff015b007fc047c01ff0175007fc05a401ff0839007fc03bc01ff00ed007fc05b401ff018d007fc037401ff0517007fc1c2401ff05f9007fc17d401ff05f1007fc17b401ff05e9007fc13fc01ff04f9007fc1f1401ff0761007fc0d7401ff0195007fc064c01ff0c87007fc03fc028b039700a2c25cc028b039300a2c2f0c028b009900a2c099c002100ff8255803fe0a7200ff8305803fe06b600ff829a803fe0a6600ff829b803fe114600ff8192803fe0e3200ff854c803fe0f4e00ff807f80516028a017b8314805ee07fa017b858e805ee11d2065080a2c15a4028b014d00a2c051402f706350415405d606da017581b5805d60a6e0175829a805d60a660175836e805d608c601758239805d60882017581d3805d60dfe0175808e805d601da01758096805d611ba017583e8805d60faa0175844d805d60c4e0175826b8186202db01a700b6c010402db060500b6c0284001101098002804261a220109841f804260c060109854080426034e010980208042606da010981b58042604f60109813b804260c0a01098384804260bf2010982fa804260be20109807e80426077e010981e38042607860109837380426076e0109855c804260bce010981338042612c6010985e18042612fe0630807ec0db401fb0603007ec181401fb0d11007ec047c01fb01a7007ec010401fb01bf007ec0dac01fb027b007ec09dc01fb0005007ec03f40213016d0084c1b5c0213010900bac10ec02eb044500bac10f402eb0ab900bac099c02eb096300bac23b4186d016d82c1805b60756016d84b7805b60746016d855c805b60626016d8133805b612c6016d85d5805b6027e083a8084c14cc0213036b0084c0db4021300ed0084c226c021300ef0084c069c021300410084c014c0213015b0084c0374021306030084c181402130d110084c347c021300050084c09dc0213027b0084c0064021305350084c14dc021308a30084c236c021305390084c12240213098d0084c1fdc02130b510084c1d84021304d50084c189c021301030084c2ae4021309790084c117c02130a770084c23540c31010386888040e0c0a010383018040e0a6a010382998040e0a6e010384518040e11b6010381338040e12c6010385e18040e12f2010380ca8108201fb0605007ec131401fb036d007ec180c01fb0d11007ec047c01fb01a7007ec010401fb0053007ec056c01fb00dd007ec037c01fb0d1f007ec001401fb036b007ec09dc01fb027b007ec006401fb0325007ec0fbc01fb046f007ec118c01fb0473007ec110401fb046b007ec0e9c01fb00ed007ec03c401fb0ab9007ec258c01fb012d007ec122401fb098d007ec04fc01fb08d5007ec2a6401fb093d007ec1fac0c7100eb8301803ae1a2200eb85e1803ae000a00eb841f803ae150200eb81b6803ae06d600eb813b803ae00de00eb8075803f608c600fd8220803f6074e00fd8211803f6025a09868075c180c01d70d110075c2f0c01d7036d0075c181401d70d1f0075c001401d7036b0075c09dc01d7027b0075c006401d700fd0075c03ac020704670081c0eac020704250081c04ac130d00fd8688803f60c0600fd81cd803f6186e00fd836b8261a01d7036d0075c0dac01d700ef0075c03f401d701690075c1ee401d7017b0075c05fc01d70b2d0075c2f2401d7012b03b0401be078e006f81e1801be071a006f81db801be10aa03b28020c0db4008306030020c181400830d110020c347c008300050020c0dac008302770020c09ec008300190020c00b40083026b0020c09cc008303090020c0c14008306550020c20fc0083006f0020c00f4166d000981918002606da00098301800260c0a00098688800261a3e000980028002606d60009813b8002604f60009800c800260a2e0009829a800260a660009829b8002611460009846d800260b060009827e8002600a600098081800260012004185458010618c2004181348010604e60041858d80106008200eb84bc803ae08ce00eb8222803ae197e00eb80af803ae0b5601088004c040c001300530004c069c0013036d0004c180c001306050004c344400130d1f0004c00140013036b0004c09dc0013027b0004c0064001305170004c14d4001305330004c14dc001308a30004c236c001300090075c09a401d702730075c2c6c01d700410075c25e401d704670075c111401d703ab0075c16ac01d7064b0075c03ac12f5000980818002600a60009806e8002606da000981b58002604ee00098302800260c06000982c180026150200098004805b604ce016d8020805b6197e016d8233805b6088a016d81d5805b602560a728004c180c00130a810004c040c001300530004c03740013036d0004c0dac001302770004c3444001306050004c160c00130bc30004c2b7c0013087f0004c002402db042500b6c32fc02db046700b6c111402db03ab00b6c1224138d) (ReplayFast.packedGroup 4 0x7ec0db401fb04fd007ec181c01fb0c61007ec146401fb0609007ec056c01fb00dd007ec2bf401fb0367007ec038401fb036b007ec09dc01fb0535007ec14cc01fb0537007ec228c01fb08db007ec14e401fb04f5007ec13cc01fb05c1007ec048c01fb0a8b007ec16b401fb031d007ec1cec01fb032d007ec099401fb0207007ec21fc01fb00c1007ec03fc01fb00fd0084c0e0c02130c890084c2bac08bd00ff81b6803fe06d600ff813b803fe068a00ff8472803fe10da00ff81bd803fe076e00ff861b803fe0bca00ff801182a7a01fb0609007ec181c01fb015b007ec0db401fb036b007ec03c401fb086f007ec03f401ff0387007fc0e0401ff012b0346403f602b600fd806d803f6022600fd83e1803f6135600fd818f803f601d600fd8200803f615d603fc8075c0b8c0e3d00dd81b38037606da00dd81b58037604f600dd813b803760c0600dd8302803761a2200dd868f80376000a00dd828c80376151600dd82d680376024600dd81968037604d200dd813980376040e00dd80b580376042e00dd85c68037610fe00dd855c80376112600dd80a68037608b200dd857580dfa013301a7004cc01040133015b004cc0db40133036b004cc09ec01330603004cc001401330517004cc347c01330d11004cc18140133011f004cc026401bb00fd006ec042401bb0269006ec09cc01bb0be1006ec2ae401bb016b006ec0564077d))
def a14 : List (Nat × Nat) := [(4,0x7142820fe070033c19a09302700c0040011), (32,0xe285e01fe0e0067833412604e), (55,0x2f00fe07c032016c09c04c024c0e201c), (76,0xe285041c00cf066826012604e), (110,0x1c50b0038019a09904981fc0e004e), (117,0x1e20cd06082b415208c), (126,0x38a14107c038019c0cd04c824c0fe070), (127,0xe284781fc0f8066830417c09c04982400bc04f02400f804001f), (129,0x1c508083f812607c03c81dc0e004e), (182,0x38a141070033c19a0930388138040011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe300bec0f5402fb088d00bec34b402fb057700bec1d7402fb020700bec080c02fb034d00bec0e7c02fb06e700bec122418d5014d8190805360c0e014d828b805360c12014d81b6805360a72014d829b805360a6a014d827d8053609fa014d8012805360046014d844a805360dca014d8117805361a5a014d8551805360aee014d83ae805360d9a014d81348053604e6014d833c805360b8a014d865280536106a014d82e180536043e014d8648805360aaa014d82ab805360eda014d840480536108a0a6c800ec1c24003b0537000ec14d4003b0533000ec17dc003b0625000ec1a54003b001d00a6c2574029b0c9d00a6c1794029b0c2700a6c21ec029b04790455403ee064200fb8304803ee0c0e00fb8191803ee0e1200fb82fc803ee0bea00fb82f8803ee0bda00fb82f4803ee0a6e00fb829a803ee0a6600fb82f5803ee0bde00fb82f9803ee16e600fb8550803ee0bee00fb8312803ee10de00fb8579803ee0d2a00fb8613803ee004a00fb837f803ee12ba00fb82f2803ee0c5e00fb8389803ee193600fb8387803ee1a5a00fb85c3803ee098e00fb80f0803ee0aee00fb8256803ee040e00fb8101803ee0c4200fb8311803ee15c600fb8244803ee18d608e68001c1824000700610001c181c000705170001c0db40007036b0001c1c24000705f90001c17d4000705f10001c17b4000705e90001c14e4000705370001c14d4000704f70001c13d4000704f30001c14cc000708c30001c1eac000707af0001c0c740007014d0001c179c000705eb0001c17bc000705f30001c2ec400070aa10001c33d4000705f70001c189400070af30001c1a54000701870001c1bfc0007095d0001c182c000707130001c326c000701e10001c05f4000703450001c09dc000708e70001c33cc00070003007dc03ec02ff0a5b00bfc295402ff015d00bfc0d6402ff064700bfc193c02ff065900bfc043c02ff062f00bfc193402ff096100bfc121402ff022f00bfc329c02ff061100bfc0a4402ff062100bfc21140b81017d82f3805f60bd6017d82f7805f60be6017d8384805f60bf2017d82fa805f60be2017d82f6805f602d2017d830b805f618ee062c80a6c1824029b006100a6c1ebc029b031d00a6c1eac029b031f00a6c181c029b036d00a6c1c24029b014d00bec05a402fb017b00bec1b9c02fb001500bec05d4111d017b829481a8a02eb0c8500bac31c407f1016b828b805ae0a72016b8279805ae0a66016b8536805ae062e016b8582805ae046e016b84cb805ae121e016b83c0805ae0a12016b8286805ae0a86016b82a5805ae1916016b8298805ae1922016b8141805ae18a6016b82a782c5202d3051700b4c13fc02d304f900b4c14cc02d3052700b4c08cc02d30c8700b4c2c5c02d305c500b4c2c141005014d83048053600c2014d83d580536063e014d8303805360a2e014d81b68053606d6014d827f8053609f2014d829980536068a014d813b8053604f6014d80a6805a614ca01698009805a607ee01698643805a601d6016985348200a0027086d0009c1794002707af0009c1eac002704fd0009c004c02d308c700b4c1a2c02d3070700b4c31840735014d81b68053606d6014d813b805360c12014d8030805360f5e014d818e805360f56014d818f805360c0e014d828b8053609f6014d827e8053619e6014d8379805361426014d82e0805360dce014d86888053614da014d8638805360226014d8075805360bca014d81f183272001703230005c0444001706090005c02840017036b0005c0db4001700f10005c03bc0017055d0005c2eec001706070005c14d4001705330005c14dc001708a30005c14e4001708810005c18a4001703ed0005c118400170af90005c1124001705f70005c182c001705f30005c1964001705ef0005c17ac001705e70005c3274001705e50005c309c0017000b00a6c166c029b051700a6c0474029b018500a6c06b4029b0bcb00a6c0514029b014d00b4c29b402d3032d00b4c2a040da5014d80a2805360a2e014d8440805360bee014d82f9805360bde014d82f5805360bce014d8230805360a6a014d8299805360a6e014d8451805360c52014d827f8053609f2014d827e805361006014d866a80536190e014d837980536113e014d863080536002603bc80a2c0c7c028b052b00a2c1a7c028b03fd00a2c0b940e3d011d829a804760a66011d829b804761146011d8314804760a72011d8230804760c16011d832c804760ca2011d83dc8047614c2011d81fe8047602d2011d82328047615ce04628089c23140227071105e54002e0142000b84948002e0016011380c28044e0f5e011385bf8044e065a0113854080ef20223055d0088c0d0c022306090088c181c0223036d0088c14e4022305370088c14d4022305330088c0da402230bf90088c078c022301d70088c079c0223052b0088c118c022304670088c2be4022304490088c146c0223055b0088c2064022306bb0088c331c022302f70088c3244022302f10088c1c5c022307770088c1d94022302d30088c2b04022302650088c081c0223063f0348404260c0e010981b68042609fa010986308042602b60109806d804260a2e010983048042606d60109813b804260a6a01098299804260a6e010984518042611b60109829c8042609fe0109827c8042608aa010981c18042608be010984b0804260dc2010984358042608d20109821e80426077e0109830a8042600c20109808980426114a0109853c804260bca010986138042618e2010981ff80426190e01098084804460bfa0111808e804460222014585fc8051603ca014582ad81832023b034d008ec052c023b058d01ec4044612c2011182fb804460be6011182f7804460bd6011182f38044600c20111829c804460a6a01118299804460a6e011184518044611b601118234804460c2a0111857580446149a011183068044615ce046c8084c056c021301110084c18240213036b0084c14d4021305330084c14dc021308a30084c2bf4021301d90084c233c14ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x383048000e00c2000383038000e0a2e000381a78000e0646000381b68000e06d60003827f8000e09ee0003827c8000e09e6000382998000e000600fb807d805360bce014d800e805360be6014d82f780536029a017f8688805fe1a3e017f867d805fe08b6017f822c805fe1a7a017f8401805fe098e017f8278805fe190e017f844f805fe02fa017f821c805fe14ca017f82b9805fe002e017f8427805fe02f2017f8395805fe02f6017f80dd805fe037a017f83e3805fe0dce017f82538269a02fb03eb00bec327402fb05e500bec182402fb0d1100bec116402fb04b900bec0db402fb0d1f00bec34f402fb032100bec181c02fb036b00bec1c2402fb04fb00bec13f402fb00f100bec2b6402fb) (ReplayFast.packedGroup 2 0x1ef0321007bc182401ef0607007bc0db401ef036b007bc1c2401ef04fb007bc13f401ef0d11007bc347c01ef03eb007bc05f401ef0d3d007bc327401ef0a65007bc179401ef00f7007dc2b6401f70be3007dc0f5401f7088d007dc34b401f70577007dc1d7401f70207007dc080c01f7034d007dc0e7c01f706e7007dc131415c5))))
def a15 : List (Nat × Nat) := [(1,0x38a11007e03381520930308140060011), (5,0x38a0f00700338126071030013c092011), (9,0x2200cd0640314182093028013c090030016808002200e), (14,0xd0e5d00880338126045018008002200f), (123,0x2e8071419c093030813802200f), (132,0x7142820f0070033819a0a904c824c120070), (136,0x1c5078038019c09304802040e2049), (137,0x5d02bf0440170093028013c092030010007402200e), (142,0x170072038015209304001c40c8060028013c092030), (162,0xfd07003341820a9049818002200d), (180,0x7e033018a0c105682a4126088), (181,0x3f01f20cc06283041520930440104060020), (186,0x880330158093028013c082030010007402200e), (189,0x1f80cc060827412608c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53700d4c14cc0353053500d4c17cc035305f700d4c1a540353095d00d4c0c8c0353036d00d4c17e4035305f500d4c17c4035305ed00d4c13ec035304f700d4c13e4035304f300d4c0d0c0353057300d4c0b5c03530c5700d4c239c0353074700d4c2cd40353028500d4c0a0c0353050900d4c14040353078100d4c1d340353062d00d4c0e4c0353072b00d4c087c03530c9d00d4c2b8c03530c9100d4c1a2c035302db03514069e0e1201a7867a8069e0a7201a782f98069e0bee01a783128069e154201a785798069e0a6e01a782998069e0a6a01a7834a8069e030e01a783058069e06da01a783038069e0c1201a780c98069e034a01a784b08069e194601a781188069e0a3601a7818b8069e15a601a780d3806a6013a01a982cd806a6108a01a98148806a6186201a9859a806a6050601a982868322a034f036d00d3c181c034f070900d3c33d4034f05f300d3c17dc034f062500d3c2a84034f0af300d3c14dc034f053300d3c14d4034f069500d3c14e4034f018700d3c182c034f060900d3c064c034f01a500d3c2584034f019d00d3c0c5c034f051b00d3c08c4034f011500d3c0184034f05f900d3c1eac034f07af00d3c000c034f031f00d3c166c034f092b00d3c001c034f08e700d3c183c034f034500d3c31d4034f0d0b00d3c05ec071901a582f9806960c4a01a5808a80696176201a583048069600c201a581b580696014201a5832c806960f5601a5852a8069611ce01a5808580696020a01a582b68069602ba010c80cec0c3c033b053900cec08c4033b0ca300cec2b4415a50193829b8064e0a660193829a8064e0d2a0193845f8064e0dfe0193829c8064e06d2019380f38064e03ca019380f08064e12c20193836e8064e0bf6019381188064e19460193856882b4a021f05390087c179c021f05eb0087c17bc021f05f30087c17dc021f01870087c182c021f05370087c14cc021f05350087c1a54021f06ff0087c1c24021f06250087c0454021f0aa10087c2bcc021f06090087c0184021f06070087c0d3c021f05f90087c17d4021f05f10087c1b74021f01e50087c05fc021f014f0087c0574021f01890087c0634021f02710087c043c0c5d018d82f9806360c4a018d808a8063619ea018d85d8806360c12018d80308063606d6018d832380636011e018d852a80636021a018d83d580636020a08e680c4c179c031305eb00c4c17bc031305f300c4c17dc0313070900c4c33d40313036d00c4c17e4031305f500c4c17c4031305ed00c4c13fc031304f900c4c14cc03130a8b00c4c05f40313009d00c4c028403130b2300c4c025c0313059b00c4c25840313062d00c4c145c03130c8700c4c288c0313031304014043e0c12010f80308043e0bce010f82f58043e0bde010f83848043e0be6010f83128043e022a010f829b8043e0a66010f829a8043e0bee010f834a8043e0dfe010f836e8043e03ca010f80bf8043e02ba010f80a78043e1542010f85798043e19ea010f85b98043e0c0e010f81b68043e06d6010f827b8043e09ea010f82798043e04da010f80c48043e02fa010f83d58043e0f5e010f818e8043e0b82010f81a18043e11ce010f863a8043e001e010f80828043e122a010f80878063608fe061080c4c09cc0313026d00c4c179c031305eb00c4c17bc031305f300c4c17dc0313032300c4c1c24031305f900c4c17d4031305f100c4c17b40313053900c4c13fc031304f700c4c13e4031304f300c4c14cc0313009d00c4c02840313009700c4c166c0313096100c4c18b403130ca300c4c321c0313080300c4c0b8403130acd00c4c1c7c03130a170340405fe0be6017f82fb805fe0e12017f8550805fe15e6017f81a7805fe19a6017f85ca815b202fb070900bec17e402fb05f500bec17c402fb05ed00bec17a402fb053700bec14cc02fb053500bec17cc02fb05f700bec1a5402fb095d00bec326c02fb07ab00bec2f3c0f5d00fb8132803ee04e600fb8136803ee04d200fb829b803ee0a6600fb829a803ee0bce00fb82f5803ee0bde00fb82f9803ee0bee00fb834a803ee0dfe00fb836e803ee0a7200fb827d803ee09fa00fb83ae803ee0cf200fb8652803ee0d0600fb82e1803ee066a00fb8012803ee0b3600fb804e803ee01f6017d829e805f610fa017d8517805f60eda017d81b1805f6029a017d8682805f60f42094080a6c13dc029b04f300a6c202c029b072300a6c0be417f900fb82cd803ee066200fb8132803ee04da00fb8134803ee0a7200fb82f3803ee0bd600fb82f7803ee0be600fb82fb803ee030e00fb8305803ee0a6e00fb8299803ee0a6a00fb834a803ee0e1200fb82fc803ee0bea00fb82f8803ee0bda00fb827f803ee09f600fb827a803ee09f200fb8279803ee192200fb8408803ee142a00fb8510803ee0b0200fb811d803ee02c600fb8405803ee0c5a00fb81af803ee0a1e00fb8248803ee06ba09ec8012c14e4004b0ca50012c14d4004b0a410012c087c004b0c910012c2024004b055703b6400760c0e001d8295800760a2e001d8377800760c12001d81a7800760646001d81b6800760e12001d82fc800760bea001d82f8800760a72001d829b800760a6a001d827d8007609fa001d819080076003a002582f3800960bd6002582f7800960be6002585b9800960c4a0025843780096184e00258012803ee0bca00fb8317803ee0e1e00fb8117803ee1a5a00fb85c3803ee0aee00fb83ae803ee0d9a00fb8139803ee040600fb833c803ee194a00fb82e1803ee043e00fb8648803ee05ee00fb867f803ee1012076c800ec0c84003b0607000ec14ac003b0517000ec1bbc003b0609000ec0184003b034f000ec0db4003b036b000ec14e4003b0537000ec14d4003b04fb000ec13f4003b001d007dc17cc01f705ef007dc03dc01f70025007dc008c01f70895007dc1b9401f7022f007dc34b401f70aa3007dc15dc01f7075d007dc1b3401f70273007dc080c01f70679007dc329401f705c3007dc087c01f70c91007dc0bdc01f70cff007dc20240ed9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf500cbc17dc032f019300cbc05fc032f01c100cbc06ac032f01cd00cbc2584032f023100cbc14dc032f053300cbc14d4032f069500cbc2574032f06ff00cbc061c032f0aa100cbc2bcc032f0bb100cbc14e4032f032500cbc0334032f00cf00cbc0274032f0b2300cbc025c032f059b00cbc145c032f0b8700cbc065c035b096300d6c2b240c99019783848065e19ea0197829c8065e1946019782f98065e0bee019780c38065e0c160197829b8065e0a660197829a8065e0d2a019785d88065e06da019782fc8065e09e6019780d48065e0a62019783078065e194e019780958065e0522019783ab8065e06a6019781678065e0ec2019780cb828520353070900d4c33d40353053900d4c328c0353) (ReplayFast.packedGroup 2 0x1ad84b0806b60a7201ad80c3806b60c1601ad829b806b60a6601ad829a806b60d2a01ad837f806b604e601ad8184806b612c601ad8326806b615ca01ad843f806b6018201ad832782e82032f060900cbc0184032f070900cbc17cc032f062500cbc0454032f036d00cbc181c032f))))
def a16 : List (Nat × Nat) := [(14,0x38a11007e833815209303080c002200f), (18,0x8003fc1f00e406082f815e0ab054829c12608e), (125,0xba20f8072038019c0c506082c015e0a104f824c11c0800320104040011), (135,0x5d10e283e019c09c049818402200e), (166,0x7f83ec1f00ea07203141780b805602ac150093), (190,0x197438a11004e0260126050018008002200e), (191,0xcba1c50b0024c100079030814009e020), (196,0xba21c508803e01c00c10500270126050020808002200e), (198,0xeac703358197438a14e088033810006102f00bc02200e), (201,0x6af07203141820af04982040c2041), (203,0x1974bf21c506702bc1260790380184062011), (206,0x7e83e41e20e4062830415e093), (210,0x7563819ac0cba1c50880338100071030817802200e), (211,0xcba1c508803e419c0af049818402200e), (212,0x32e87142000f106482e01600af054824c10006102f00f0058011), (214,0x1abc2fc101072038019c0c10498240100070032015009e041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1150007c1bfc001f08bf0007c182c001f000f000bc0714002f014f000bc005c012f0961004bc025c020b00a10082c15b4020b017f0082c06b4020b034b0082c1b74020b00cf0082c1c4c020b013b0082c296c11cd00cf828d8033e0ab600cf85e28033e0d6605868050c0da4014301d90050c0794014301e10050c2214014306dd0050c17ec014305b10050c146c01430bc50050c2b44014305870050c08d415a5009782f98025e0bee009784b08025e0a6e009782998025e0a6a0097834a8025e117e0097837f8025e0e120097867a8025e0c12009783038025e06da0097811b8025e012e00a181b48028603b200a180f28028603c200a18442802860dba00a182fd802860b6200a1856882b32012f0607004bc17cc012f05f7004bc2584012f0237004bc145c012f0537004bc14cc012f0535004bc1a54012f06ff004bc1c24012f0625004bc2a84012f0af3004bc33d4012f0bb1004bc1824012f034f004bc0db4012f05f9004bc334c012f017f004bc06b4012f0349004bc1b74012f0c8b004bc0b54012f081f004bc1434012f0c93004bc1c4c012f077f004bc0a14012f0a5b03074005e0be6001783128005e022a001785d88005e0c12001780308005e06d6001780508005e03ce0017832c8005e14aa001782b68005e19b608e68007c14e4001f05f30007c17dc001f01870007c182c001f07090007c1894001f01150007c14dc001f05330007c14d4001f06950007c2a84001f0af30007c1824001f00610007c181c001f00170007c001c001f059b0007c025c001f09610007c079c0349000783848001e0bf2000782fa8001e0be2000782f68001e0bd20007829b8001e0a660007829a8001e0be6000782fb8001e0d2a000784ae8001e1936000785b98001e06460007827d8001e09ee0007827a8001e09e60007858c8001e1256000784608001e0f56000783d78001e11ce0007818e8001e000e000f800a8003e001e00cf83088033e0c4600cf840981882012f0017004bc1c24012f05f3004bc1894012f0115004bc33d4012f0609004bc0184012f0607004bc0c8c012f04ff004bc13e4012f0533004bc145c012f0237004bc025c019f00030067c023c019f0b0d0067c149c019f0c870067c1404019f08030067c265c019f031d0067c1f0c019f031f0067c03ac019f06a30067c185c019f001501d84025e0c0e0097811b8025e002e0097829c8025e0be6009782fb8025e030e009783058025e0a6e009782998025e0a6a0097834a8025e0dfe009783848025e0c4a0097808a8025e1542009785798025e19ea009783048025e00c2009781918025e06da009781898025e012e00cf81a18033e05ae00cf84738033e019e01058566804160eae010585688041605c20105836e80416161a010580f28041602fe0105863b8041602ba010580c680fca019f07090067c005c019f00970067c0d0c019f08e70067c14dc019f05330067c14d4019f05f30067c17dc019f06950067c22fc019f06250067c0454019f0aa10067c2bcc019f0cf50067c1824019f00610067c0c8c019f036b0067c0d64019f05b10067c17f4019f01d90067c0334019f07ab0067c042c019f01050067c15b4019f015d0086403360c0e00cd818980336046e00cd828b803360c1200cd81b680336164600cd85868033615ce00cd85e182c4a012f0607004bc14ac012f0365004bc14dc012f0533004bc14d4012f05f3004bc17dc012f0695004bc22fc012f06ff004bc1c24012f0625004bc0454012f0aa1004bc2bcc012f0cf5004bc2dcc012f0609004bc0184012f034f004bc0c8c012f036d004bc0dac012f05f9004bc17d4012f05f1004bc13cc012f0531004bc183c012f00970066c0d64019b05b10066c17f4019b01d90066c2954019b00cd0067c023c019f0b230067c2c34019f0cd10067c18bc019f06d50067c272c019f05e705804025e05be009781898025e0a560097811b8025e159a009783ab8025e108a009785678025e06a60097836e8025e06ba0097825c8025e03ca0097809582532002f0539000bc17cc002f05f7000bc061c002f060b000bc14dc002f0533000bc14d4002f0695000bc1bfc002f0709000bc1894002f0115000bc2a84002f0af3000bc33d4002f0bb1000bc1824002f0061000bc181c002f034f000bc0c8c002f036d000bc13fc002f04f9000bc13cc002f0193000bc0694002f0961000bc08c4002f0ca3000bc069c002f06dd000bc05fc002f01cd000bc06b4002f0017004bc033c012f009d004bc025c032f019700d4c166c0353089f00d4c145c03530c8700d4c06a40373080300dcc14c403730a1705664005e0646001781a78005e0c0e001783048005e0e12001785d88005e15420017867a8005e0be6001782fb8005e0c4a001781b68005e0326001785798005e0a6e001782998005e0a6a0017834a8005e0a72001780c38005e0c16001780d28005e00c20017808a8005e0dfe001780d38005e0dba001780bf8005e039a001780d68005e12c2001786518005e04620017845f8005e09f2001782798005e09fa001783d58005e0f5e0017818f8005e063a001780dc8005e0bf6001782958005e159a0017800b8070e0b3601c3828b8070e037a01c382988070e0b8201c381478070e0f32017c80dec328c037b02d700dec315c037b078100dec0b6c037b021f06484005e0f560017829b8005e0a660017829a8005e0be6001782fb8005e0d2a001784ae8005e0e12001785b98005e06da001782fc8005e0bea001782f88005e0bda0017827b8005e09ea001782798005e1256001784608005e11ce001783078005e002e01bd8007806f618ae01bd8308806f605c201bd82f2806f60c5a0c9c80dcc1c24037305f300dcc18940373011500dcc18240373006100dcc1eac0373036d00dcc181c03730cf500dcc17dc0373019300dcc14dc0373053300dcc14d40373069500dcc1bfc037301a700dcc1b740373017f00dcc07040373036b00dcc0d94037304c700dcc13c40373000300dcc22bc0373059b00dcc24ac11cd) (ReplayFast.packedGroup 3 0x105839f804160eba010583668041605e2010585f7804160f2a01058648804161022010582ab81d62012f0017004bc04fc012f013b004bc1b9c012f08e5004bc2284012f0a81004bc080c012f0a4d004bc052c195d001781b58005e14760017829b8005e0a6a001782998005e09fa0017834a8005e15e6001784ae8005e0ada001783ea8005e14b60017864e8005e06960017809f8005e02760017809a8005e149e001783458005e12ce001782b98005e0bc60017809380e72001f06090007c0184001f06070007c0d3c001f03230007c0db4001f07090007c14e4001f05370007c14d4001f05330007c17cc001f0bb10007c2a84001f0cf50007c17dc001f06250007c2bcc001f06950007c061c001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x105827d8041609ee0105827a8041609fa0105838980416012e010582b680416069a010580a58041602920105837280416110a0105812b804160b6201058559804160e82) (ReplayFast.packedGroup 0 0x105830380416062e0105828d804160042010582f5804160bce01058304804160a72))))
def a17 : List (Nat × Nat) := [(3,0x65d0e284401820ae049814009e041014808002200e), (7,0x197438a0ce049818402200e), (11,0x357974038a160060824c10007d030814009e020), (75,0x2e807142c00c104982000fa06102e814009e020), (80,0x1dace820f107203141820a804982040c2041), (102,0x7141fc0fd07883381920ae054824c120031), (103,0x10007e83e41e20dc0628304150093), (130,0x3a098d038a16007e03e41e20e406702a012609004001840a0020), (222,0x8003f41e40f1072032418a0b805802bc152088)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb0018c158c0063032d0018c2dcc006308950018c0f9400630c9d0018c179400630bb70018c14e4006306070018c1aa400630c970018c1b9c0063067f0018c1224006300a90018c0364006309f50018c00c4024b08e70092c04c411a50105829c8041605e60105817880416112e010586488041601860105817d82bda01b306f1006cc17ac01b30537006cc14d401b30533006cc00dc01b30aef006cc1a5401b3095d064e402a606da00a9819c802a6011e00a98045802a6012600a98354802a612ee00a982cd802a6060e0aa4801bc180c006f05f7001bc17cc006f0899001bc1b8c006f08cd001bc321411c90021801880086006e002182448008609ee0021827a8008609e600218182800860086002185bb8008613660021844b800860fde0610800ac14cc002b036b000ac28ec002b089b000ac0d34002b00a9000ac17dc002b089d000ac17cc002b014b000ac0524002b010d000ac17bc002b06ff000ac2574002b08bf000ac17ac002b0885000ac179c002b0a79000ac2e3c002b089d000ac1824002b0607000ac14e4002b04fb000ac13dc002b04f5000ac13f4002b06e5000ac3274002b0257000ac1634002b05e5000ac1d74002b0563000ac256c002b06f3000ac23bc002b0c27000ac1e54002b0271000ac09b4002b0273000ac080c002b0ca5000ac1d04002b06e7000ac1cfc002b00150010c166c00430021006cc02b401b30abf006cc239401b30031061c4005606c60015837980056091200158262800560bee0015806c800560fa200158634800560692001580978005611ca00158449800560dba0015800a8041605b2010584248041619da0105840f8041606ba010580dd804160fb205fa806cc2e3c01b30539006cc13d401b304f3006cc025c01b3013d006cc1c4c01b308e5006cc0bdc01b30343006cc324401b30745006cc087c01b3054503c0402a60c1200a98303802a606d600a9851d802a6069a00a98384802a60a6e00a9829a802a609f600a9827b802a609ea00a98299802a609fa00a9834a802a615e600a9843b802a614ba00a9845f802a61a2200a98002802a60c4a00a9822e802a607aa00a98306802a60be600a9812b802a612b600a982c6802a60bde00a983ae802a60ac600a981cf802a60f2a00a98134802a6040600a98097802a6154600a981dd802a60fa200a9809f802a6026e00a98244802a6030200a984b3802a60fea00a98054830ea019f06090067c0184019f06070067c14dc019f05350067c14cc019f056d0067c1f54019f03490067c02c4019f00cf006cc1a5401b30961006cc1bfc01b306dd006cc344401b302d5006cc025c01b3081f03894033e0c1200cf80308033e0ada00cf83ea8033e016200cf81a48033e069600cf83038033e0a2e00cf82998033e06d600cf851d8033e113600cf81918033e06da00cf829c8033e0a6e00cf829a8033e09f600cf827c8033e09e600cf827e8033e0bee00cf844e8033e114a00cf85c78033e012e00cf8067803660de600d982f1803660e9a00d983738036603d600d9809b803660a6200d9844980366116600d98313803660c3200d9837f80366117e00d9853b803660e2600d9816f830d2019f034b0067c14dc019f05350067c13dc019f04f90067c13cc019f04fd0067c1fe4019f01270067c2394019f06270067c0d14019f01330067c04f4019f06190067c1b9c019f06ff0067c14a4019f07990067c1c4c019f06dd0067c2b9c0e55002182998008606d6002183048008600c20021851d80086113600218007800860bde002182f5800860bce0021830380086069e002181918008606da0021829a800860a6e002184518008611b60021829c80086004200cf804e8033e12c200cf83708033e08d200cf830a8033e164e00cf837f8033e021600cf80868033e022a00cf81a58033e012e00cf83ea8033e069200cf80588033e01b200cf82358033e186a00cf83348033e0a3600cf82ad8033e0e4200cf840f8033e0aa200cf857f8033e05a20c90804ec0c8c013b0021004ec14cc013b036b004ec1824013b0061004ec28ec013b089b004ec003c013b05ef004ec17ac013b05e7004ec181c013b036d004ec14dc013b0535004ec0414013b0313004ec0274019f056d0067c1f54019f034b0067c0d24019f00cf0092c02c4024b06dd0092c1bfc024b06950092c0364024b06f30092c1fe4024b01270092c2394024b06270092c04cc0c3100d981a58036609f600d9827a8036609f200d982798036609fa00d9828c803660bc600d983a6803660dce00d9839d80366027a00d981a1823920163034b0058c1824016306070058c0d3c016304fd0058c2bac0163012f0058c1bcc016305e30058c1b9c016301370058c04f4016306fd0472402760c0e009d8189802760c12009d82cd80276013a00b1825a802c6064600b18010802c60a6600b1844d802c6001e00b182f7802c60bd600b182f3802c600c200b181b6802c609f600b1827e802c6069a00b180a5802c6029200b18579802c6021a00b18372802c6171e00b1837f802c612ba00b1856d802c6110a00b18373802c6008600b182d8802c604ae00b182c6802c6098a00b185bb802c60ac600b1844b802c604da00b1805880366179a00d9806d80362020b00210082c17ac020b05e70082c181c020b01150082c1bfc020b07130082c005c020b00970082c15b4020b07d10082c0d34020b014b0082c0524020b06e50082c2214020b058d0082c2e3c020b06f30082c0414024b012f036e404560a66011581b58045614760115844d8045606da0115829b804560a6a0115827d804560d2a0115808580456012e01158086804560faa0115808a804960c320125831380496024e01258092804b60de6012d8472804b60886012d84c2804b6027a06e6808ac0db4022b04fd008ac04cc022b0137008ac113c022b08e5008ac1b9c022b012d008ac31840de5010d829b804360a6a010d80a180436028e010d830c8189a021705370085c14d40217056d0085c1fcc021701430085c18640c4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5eb0061c179c018707090061c13ec018704fd0061c1b34018704b30061c031c018700c30093c2024024f06e50093c2bdc024f03510093c158c024f095b0093c0be4024f032d0093c1bc4024f04330093c2e64024f06e90093c0494024f03270093c0824024f0ce10093c10ac024f04c90093c076c024f013f0093c05fc024f01c103ec404960c0601258384804961132012582f5804960bce012584ad804960de2012585cc8049609fa0125827d804960ac601258196804960be6012582fb80496154201258379804960062012581028049608560125857980496025e012580ed82002006305eb0018c179c006306f30018c180c006307090018c22640063095b0018c1bc400630b990018c13f40063) (ReplayFast.packedGroup 2 0xc783848031e0bf200c7827d8031e09f200c782788031e03b600c7809f8031e100200c785aa8031e069200c783078031e03d6074c8061c0d8c0187035f0061c0d840187033f0061c14dc018705330061c14d4018708990061c17cc018705f70061c1a54018708950061c180c0187))))
def a18 : List (Nat × Nat) := [(10,0x1c50b00338126080030817c0a0020), (16,0x31a15f82220ff07e83b81c80de06082f812602000e8064022004), (24,0x3a098d038a0ff06f030017c0ae04f827013009303e81e4080038), (27,0x6ae31a07142200c0057024c12002000e806402200e), (78,0x7142c00f106702a0126080030814002200e), (84,0x1d0438a0ff077038419e0c004980c405e011), (88,0x2e807142c00ce04982000f206102f01740b2011), (97,0xe826340e283fc1f60f706f030015c09303c810007e037), (99,0xcba0b8054826412607d03c81d80c205e02800e004001d), (103,0x2e807142c00ce054824c10007003081780a0011), (108,0x18d0ba01c508803841800ae04982400a0030010007403200e), (130,0x63407f83ec1f20f7072024c07e02f), (133,0xe046c30b0024c10006102e014009e020), (134,0xe046c304981840be04f), (138,0x381174038a16007e0304126080030814009e020), (146,0x74131a07141fe0de06002f815c09f04c024c0fa07903b01d0080038)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5819f8029604b200a5811680296174200a5835e80296112e00a5812080296039200a584b380296096600a580ca8029606c600a58267802960ce600a5824a80292026b0705009ac1aac026b06a9009ac14dc026b0533009ac14d4026b0695009ac22fc026b05fd009ac14e4026b0187009ac182c026b0603009ac193c026b0709009ac2264026b0aa1009ac1abc026b04f1009ac17e4026b05f5009ac18ac026b05eb009ac179c026b0345009ac0d94026b01cd009ac0704026b0ba1009ac2484026b033f009ac2bdc026b0b71009ac1484026b0523009ac23d4026b0c5d0373404ce0a6e01338299804ce060e0a1e8098c22dc026308d70096404be0e0a012f8303804be0562012f81b6804be0a72012f829b804be0a6a012f8299804be06d2012f8357804be107a012f850f804be0592012f864b804be050e012f8421804be0eaa012f8399804be0b92012f82a8804be0e7e012f83b8804be047e08088096c04e4025b01b503ba4049608620125825f804960d52012583038049606da0125844c804960e12012582c18049611ce012584b5804960686012580988049602de0125861481f12005f07090017c2264005f0aa10017c17cc005f05f70017c180c005f06070017c1664005f03cf0017c2aa4005f0b730017c0f94005f05f90017c17d4005f062b0017c17ac005f05e70017c3274005f05e50017c2ad4005f0aa30017c166c005f04f10017c105c005f03610017c14dc005f05330017c14d4005f06950017c14e4005f042f0017c182c005f06a90017c1aac005f036d0017c10ac005f0aaf0017c076c005f004d0017c05fc005f01550017c06ac005f01c10017c20c4005f08e70017c3334005f089f0017c0234005f05050017c1454005f0d050017c1bcc005f09f30017c248c005f002f04b34031e091208508046c12f4011b04ff0046c13ec011b090d0046c1c54011b035f0046c2854011b0163035c401360856004d8384801360bf2004d82fa801360c56004d82f5801360bce004d81968013600a2004d80268023606f2008d8379802360b96008d828a815d2008f03650023c1c24008f05f90023c17d4008f062b0023c17ac008f05e70023c181c008f08950023c031c008f032d0023c2b7c008f03cf0023c0314008f0af70023c0234008f0afb0023c10ac008f004703734031e09e200c781b28031e082e00c781b08031e0a6e00c782998031e0a6a00c7844c8031e0be600c782fb8031e0d2a00c7837f8031e0e1200c782fc8031e0bea00c783158031e0bd600c782f38031e154200c783018031e0c0e00c7827f8031e09f600c7827a8031e09e600c7827e8031e018e0125837980496097e01258096804960dca0125837b804960ac6012584ad80496006201258092804be0536012f814f804be0de2012f8102804be06be012f85cc804be0856012f83b5804be121a012f867b804be15e6012f8289804be0af6012f82cd804be0e6a012f82a3804be13de012f83a78183a025b07090096c17e4025b05f50096c18ac025b05eb0096c179c025b03650096c031c025b06f30096c12fc025b08950096c13c4025b04170096c1aa4025b06ab0096c14dc025b05330096c14d4025b08990096c17cc025b05f70096c1a54025b061d0096c14e4025b06070096c325c025b0aa10096c10bc025b060b0096c180c025b04ff0096c13ec025b0aa90096c0314025b0af70096c0234025b042b0096c2abc025b012f0096c05fc025b08010096c0704025b035f0096c2434025b07730096c144c025b059b0096c27bc025b08e70096c04ec16c1008d857b802360e12008d844c8023616e6008d83018023607ca008d82fc802360bea008d8315802360bd6008d82f380236193a008d82f280236112a008d85db802360d56008d829b802360a66008d829a802360be6008d82fb802360d2a008d829c80236085e008d8305802360d52008d832380236082e008d83038023609fe008d827d8023609fa008d8096802360b36008d850e802360a0a008d85bd802360486008d817d80236066a008d86488023605ea008d82d98023619ee008d8183802360662008d821680236173a008d8046804ce031607bc8096c2bdc025b07090096c2264025b0b730096c180c025b03e50096c17e4025b05f50096c18ac025b05eb0096c179c025b0c9d0096c1794025b0bb70096c1aac025b05370096c14cc025b05350096c17cc025b05f70096c1a54025b05390096c10bc025b060b0096c1aa4025b06470096c105c025b06070096c325c025b04fd0096c144c025b0c2b0096c0cc4025b06630096c1a9c025b02fb0096c1cfc025b0b690096c0c1c025b03350096c10b4025b08470096c2eb4025b0a050096c062c0f7900c783558031e0a6e00c782998031e0a6a00c7844c8031e0be600c782fb8031e0d2a00c7829c8031e085e00c783058031e0d5200c783018031e0e1200c782fc8031e0bea00c783158031e112a00c783238031e082e00c781b08031e0bd600c782f38031e0c0e00c7864b8031e09fe00c7827d8031e0a2a00c782c28031e121a00c786158031e0e2a00c781af8031e066200c783318031e142a00c78063804b6079e012d8062804b615ee012d8353804b605f6012d868e804b60e7e012d8291804b6025a013382d1804ce10d201338183804ce03d201338307804ce085a01338423804ce0de2013384de823aa025b036d0096c13ec025b083f0096c2524025b0b7d0096c1e34025b07430096c0a1c025b057306124031e064e00c782198031e09e200c7844c8031e0be600c782fb8031e0e1200c785508031e0c0600c783038031e06d600c782c18031e0a6e00c7827d8031e0a6600c7827e8031e0eba00c782b18031e12b600c7814d8031e053a00c780ff8031e041200c782b58031e0de200c782158031e173200c785798031e0c8200c782648031e03b600c7809f8031e018e012d80bf804b6093e012d80a9804b60382012d83f4804b61496012d832e804b6063e012d84b5804b606ae07788093c2ddc024f03690093c0c0c1709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6030052c193c014b08990052c2f64014b06af0052c13c4014b07090052c17e4014b05f50052c18ac014b0ba30052c2254014b03450052c13fc014b04fd0052c2484014b0af70052c0294026f0357009bc23d4026f08d7009bc19ec026f0879009bc089c026f0521009bc0644026f0353009bc225c026f0243009bc0cfc17a500a5829b802960a6600a5829a802960d2a00a5845f802960bfa00a58278802960d5e00a584908029615ee00a58382802960d5600a58354802960a7200a580c3802960c1600a58301802960c9e00a5844c8029617b200a5838480296154200a582fc802960bea00a5831580296174600a5844a8029606ca00a5827f8029609fa00a5862e80296076a00a58291802960b6a) (ReplayFast.packedGroup 2 0x2730365009cc13fc027304fb009cc13f402730af7009cc2dc402730505009cc04dc027307dd009cc0d7c027301950486404de06c6013780d7804de16d2013781158184a014b07050052c1aac014b06a90052c14dc014b05330052c14d4014b06950052c22fc014b05fd0052c14e4014b01870052c182c014b))))
def a19 : List (Nat × Nat) := [(23,0x7141fe0e006002f815e09303e81e4080036), (35,0x1c507f83781800be057024c10007d03c810007e036), (38,0xf807003141800b7049810004201f), (70,0x75638198d038a17807f839017c0b805b824c10007d03c819006c029), (82,0x6af0be03f81e20d0067830012607d03c816409a040), (99,0x4700b803b010007c03a019), (146,0x7142f00f807083001260740260100052019), (147,0x3fc1fa0f807703901bc0c005f02dc126040), (150,0x5f010007d03601ac0b604d), (151,0x1f80f807203841980c9060024c102079), (152,0x1d58e0617c07202000fa07203301900b604d), (153,0xff07e03c41c20d80678330192093), (154,0x6af0b083f818009303e81e409a040), (155,0xeac72d05f02ec15e09a03f81f40f603a), (156,0x1d58e5a6340bf03f817c0af04982000fe07d03c81b80bc03a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x641006ac2df401ab0353006ac1a1c01ab08c9006ac0c7c01ab00d5006fc226401bf03b5006fc10cc01bf0399006fc10ac01bf0aaf049840356069a00d583018035606d600d5829980356183200d582dc8035616ca00d5806a8037e01ca00df80ad8037e025600df806f8058609b6016182708058609c60161834c80586133e08888095c160c0257096f0095c0e6c025703a70095c0e3c0257012b03464037e0b7200df860c8037e01aa00df80ad8037e0c0600df806f8058608ca016183fc8110a01bf05b9006fc306401bf00d5006fc06fc01bf00e7006fc037c02c3034500b0c180c02c3060700b0c2d4c02c3015d00b0c242c02c3088100b0c0ef402c30c4302314057611ca015d81e8805760816015d8376805760306015d801381ec202ab053300aac050c02ab060100aac0db402ab060700aac0ae402ab014100aac051c02ab0b4300aac054c02ab0b0700aac200c02ab0aa500aac0c1c02ab0af700aac14e402ab053500aac13fc02ab04f900aac13cc02ab064500aac0b3c02ab015500aec148402bb050100aec328402bb050f00aec14c402bb068700aec147402bb027d00aec1dac0e9d015581ab805560a7a015581b4805560c0201558301805560c0e015581b68055606d60155857b8055609ee0155827a8055609e60155827e805561a3a015582d2805560e6601558282805560a120155819e805560a46015585b48055604ee0155814580556165601558324805560efe015581b18055605fe015581558055612b6015580fc8055602aa015d82b280576076a015d821980576084e015d81cc8057610b6042a80aac1c2402ab05f900aac17d402ab05f100aac306402ab05b900aac055402bb00d500aec164402bb0b5b01e54055602b6015580df8055612aa01558232805560b8e01558221805560752015580a581fe202a7014300a9c180402a7060700a9c050402a70af700a9c14dc02a704fd00a9c2dc402a7052100a9c054c02ab053d00aac201c02ab05a505b44054e15ee015380a18054e16e2015382918054e0a42015382848054e0a0a015383008054e06da015383038054e0572015380a08054e028e015385a18054e154a015381b48054e06d60153829a8054e0a660153829b8054e11460153846d8054e0b060153829c8054e09ea015386488054e101a015385148054e06aa0153839c8054e164a015381a98054e05aa015380f48054e0d0e015383c48054e0e4a015380a980556086a015584bd8055607560155865f80556088a0155823980556145a0155860c8055616a60c3c80a9c180402a7060700a9c050c02a7036d00a9c0ae402a7014100a9c051c02a70b4300a9c2a9402a70b7100a9c141402a7050900a9c28a402a702d500a9c1e2402a7072500a9c13d402a7080d00a9c1ce402a701e900a9c14e402a70c9100a9c0d5402a70af700a9c148c02a7033d00a9c0da402a7060300a9c1c2402a705f900a9c17d402a705f100a9c14dc02a7053500a9c14cc02a7013f00a9c2efc02a70a2b00a9c306402a7087f00a9c16e402a700d500a9c038402a701cb00a9c22ec02a7060b00a9c052402a705ef00a9c17cc02a70bb100a9c17dc02a70c0700a9c1a5402a7064f0581405260bd60149844a805260bce014985c880526004e014985f581bca028f060100a3c0db4028f053900a3c327c028f02eb00a3c0ba4028f053f00a3c140c028f0b7100a3c14141451014383008050e0c0e014380a08050e0572014383018050e06da014381b58050e15ee014383848050e0bf2014382fa8050e0be20143829c8050e09ea014384928050e0a4a014385f98050e18020143868e8050e16f6014386028050e0a02014381708050e06c6014384ca8050e0e5e014383228050e1922014384068050e0a7e0143813c8050e171e0143867a8050e0d52014384258050e0b8a014385a18050e0efa014385a58050e0b4e014382f78050e1456014381888050e0a3a014381ac8050e03f6014385df8050e0bd6014383e08050e1102014385a48050e02e2014380e58050e00be0c6e80a0c0ae40283060100a0c0db402830af700a0c14e4028304f700a0c07d4028302ed00a0c174c028306f500a0c2d0c0283022700a0c08ac02830c9100a0c2ca40283021f00a0c2d340283074700a0c2cfc028302e700a0c2d040e65013f8300804fe0c0e013f815c804fe06da013f857b804fe0e12013f82fc804fe0bea013f829c804fe09ee013f8315804fe1746013f8354804fe112a013f82c7804fe03ea013f82e9804fe0dea013f8113804fe0456013f8648804fe0446013f8594804fe043e013f85a6804fe0e8e013f859f804fe05ce013f85a081cca027b0a2b009ec12d401ad006b829b801ae0a66006b829a801ae0be6006b82fb801ae0d2a006b8384801ae19ea006b85d8801ae175a006b8505801ae0f76006b819c801ae00d6013d80b0804f60b86013d82cd804f6043e0a14807cc05e401f3014103ba403260bd600c982f380326039a00c9827d8032609fa00c9807c803260192013d8372804f615be013d8392804f60c86013d8196804f60856013d83fc81bca01f30537007cc14cc01f30535007cc226401f305f3007cc17dc01f30695007cc13fc01f304fb007cc105c01f30aa3007cc243401f308bd007cc08f401f3059b007cc0d7c01f30a15007cc0cc401f30165007cc03e410a5013b81b2804ee1756013b844c804ee03a2013b80e7804ee16e2013b819e804ee0a0a013b8300804ee06d6013b8384804ee0862013b85ab804ee11ce013b84bf804ee156e0416809ac1c14026b06a9009ac14dc026b0533009ac14d4026b0695009ac1aac026b061d009ac22fc026b05fd009ac14e4026b0187009ac182c026b0603009ac193c026b0899009ac2f64026b0709009ac2a84026b0607009ac04d4027706af009dc17e4027705f5009dc18ac027705eb009dc179c02770ba3009dc2254027704fb009dc13f402770ba1009dc0cfc02770139009dc195c027706e5009dc07dc02770adf009dc1e740277032d009dc26fc0855) (ReplayFast.packedGroup 3 0x831002cc034c00b300d7002cc068c00b3032d002cc016401bf0b5d006fc2bec17150083827b8020e09ea008382798020e082e008382048020e0aca008382198020e07ea008382138020e0856008380418037e106200df80d18319201ab0601006ac181c01ab0141006ac0ae401ab0603006ac0db401ab0af7006ac1c2401ab0539006ac14dc01ab0535006ac13d401ab0533006ac13f401ab0143006ac051c01ab0b43006ac2a9401ab0369006ac054c01ab0307006ac2c1c01ab0155006ac324401ab080d006ac202401ab0355006ac1a9c01ab02fb006ac347401ab0ccf006ac2da401ab0505006ac142401ab033d006ac148c01ab034d006ac174401ab0335006ac1cdc01ab0739006ac2c9401ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x441003ac106400eb043f003ac0e6c00eb0695003ac13c400eb00b7003ac24fc00eb060b003ac017c00eb09e5003ac2db400eb007503504034e183200d382ff8034e0c0600d381b68034e06d600d382998034e01da00d3844d8034e00b200d3836e8034e074e00d3837f8034e021a0a0e802cc2d3c00b305ff002cc0dac00b3016f002cc30fc00b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5ff003ac0db400eb036b003ac09dc00eb0083003ac2d3c00eb0c19003ac09ec00eb0345003ac14e400eb0537003ac14d400eb0533003ac124400eb00d3003ac239400eb) (ReplayFast.packedGroup 0 0xeb))))))
def a20 : List (Nat × Nat) := [(44,0xfc070030016c0ae056024c10007d03c818409204101e00e0052024), (53,0x3ab197438a17007702f815e09304702000fa07103701b009e049), (58,0xfc07c038019a0c005b02b815809804982000fa06101e00bc05a029), (65,0x3f01f00e0064030016c0ae056024c080029), (100,0x75631a05fc1f20e4067830017c0b8057824c12208003f81b80c805e027812408003f), (106,0xf106002f816c0b0054824c12203a), (124,0x5f010007d03d013405a01d), (149,0x5801f00e00640278130093040013c040018), (154,0x6af0bf03f818009303e81e409a040), (157,0x5fc1fc0f805f024c10007f03e81e808003a), (158,0x18d82800c005b02b810007f02080f0060029), (159,0xf106002f816009304881fc08003a), (160,0xf106782f816c0b0057824c12203a), (164,0x18d02fc11e05c02b814c09804982000fe05e027810407c01f), (174,0x38a12e06402b813c093035019009e04c02400f806002a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x510030c2b7400c302570030c093c00c304070030c2f7408490051827b8014609ea0051827980146082e005182b28014608560051812f801460b260caa8014c0cb4005303230014c12740053049b0014c0cec0053070d0014c0db4005307090014c17e4005305f50014c160c005305390014c14dc005305350014c13ec005304f90014c0c94005305330014c0c9c00530ac10014c2594005306c90014c013c005306070014c180c005300290028c0d3c00a300610028c0144010307670040c10bc0103062b0040c0f94010308990040c1aac010306a90040c32b4010308d90040c182c01030c9d0040c17cc01030b730040c2b7c0103097d0040c1954010305e50040c17dc0103033f0040c2bdc0103052d0040c14bc01030c270040c1a54010303f50040c32ac010304330040c325c010305990040c15e40103025f0040c1024010308f10040c0a6c010308970040c021c01030cd90040c255c010300810044c23ec011307cd0044c10b4011303570044c33ac0d39004f83868013e06da004f82798013e0a66004f827e8013e0a52004f86308013e0b8a05308014c13f40053032d0014c0cec005304fb0014c13e4005306c90014c1c340053036d0014c0224005305750014c2644005309650014c1c24005306070014c00a4009f00910027c02fc009f08990027c0fd4009f08210618400a60e1a00298301800a60c0e00298196800a606760029827d800a609f200298364800a606da00298044800a60aea002984b2800a6064600298560800a6093a002981b5800a60a6a00298299800a60a6e00298451800a609fa00298042800a60e160029857b800a601a60029825c800a60196002980148013e009e00d58239803560dba00d585a580356088200d5802f803560dca00d581618035601de00d5846580356059600d5839e803560f2e00d58467803560cce00d5819080356063e09dc8069c0c8c01a7070d0069c0db401a7033b0069c259401a70ac10069c021401a7070b0069c2bdc01a706030069c13f401a704fb0069c13e401a706c90069c15d401a709910069c128401a707090069c17e401a705f50069c14e401a705370069c14d401a704ff0069c13dc01a704f50069c13cc01a705330069c10bc01a7062b0069c226401a704350069c1aac01a706a90069c2e7c01a705650069c10cc01a703f50069c182c01a705f30069c30c401a70b990069c06cc01a704090069c1abc01a704b30069c17dc01a706550069c2a8c01a704170069c1a5401a705090069c089401a7064f0069c08e401a709db0069c18ec01a705450069c1a6c085900bf8386802fe0c0600bf8303802fe065a00bf824e802fe093600bf81b6802fe0e1200bf829c802fe0a6e00bf829a802fe09ee00bf827a802fe09f200bf8279802fe0a6600bf827e802fe059200bf8048802fe085e00bf844c802fe0d5600bf8354802fe0aca00bf8305802fe0be600bf8618802fe173200bf82fb802fe058600bf8614802fe115a00bf834a802fe176600bf83cb802fe12c200bf818f802fe013600bf832c827f20123032d0048c013c01230c190048c1b940123025f056f402260676008981968022612ca008983868022606da0089827e80226103a0089821d802261102008982ae802260bee00898450802260be600898630802260caa008982f78022611320089829780226095a008980278022619560089820f802260dca0089812f8244a010b04ff0042c13e4010b04f30042c14cc010b05010042c14b4010b050f0042c1954010b05c50042c33a4010b06b704014017e0802005f840e80ff2009704fb0025c13e40097032d0025c20940097055f0025c1bcc0097005f0025c012c010b03fd0042c1c940791007f827d801fe09f2007f8196801fe0abe0cc4803cc022400f3059b003cc023c00f30085003cc024400f30339003cc17fc00f30607003cc0cdc00f3036d003cc14d400f30533003cc14dc00f308a3003cc236c00f304fb003cc13e400f30885003cc25e400f30405003cc0e2c00f306ff003cc1a5400f305f7003cc2e3c00f305f3003cc163c00f305ef003cc2a9400f305eb003cc0da400f305e7003cc01e400ff0591003fc0cb400ff0825003fc157c1989007982f3801e6098a00798260801e602e200798373801e601aa0079810081e4a00d303f10034c14dc00d305330034c14d400d308850034c1bfc00d306950034c17dc00d305f30034c17bc00d305eb0034c179c00d30c9d0034c179400d304ad0034c228c00d308db0034c13e400d304fd0034c019c00d300e70034c165c00d300d70034c0cb400d3033d0034c131c00d304c50034c05c400d3097b0034c1b9c00d3038b0034c1e6c00d300610034c0b140c51006785db8019e0a6a006782998019e0a6e006784518019e09ee0067827a8019e09e6006785708019e0f62006780348019e00ce00798349801e600f206108031c165c00c700d70031c199400c7032d0031c131400c70af70031c1b6c0dcd002782ff8009e06d6002781b68009e01e20027819b8009e0c06002783038009e0e12002782fc8009e0bea002782f88009e004e006380738018e00fe0063809e8018e094609b68013c2e44004f00630013c2b84004f07d70013c2754004f05e50013c2f44004f0027005fc1c940e1d00b7805f802de016e0424803ac130c00eb0c65003ac038c01ad005982ff8016606da005981b58016604f60059813b801660b3600598279801661016005985fe80166067a00598041801661832005985a78016600b200758440801d607fa00758208801d608ca00758231801d6083e00758620801d6016e00d6802cc166c00b305ff002cc0db400b3036b002cc09dc00b30083002cc2d3c00b30345002cc034c00b30491002cc016400eb0443003ac11c400eb03a9003ac017c13c500598248801660bfe005981b68016606d60059813b8016601060059860c801660a6e0059829a801660a660059803a801660cce0059802c8102a01a7059b0069c1c2401a7089f0069c100401a703930069c017c02cd) (ReplayFast.packedGroup 3 0x5d812f8244a00a305350028c14cc00a305370028c228c00a300490028c084c00a3020d0028c18a400a308810028c1bcc00a306ff0028c17dc00a304bf0028c12ec00a304b10028c12dc00a306dd0028c17cc00a3059b0028c296400a305ef0028c119c00a30abb0028c2f7411290049819d801260e1a004981b6801260a52004982e28012609fe0049827d8012609f200498279801260a660049827e801261502004983cd80126154e0049829880126130a004983798012609760049825b801260b3600498643801260bc2004985558012605fa0049818c8200a0053070d0014c0cb4005300290024c1bcc009304bf0024c12c4009304b70024c0174009300490028c182400a306e50028c2b7c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc270030c2e6400c305f90030c17d400c3062b0030c17ac00c305390030c10bc00c3060b0030c1aa400c306ab0030c181c00c309130030c325c00c3025d0030c30ac00c3033f0030c102400c303310030c336400c300a90030c2b8400c3007b057740176082e005d8384801760bf2005d82fa801760c56005d857a801760812005d85d180176086a) (ReplayFast.packedGroup 1 0x30c105c00c305370030c14cc00c305350030c226400c305f30030c17dc00c306950030c1bfc00c307090030c2dcc00c306030030c179400c3))))
def a21 : List (Nat × Nat) := [(19,0xe106002d812608003f812408203e01b80c005e029), (20,0xba009d04980e4042011), (36,0x17401820a004e824c120039), (37,0x5d006782a413a0930488104058021), (39,0x1900c105c0274132093), (40,0x174018209d04982400c0039), (44,0xfc07c038019a0c005c02d815c0ac0540260126080), (46,0x7c83001700a904f824c080036), (47,0x2b013a09904981e00c002c), (48,0x5a60e283fc1f20e106002e012604001b0080032011), (49,0xba0140066830012608002080f8070030), (51,0x3a015f825c093037019009e03e01b80c005e004), (52,0x1fc0c004982000fc06e032013c08203e01b80c005e004), (58,0x30010004902080f807003701800bc05a029), (60,0x2800fe06002d812607e02080e006202f), (63,0x174015209c0498244082021), (66,0x3f81900c506002e015a0a90500274126011), (91,0x1fc0b6049810407e02f), (105,0x1fc0f8060028013a0990498100072011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b846d8022e09f2008b827e8022e058e008b85cb8022e0f32008b858f8022e063e008b814c8022e1796008b83b78022e0f0e008b80e28022e029e008b80c28022e06c6008b81b48022e0faa008b86718022e088a008b84bc8022e020207b88040c13e4010304730040c16b401030ab70040c030401030b3d0040c165c010300db0040c03840103015b0471400060e1a000183018000600520001819d80006065200018384800060a720001829b800060a6a0001827b8000609ea00018279800060a66000182178000607ca0001844c800060d5600018354800060c160001864e800060be600018550800061732000182f2800060bee0001834a800060102000181cc800060ad60001810780006079e00018440800060296000180008022e0aca008b825e8022e0966008b82cd8022e082e008b80438022e086a008b83578022e156e008b83278022e02fe008b819f8022e039a0aec8043c105c010f05370043c14cc010f05350043c2264010f05f30043c17dc010f06950043c1c24010f070d0043c2dcc010f06030043c309c010f0b990043c14e4010f042f0043c182c010f06a90043c1aac010f036d0043c13fc010f04f90043c13cc010f0c2b0043c0cc4010f02210043c0874010f06630043c2854010f04090043c060c010f007d0043c021c011700930045c0fd40117042d0045c14b4011705010045c2a5c011708170045c25b4011706b705fe401f6006a007d803d801f6018a007d857b801f60a46007d83538347200f704f7003dc13d400f704f3003dc280c00f707d7003dc241c00f7007d003dc01ec0117047d0045c1efc011707ab0045c120c0c210035827b800d609ea00358279800d6067e0035812d800d61406003583eb800d6120e0035857b800d600fa0035823e800d60f7e0035801a81842000308990000c17cc000305f70000c22040003070d0000c180c0003014b0000c14dc000305330000c14d4000306950000c1c2400030b730000c309c00030b990000c14e40003042f0000c182c000306ab0000c17e4000305f50000c18ac0003033b0000c13dc000304f50000c13cc000300cb0000c035c0003059b0000c12bc000304170000c244c0003025d0000c30ac0003033f0000c096c000304090000c0cc400030af70000c022c00030cd90000c2b84000309070000c01f400030001006fc1efc01bf003503084035e0a7200d783868035e0d5200d783038035e192e00d7844c8035e0be600d782fb8035e110200d783558035e0a6e00d782998035e0a6a00d7834a8035e0c3a00d783018035e0e1200d785cc8035e154200d782178035e0c1600d7819d8035e06da00d7827c8035e09fa00d7805f8035e084e00d786188035e01aa00d782198035e01ae00df806f803960f3200e58285803960a5a00e581fa80396013600e586758039605aa00e5846480396186600e581788324201370537004dc14cc01370535004dc1a5401370961004dc2ecc013701df004dc19640137009b0072c1edc01cb018f052d4038e09e600e382998038e0d1e00e3867581a7201bf034b006fc0a5401bf0289006fc0a3c01bf00df0071c10b401c70ceb034e4037e0a6e00df82998037e0a6a00df844c8037e0be600df82fb8037e0d2a00df829c8037e085e00df83058037e094200df824d8037e03be00df852d8037e031e00df80e08037e14c200df832e8037e0fb200df804d8037e012600df82768037e06c600df81fa8037e081200df83098037e0452077a806bc10cc01af0899006bc17cc01af05f7006bc1c3401af0603006bc1c2401af0b99006bc14e401af042f006bc182c01af06ab006bc0db401af031f006bc0a4c01af0299006bc07bc01af03f5006bc035c01bf0ceb034e4035e0a6e00d782998035e0a6a00d7834a8035e093a00d7824d8035e12c200d785d98035e013600d780ef8035e0cb209fc806ac1c3401ab036d006ac13e401ab04fd006ac0c0401ab052f006ac156c01ab02c7006ac1e1c01ab029903cc4032e113200cb82f98032e0bee00cb84408032e0e1a00cb83018032e029600cb829b8032e0a6600cb829a8032e0d2a00cb83848032e173200cb829c8032e085e00cb83058032e0d5200cb83558032e064600cb819d8032e09f200cb827e8032e086a00cb86558032e0c9e00cb82978032e011200cb82578032e0b3600cb85738032e07ea00cb805f8032e084e00cb86188032e058e00cb85cb8032e0f3200cb84b08032e063e00cb804d8032e03aa00cb83288032e030a0936805fc13ec017f04f9005fc07ac017f02bf03a64022619d20089827c8022609fe00898655802260a5e00898287802260e1a00898355802260c060089829b802260a660089829a802261132008982f9802260bee0089834a802260a7200898217802260c160089835480226086a0089832780226110200898384802261732008983038022606da008981b58022609e60089820b80226011200bf82cd802fe0b0e00bf8048802fe0a6200bf8214802fe15d200bf84b0802fe184600bf85c0802fe19b600bf85d7802fe031e056c8048c14bc012304f90048c13f4012302c70048c07bc0f3100898386802260d520089829c8022609f60089819180226086a008985cd8022608120089827f80226082e0089845e80226192200898655802260a5e00898355802260c060089829b802260a660089829a802261132008982f9802260bee0089834a80226085e00898305802260c9e00898674802260e12008982fc802260bea008983158022606d6008985738022615460089810e8022607ea0089819f802260472008984c58022606be00898213802261862008981638022605ba008985cb802260f0e008984b08022606d20089804d80226147a084c8040c0c8c0103033b0040c1c340103036d0040c13dc010304f50040c13cc010303270040c12fc010304bb0040c12c4010305650040c166c0103005d0040c1e14010301fd0040c018401030ce90040c32ac01030ae70040c14bc010306ad0040c0c340103081b0040c0a640f0d) (ReplayFast.packedGroup 2 0x4228045c0004011704b70045c1bcc011701ff0045c32bc011704b50045c166c0117070d0045c180c011700290045c0cec0117036d0045c13cc011705330045c264c01170ce90045c32ac0117052f0045c2b9c011700230045c1bbc0a61002382978008e0046008b81918022e0e1a008b81b68022e06d6008b829a8022e0a66008b829b8022e1146))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6950049c29e400f5008b80008022e096e008b83798022e03fe008b86578022e041e008b825c8022e095a008b83868022e0c06008b80148022e0676008b80458024e0102) (ReplayFast.packedGroup 0 0x11f05330047c1b74011f06670047c1bfc011f008f0049c02f40127))))
def a22 : List (Nat × Nat) := [(0,0x2e8030014209d0498100072011), (17,0x2e803f81fa0f907a03341900b8056027412606e03081780a004f020808003e011), (26,0x2bf03fc17e0b704981b80bc05001800bc04c02000f804401c004), (61,0xafc09303701780a003e01800bc04c02000f804401c004), (62,0xafc0ff07582dc15c09d04981b80bc05001800bc04c02000f804401c004), (64,0xfe07c03801800b805b827813209303c018409e04101b008003e011), (67,0x15f81fe0f806002e015209d04c824c0bc04001b008003e011), (68,0x1fc0f9070030017009d04c824c0bc04001b008002200e), (69,0x5d02d303f81800a104e824c0dc06102f0140072011), (71,0x57e0e283e01b40d6057024c0f006e02f0140082026010007c02200e), (72,0xfd06682b413a093), (77,0x3ab1abc1f80f004981f40c806102f01500a004f02480b4040011), (95,0x1f20c905c02a4132093), (106,0x1fe0fd07c833413a093), (107,0xff07c83801800a904e826412605e02000e4040011), (113,0x3e41e20ee076039019e0c506002a4126011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1701 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1701 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1701 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1701 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1701 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1701 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1701 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1701 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1701 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1701 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1701 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1701 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1701 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1701 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1701 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1701 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1701 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1701 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1701 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1701 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1701 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1701 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1701 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1701 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1701 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1701 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1701 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1701 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1701 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1701 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1701 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1701 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1701 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1701 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1701 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1701 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1701 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1701 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1701 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1701 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1701 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1701 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1701 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1701 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1701 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1701 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1701 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1701 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1701 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1701 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1701 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1701 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1701 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1701 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1701 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1701 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1701 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1701 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1701 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1701 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1701 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1701 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1701 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1701 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1701 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1701 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1701 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1701 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1701 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1701 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1701 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1701 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1701 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1701 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1701 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1701 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1701 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1701 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1701 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1701 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1701 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1701 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1701 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1701 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1701 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1701 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1701 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1701 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1701 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1701 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1701 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1701 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1701 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1701 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1701 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1701 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1701 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1701 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1701 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1701 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1701 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1701 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1701 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1701 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1701 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1701 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1701 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1701 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1701 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1701 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1701 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1701 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1701 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1701 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1701 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1701 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1701 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1701 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1701 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1701 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1701 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1701 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1701 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1701 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1701 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1701 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1701 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1701 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1701 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1701 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1701 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1701 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1701 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1701 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1701 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1701 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1701 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1701 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1701 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1701 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1701 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1701 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1701 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1701 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 54, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1701 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9270) : outRef i%2≠0 → outRef i/2<1701 ∧ newAt (outRef i/2)=i := by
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
        · by_cases he135_140 : i<8960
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
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9270 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9270 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9270 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9270 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9270 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9270 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9270 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9270 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9270 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9270 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9270 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9270 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9270 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9270 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9270 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9270 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9270 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9270 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9270 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9270 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9270 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9270 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9270 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9270 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9270 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9270 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 37, newAt (1664+i.val)<9270 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1701) : newAt i<9270 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
