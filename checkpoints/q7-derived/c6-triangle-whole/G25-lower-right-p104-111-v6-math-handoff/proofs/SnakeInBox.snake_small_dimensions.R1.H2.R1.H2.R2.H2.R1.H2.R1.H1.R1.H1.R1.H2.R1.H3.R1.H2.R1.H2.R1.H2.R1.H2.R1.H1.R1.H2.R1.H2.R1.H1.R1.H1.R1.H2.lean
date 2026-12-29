import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3f382bd3f242bb3f1634e8ccce96060ce8c17f097e16ccb19174c5d224d093330bc5e0177c9492bccaf224823628d3633210f634c8cc4b1b27e09f127d42ab27ca3301fc81771f9c7e41f8c1730d0444705841600a4028f10e043110c03510d1033f0cf80de09f024308bc22e054c152 else 0x8d4e338327cca04614cd2328d1e634dd46e47493293118c3d31252c43111139314514b4b68c4544f13ca31211414b0e374273cfaf2768a053f5a39d8dce3518cd87b31ed0e711f28e9d4b712c01900f7b187862c41fc62b1840f5744bc6311858f6418990633d1a39c8dc912e8e32334) else (if page < 3 then 0x8f497b02cd0b3f2ccd6722cdd7622cf8b3d5e809a526c49a4583160926b89a3582d7771978654194d60619596691964658194560158016648de042610b442b8e86369564835d563d58e587d61e8d5024f561418b56e15af56b811456441115625587560a3bc8ed23aa8e7e3908dd6368 else (if page < 4 then 0x5ed98e24fc93e64fc53f65ea1860905a40c8f2e3c18ee63af8e963958dee36d8d6233e4bb52e54bb12ef5e01849902e3ca8e92394484184e613e3d6458115f5c05703424909f59f182e424509d59e8f953e50f9d5850f99584582b3e6d6133e6a3c98e4e3798dae3568cf172a31e56ee else 0x6f7dbd76fad9ff6b91ae36f75bd96f619f86b7db7a6db9b676a71a876a69a8865f997d67c59f067b1526549d52f600152854c180154d1807627552954c580254d58086279539602589f635e41a903a3cd8f0e3bb8ec63978df634061e2419905e40d8f323c28ec23a68e5a37c8dba359))) else (if page < 7 then (if page < 6 then 0x7301cd08189ccf7ff1cba7fedcd98239cd88019cbd801605a6fc5bf06fbe06380e1b8180f5b086c1e03e80e5b0480da0356a85aa06a75fcd7f39a257f19a237f09fc172ade7c71edee67231f217269c9979d5eda6fa9b736be9ebb6bddeb67acda936a49e2e78bda10789de24788dbed else 0x8869aa96aa21d16a9e1cf873a1c98721a2c87ba1e5879159e56715a5566d5a38731f4f53ed502558d55e55b956055bd56155b618d825a0907cee0987cadf3082461477cce09583ce1487ab13af4ea13a34ffd3fc7b1940181154034ff540078652994a8129a4be92f44be5ce3730a012) else (if page < 8 then 0x89162448b8a02380ae2178086027808a02a80a62157df9f807df1f818a9a28f7d21f4a7d1e2537d25eff88e223b7c15e9d7a91e9c883dea07a8dea273d9cf08821cf373ca23573d5cf473ba2068815cf188ba2016f516c75abd6b05ad96b35ac571d5c71b8887621d66e1a1d36c2e21b else (if page < 9 then 0x1ca0666119c3630b2825706361b686de1ba86e21bb86f61b986f22bd86fe2c18bce2b3864a2b78ae22ff8aa22ea8a8a163859a2a48b9e2968b7e2958a662e083fa10683f61098a2e2688b6e2da8bb60a789720ae829a0af897e0ab896e0ad8ba6074890a07381f624681e22c981ca07c else 0x13a84e8139c4e6138c4e112ac4aa12a44a512904a2128449f127849d15b054e151853e13f44ac1249513871557a64298fc63d58e363818c563018a561ed86c61858546129836602d7cc5edd7985dad73959f5616523d4424cfd22f486517e4288fde3e78ea5395cd6a31f0b4126d4796)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2ff0bf92f70b9a2de8b542b54ad12b346b32abca992a24a70295090724108ff23dc8e323688d223088a2220482915b856b15a8558155c556153054b152053d14f053814b452c14ac52e149c526149051514285091420504140c50013fc4fc13ec4f913dc4f613d44f313c84f013b04eb else 0x2a48a882a1ca862a28a852a0ca822a00a752970a5a2960a4c2920a4328f0a3828d4a2f28a48f023508c3223889021c58d062b871d5fc17ec5f9d7e45f7d5eb53506ff532470252d94994a0527c49d526a497d2574939243446910143c90e5433d05040d502d408d0003814e0237d8dda) else (if page < 13 then 0x436d0d743590d543350cc432d0c8431d0c542e904f413903e40f103b40e103240bd025408901e407501c40590154051011404100f4038fed3facfe83f94fe43cb0f1f3c78f1c3c80f103c14ef83bdcef63be8ef43bcced13b54ecc3b1ceae37ecbcb2b30acb2b38ab72ad8ab52aa4a96 else (if page < 14 then 0x53410803e00e6036c1570312450631d8d162b57ea5f997e55fa169d5a696935a496915a1968557bd5ea57895e1576d5da53494cb53294d953414c052f54b552d14b352c94b052a54a8529d4a5529149c5261497525949252451164449111446d10f445510844190ff43f90fc44090e4 else 0x3a88e523955599566182a60c182d2820a075e888025de07921e5159556500bf03010882c954312cad0874ef4b294eed32c2674f874b049983e112bf1e54e561e314401e4078f393d22b48a4e4c041ce4636fcda1364cd921e280f71e100f61e086980a4c28d0a1027b058815d0558154))) else (if page < 17 then (if page < 16 then 0x83bddf2783dfac781617b7825fa884d1fa784b60e1781dfa6837a0da7e95fa166bdf9f780199777f9dbf7561d4074fdafb6ba1ae56b6dad96b59ad168099f467c99ef67a99b1663598b662198165fd97c65e1aee68259f5665998265d583260c58bd48b58af62acfd93f7185a3a91847 else 0x81222258b8e2e17f55fd887d5fd78b59fd68b4e2d17ea61e18781faa877e2c58b522cb8b222c47b2dec87b2a2a08a7a29c8a1e1f18a122827831e0e7836275877227374d9ddb775e2a3775a28a8a15dd589ea27689c996d81aa1767bde0698511ef1819a1437a1613080660f07a32014) else (if page < 18 then 0x3009dc56f1d2935afcd4235515474e61d578601dd8773dd8b890e21476919ca5515548550cf3475f8cb771307a27601d4d7771ba5752dfb18811df33451d130bd8e6a33a8d104c6d458344945e46d14cc4691e154f6550c86a95ff89ee2cc8bf22f68bd62f4811a04a889e049889a2e5 else (if page < 19 then 0x17445dd56cd2b7c90e609d8265e7566111a4697616403157e18cf63598a662a1512866d4ab5b1a1414eda0ed4ad98fa63ca44f913a44d912e44a9126448911e4469116444910e44200d944f794d5f77d856ca04005f07a24c8b6f199e4732a18b0fca10f8581d1574d49d37101cb4 else 0x4b303006d19ed57fae1ab664cc1233cccdd7f8e2f841e1089863918200f9fc55a0516b469d4194b618185bf067358f942041a1b40759184c426a45154056fd61f07a37e3115a01f20c4680601166b99634cd4ccd7b59f156b322808ad068a004476c1d907614ac511d4170f36543d3b3))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x3899f944bfd4f341e5ddf45a850e4229d3774d0c9785a545183894054c843ed7451af96439cbe27560ba54d8d5052e44026ca104459dc5e489ba2702745482914d21a56a0c272441a8d790e00a7ee19946f35bc5648015900c8b2c863c19e5db22476bc62f92c0db3b3344c1179c9df7 else 0x6435a5d7e0dfe77095c218145b4d6d25b487e3d922647d921815e0508609d71811dc596d322a563e610b66fcceb01bc65f4b518ec2bb5d746f55dde637c301125c4b0916978a4bac4c83cd49b34b9dcb687015582430576604dd6b2b70c1047ac16a62658d470fdd6725809b27575c10) else (if page < 23 then 0x697da696999fbc7e6db586b3a031706db576d55b5b84b2121861616e863217385c1e4e792e1f969241ff5e15ed07b45a316f0dbc47ece0c88305f167c69f177c6032e7d99a77692da5468eda306c59a2f68d5f647da20c283160c3848990c6939c12704e186861e1896ed5bae6ebdbbc else (if page < 24 then 0xc781f907d83244c613200cdc3380669459516c3b50ed03d10fe91ba46d91b70ecc3f810301b3065e0bd0b501cb1cc01c80bc074b0681b9e6f39cc881a21628595a5b8571a508579bb277e9dea6cb99cb7c35f0b7c41e1f7daa2607051c246cb219f820a2ba85bdf0e78fd9c97071c1f else 0x7fe1ffd86bdd4e7c29eeb7111c50694d9d783ae0ea677d9e06b119e1659a0e96b0213e8a6a13c7ac613b658a2715c8419d3278cdc2ca13c018d05d41cb5a174c7940e2001cdb059c1701d59a786e6c2fb541dbb085ac1c9085d0eb4c71462509141b1000d135c88d1a34441f73840e28))) else (if page < 27 then (if page < 26 then 0x88c18974a39d5653f4085670999b55c217e5c54e1f5050aee075493e07593ef1d242f245fc1fc4fc00f324613100b482713ed8e3a38d8e3e27b07d01dd07d11f5c74e4f6201b81d81637525a217ef61a182c154979d1aec63b5b226d39cd36995a686869bca68f0cde3e441d45415c4a else 0xcc5789840c3e18515f651e9d63c7d9c2b268c9c6f485d8395a2d74989bd05d3cdd11e54413b457e56ce59896634178f385b3d75c5e795114ed52b3447d5fa5d14ebf5e6563958e934d6444c2c858574050761671e610f475c133044f98f727717fb2ef1ac5087174a2fb4bde4c30187) else (if page < 28 then 0x7199b200804e9e15e1e66741a00b5ff45af18dd6e67e34ea960885ce087909b7a01ddd57495d330956fb048d83d3f8863a51264587fb42d566ad14601d42f5698d815817008c201d9a25c01ed95cedd0b65c1deb6d75bb6382ce6b1caa45b328929e162180d4884c7f60397415d356e0 else (if page < 29 then 0x1d483b906c53de53d41fa7d700f10a78e2e421899b2c113ae17c45202b6c0a5465db395fe410d163092f4cbdc921cd1a3a41e92a255c45f806b9f2864d5cf7252d16f4b5589b4789f1c7b5d816812c2219150e0c1cada1e74f8d21505464a5078d207e283b2347c5282b95d10741ca8b else 0x14bc4c7125484a212c8f12b4ca2220c1ff7784d11c528d0e75cf5f5171fdd4a767dfae6260add82d4e0e01707973985cf932d4c93307c7c8460c0330c1806b0fb897042843d30b30cdb0838f6c7af45814fe8c8e5131de138801b42c9029f19345802c583d81d4c1220e48cf91610c18)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x2c312c57e1030e07319e87cb87b833f9c8b48545d5184d422798493f38643144f5d1b51f2d3b8455d2bd4ba41b24c389261cdd3e468812e341f03ca2bac660667dc3868714d32345b016bf4abb3fb90ce6d416e531b5cae548cfa33d2a06524949bb7845a6073252de639989015904af else 0x6efd46d0c4df917e1494366d14577d396fa5a321ff7426000552981b0e08f9f26551a20e785f3308432f0b601e2384578432d130007981ac07e0fa02c7c62a41f4ce207b83166e8096a4e1c5c816f41b826f89c00ef8e120c747366cf91437a445cc2ac860b08b107417a86181740393) else (if page < 33 then 0x7339d322c9d83805ca2c088f894606e9aae7935d4c764dc5d6ae1f5075e11613f7dd687399ca375f20f245b8cb610893ba0fed99165dd87f6bf9ead046982489f4c5f4889b45165611753a15803308c7a55f84b131acc917fb95665b2521b747ccc646601f4801d0655540f785200fb0 else (if page < 34 then 0x15cd2094718e73615981c70f5ab47e09b9a76151f56eb11fe47a51df69b11fb54fd1e84a25d967e5d43647d91ea33400b104d53934e5d288514864e76651c875480517171c4575e806e0b9c07970f9dbd19e8c6f60955044a352914a5007e5b603117598c5c7025d7d4a41cde5db43d7 else 0x15416be312d0b701c041301c5ba875512c25dbd2d61ee41b57621da27701298715929212603c253990a076ed8375b7539d45f22d05a5547c4a3c1ad4e689322cb8241046539b77099c48b3d3a589f8cfb01b19c351d940d33e13d13394cd94c651fa634df9580320b847f0c0d7e2d1fd))) else (if page < 38 then (if page < 36 then 0x108db5c51401b70ec12040e6038b0e10ce3260da3345106147949b99481875082d86791821316549065c24e8939264227f66b0c9d5b652c67d6980a87dcd474e5807316d084d47ccb8d555133150e0aa45461f904f396ac12cdd7f4e64e7271793cb761db2330c954064095510b6494d else (if page < 37 then 0x52b4efb2444891440103f73e89095fccc142b88a8c2ee193c8b65d0419bd96b6474c0980419cf82aa0a969e5938673992e654d93d6459ffe74ae07189659d064e8d903644b458b0e25a828d93e64e5b9082c591564422c28568e6f61cdf984fe1f526991ed8189462e6225df662d8321 else 0x54f4d4c4c258855db82f94604cd5456c0aa7bd06630a192bc19a11213439f3d47517468668cad87e196a5085ab3653cc95423ccae03c85ec067195a4e2dd2f4629660748997467344b265296a964cd93264c195651cd47252055a1568207a6565bcc738057920a0a1d211cc075268beb)) else (if page < 39 then 0x2f6d67e4ae151b54555d45a088c4258820a20a95197d58bbd14c04ca2ee56bd260139254716c325d9c614e545975a344cd85a9d5b46556c247bd1d747591d855553d6166d6ab826838e4a722ce16641de73f9df96211d007edc25c65c9cfb0ea037d1915fef7499ae7350c21068219fc else (if page < 40 then 0x103c996399e25747b91f776e92391810971751538e5429a6d8a05dd1723d01776e14cd472dd6d3140d174861a6f76bc43b18f9b2b691db4b5a516bb17e96902b196c117b933946a14837138d56713cca95b004fa14445234f30b362c2ca8f4e803db54696bc48055522f255d562cdc42 else 0x9180ae82478aea31989ca77100ad2ba5d8302b139e770d79114c5557751cd5935293024c89d9b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3add2620d40131675cd7818a11a2771da68198d5781a1c5587d0dedb2db488e155c6691848d9b36fdcea370878c524c08902d116b17ed98d10103390cbdcd92d005c02d20b3155780a82b3c0486fbd43332a89677fa9d0c6a7446e5ccc9730eec17606f065d0a7cb3510005e02550958 else 0x79801c40ce01d9954a5521815cb575d803e574468632499b64112552674d4e851519d2342077431b54f174018e532943e30c80e2b2d5984b35d011d3f184ef04c8809437173253102249549db153b1370893c98b4fee55217c65522abc67b00045355689f7e7ae132c2ccd19935a8640) else (if page < 3 then 0x76c1355561a55216b93ff0cd5fef5de032e66881ea160d9959549a2d27799f25a397ba195c6589548d1c8ed433f29465526c5564d9548ce36d362a84d29211557413753c82903ed9d0914dd99817a13304945cae1148ca750362362888e6b348dee4078d95e01565526c525525df5341 else (if page < 4 then 0x75e5016796d9e56f9a5524ce5bb48962552954971b1712552954a5527188b3f6ef655267da552954a5526691390338006d0d00e6a149834e70e537d95481775f99dfa19154c2759cc5b664db627b0a5526982552070cfa81a69f4077796933fce55278495574cf10d79549414501a552 else 0x669e0ce954a5522e065524bb60e483565529549eb08445ba795487ea95499ca954a5529548684954868a95485d9954a55267bdc7a954a55217525526736552954a552954a55295499ab1312552954a55252ea0f7954a55269165521dc08b5819a5529548b3c95494253a05acf843477e))) else (if page < 7 then (if page < 6 then 0x8095d2d188e55241e535e438cc725795db3501d42c954998e9548a66954a5522954e8f186198c6909af05e598b7355d0fd954a55295494f080ba0479549dda0d49dc65725f6e85043b064022a07545dfd77f0d0742fdb4c141e5529549f3872e25527b7dc5c7e0d2ec76ddf987c86552 else 0x954a5526c1a0eb95492168609cbb6bfa552954a552954a55277b202c8a5e5526fea55281f017e770a5526bcddbf3c0e3b23f39886058a257821482f9548ab081d140b33e61738728175954a55257995d0954a5527700798494e552954a55295491f09549cc3954a37689241a395493fd) else (if page < 8 then 0x8cb6552954a552954a5529549343954a55234ae552954a552954a552954a55295486b4954974f674655233fccfe954a552954a5528352552954a55247aa1a74d025528258da076622539549df16e32552954a55295480b59549914733e55283ba5529548f5b08280747765ddb174a552 else (if page < 9 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552743a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552) else (if page < 13 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 14 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552))) else (if page < 17 then (if page < 16 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552) else (if page < 18 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 19 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552) else (if page < 23 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 24 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552))) else (if page < 27 then (if page < 26 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552) else (if page < 28 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 29 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552) else (if page < 33 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 34 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552))) else (if page < 38 then (if page < 36 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 37 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552)) else (if page < 39 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else (if page < 40 then 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552 else 0x954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552954a552))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908cca42239c06e02f013ee02f013801f701780a404f84082021008e1020808403384042019008e1020808403b8404201d008c101080740238404201d00cc101080740338408202100fe1010807c0230404201f008c1010807c0338404201f00ec1010807c03b0807c03a0198f84763e1198f8447e01b00b803e3a1198e84470817404201dfc07601f00dc201f00e806ed80ec03a01bec03a01b005f601f00e806e32111ae03700f805eb807c02e007ae03700c805eb807c032017dc03e01900bfc032017003d1010804401b3c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0173c05e011007cf00f804401f7807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b6804401a005e804401a00b9202900c802648064022009a4032011004c900c802400f48064012007,0xaa80a7a0a4d0a1f09f209c509af0999096b093e091108e308b508870859082b07fd07cf07a107730745071706e906bb068d0660064a0634061e05f205dc05c60598056b053e051004e304b604a004720444041603e803bb038f03610333030502d802aa027d024f022101f401c60198016a013d011000e400b60088005b002d0000) else (0x50423341088d0010004101f00f007003001050018004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f0070030010608204082031c102080c40438208102080ff0408203f018e0810407e039fe03f01b807ff01b80bc03ffc07e03b00fff01f80ec06ff80ec06e01ffc076037017ff02080fc03ffc08203f017ff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3b08fce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d5d81ec07601bbb03d80ec05737096cdc23f3708ccdc2233603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e07701b809edc0ee03f01bdb81dc072037e2041018804788104062029820310148047880c405a011e204101880b6080c405a011c405a029008c101880b4053c4082031017c101880bc023880bc0520118203101780a7101780b40230406202f016e202f01680a65e12d97847e080fc06202f9684a65a111,0xd030ced0cd70c730c0f0bab0b470ae30ab40a850a560a2709f809ca099d096f0941091408e708b9088b085d082f080107d307a507770749073306cf066b060705d805a90593057d0567055104ed0489042503c1039203630334030602d802aa027c024e022001f301c501970169013c010e00e100b300860070005a002c00160000)) else (if page < 3 then (0xae8516040fa06102efd02e813403bf40c205d00ee102e813403bf40c205d026e102e815403bf40c205d02afd02e816c03b840ba05b00efd03081740b7e40b204900cf90308164033840b204900cf90308164093e40b2055024f902c815c033640ae04900cf902c815c093e40c205902bf10308144023c40a2049008e10288124023c40c2051024e10288134023c40c2051026f1028813c023840a204f008d10278124023c40a204f024e1028813c093840a204f026d3c23f4e03701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d4d096d3423bb40ba04d022d1026811401bb40a204d022dd028813408bac09e04d025db02781340974908cd10248114013a40a2049022d7027811c00f9c0ae04f023e7027812408f5c09e049023e2813408a005c502a813408b8a0490228017140ca049022e28154092045ca04d02481168213ba084de8212fa084b682129a0847e8211d,0xb080af20ac30a950a670a390a0b09dd09af09810953092508f708c9089b086d083f081107e307b507870759072b06fd06cf06a106730645061705e905bb058d055f054904e50481041d040703f103c3039503670339030b02dd02c70299026b023d020f01e101b301840155012600f700c8009a0084006e00580042002c00160000) else (if page < 4 then (0x10207d03d8176040fe07d03dff03d81ac077f40f605b01dfd03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de42e3790b0de42837909dde426f79097de425b79094de423f7908ede423379088ff03b819c06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0affc0f2077033dc42c3710a0dc425b71094c081c40d20318103881b40d30207103781a6de145fe06f02780bf881bc09e02fe206f033813f881bc0d604fe206d02680b7e81c40da02dfa0710368137e81c40da065da06b02680b7881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f206903380a7c81a40ce049e206903380a6c2141b084a6c211fb08476c2119b084470817c0b2051fe06102f807ff81840be04f,0x95d092e08ff08d108a308750847081907eb07d507bf07a90793077d07670751073b0725070f06f906e306b506870659062b05fd05cf05b905a3058d05770548051904ea04d404a60478044a041c03ee03c0039203640336030802da02ac027e0250022201f401c60198016a013c010e00f800e200cc00b600a0008a005c002e0000) else (0x68833c12208fa104f824411f9e0af04f823ebc13e08f043e7827c11e08baf04f823c1179e0af048823f3c13e091047d7827c12208f9f048823c10f3e091047822f3415a09d046e682b412208dad04e824411bb20c904c822684132091044e482a4132089a904c8244113920990448216a4132089042e48264112087a904c822410f32091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe179bf8586fe141bf84eefe137bf84befe129bf847efe111fe07b03b81befa179be85c6fa161be8506fa13bbe84befa12dbe84a6fa11fbe8476fa119,0x9cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601d001ba01a4018e01780162014c0136012000f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 7 then (if page < 6 then (0xc105882a4123e20b10568247c41820b1056e082c415a091f105882b4153620ad0548247041620ad054f882c415e091f106082c415f820b10578247c41620af054d882bc152091c105882bc153e20b105782b7bc15e0a7047df82bc14e08fb1057829c11fe20ed05882b7b41620ad055d882b415608dbf05d82bc157d60bb055822fac15e0ab045f582ec15e0abeb05d82b4157760ad055822fac15e0ad055dd82bc15a0abe9054829c113620a90538226a414e0a5044df82dc15e0a7e705b82bc14f6e0af053821f9c16e0a9053db82a414e087e705782a414f6e0af054829f841820a1048f08304142099c10508264123c20c105082770414209d048f0830414209fe1050827c123820a104f82470414209f04ce0828413e09ddf050827c11f4209d04a82376c17609b045ed82ec13e09bdb04f826c117b60bb04e826eec13e09d04dec826412a089a104c82541137e0b704f825f5c16e09f04bdb827c12e087d705b826412fae09f04c825edc13e09904bef833c13e08f,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6d833c19a0cbe90648314113b20c90628227a41b20c9062e8832418a089e9068832418bb20d10648317a41920c7062ec832418e0c5d7067831c10fce0d7067831f9c19e0c9063eb833c1920c7e5062821408b9a0c504281175419a0c5022e4831410a045d5064831408baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b80500102020c10508107041620a1020c041820bd020e082f414204180830417e041c105f8284083820bf05e8106020ff06082fffc17e0bb057df82ec16e0afff06082fc13ffe0c105f82bf0417e0af04fe082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffe0fb05f82efe817c0bc05d82c815409afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec17609b01ddd82ac13603bfb05f82ec1377e0bb05580efec17e0bb055fd82f417603bbd05d826c0777a0bb05580efd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbdc16e0a701bdb829c12e037bf05b829c06fe20c10588247c41620a9048f883041620a9,0xd730d440d150ce60cb70c880c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f6099f094908f208c2089308630834080407d507a607760747071806e906ba068b065c062d05fe05cf05a00571054204ec0496044003ea03bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 8 then (0x1fa0ed0758337c41da0eb066fe83c41da0ebf10748324153f20f107482a7e41e20e9064f483941920a9f10748394153d20e706482a7e41d20e7054f883a41ce0a9f1074839c193010708364143010708374143c20dd06c8286020e106f8286020e106f8377841be0dd06cff837c19e09fff06f835c13fc20df067827ffc1c20df067f0837c1ae09ffd06e833413bfa0dd06a8337f41c20dd066fe83741b609df906c8324133f20e106c8267841b20c904cfc83841b20c9e106c8354133f20d906b8267841b20d704cf883841a2091f10688324123e20e10688327c41a20cd048f0834419a091f1070834419be20d10678247841a20cf048e8833c192091f1068833c193c20d106783274419e0cd048f0834419e0cdd10678334193dc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02777833c19604fdf067832c09fba0cd0628237b41ba0cd062f6834419a0c5cd065831411bba0cd06583173c19a0cb045f5833c19a0cb,0xcd50ca60c770c480c190bea0bbb0b8c0b5d0b2e0aff0ad00aa10a710a410a1209e209b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103ab035502ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x49804e440231e00f8d006c5802e240130e0078083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1e20e18083fc1fa0c18083fc1fa0e18083fc1fa0f1ff07b83bc1bffe0fb06f82fffc1f60f706fc041fe0f706fc041fe0fb07bfe83d41da0ddfd07d83d41dbfe0fb075836ff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83ae020f90748366020f907a83a7e41ee0e906cc041f20f706cc041f20f7074ff83dc1ae0b7ff07b839c16ff20f706b82dffc1f20f705bff83e41ee0d7f107683a41a30107883b41d3e20ef07683a6020ff07883bffc1de0cf057ff83bc1ce0cfff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833fc41de0eb057c041fa0f1076fe83b419a0adfd076839419be20ed06682b7f41e20ed056fe83c41da0cdf1076839415bfa0f10768397b41d60cd056fe83b41d60ad,0xb1f0b0a0af50ae00acb0ab60aa10a8c0a5c0a2c09fc09cc099c096c093c090c08dc08ac087c084c081d07ee07bf078f075f0730070106d206a306740645061605e605b605870557052704f804c9049a046b043c040d03dd03ae037e034f032002f102c2029302640235020601d701a701780149011a00eb00bc008d005e002f0000) else (0xf805402400f00280087802a012007001400438015009003000a00219c0a80480138050010c005402400800280085702a012002e0140043f813809003f0070021f809c04801f0038010f804e02400f001c00870027012006000e00433813809002700700219009c0480120038010c004e024008001c00857027012002e00e0042b013809001600700215009c04800a0038010f804982400f0010ce049824009c010cc0498240098010c80498240090010ac04982400580109c0498240038010980498240030010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb2059d502ae881473409b92049bf01fde80f6e407366033b1018d780beb405b5602ba9014d3809e9404b420219f00fce8076640332a015,0x9c8097f093608ed08a4085b081207c90780073706ee06a5065c061305ca0581053804fc04c004840448040c03d00394034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7c027812607800f4f024c0e601ece04f024c09c01eb604f024c06c01eac04f024c05801e9e049808c03dfc09c04981f8039f809c04981f0039f009c04981e0039f009c03c00700279c09c04981380399009c04981200398009c04981000396c09c04980d80395809c04980b0039fc09804981f8031f809804981f0031f009804981e0031e009804981c00319c09804981380319809804981300319009804981200318009804981000316c09804980d80315809804980b0031380980498070031fc0fc04801f80f8010fe07c02400fc0780087e03e012007c03c0043f81c009003f0180021f80e004801f00c0010f807002400f00600087e033812007c0270043e019c09003c0138021c00ce048018009c010fe06402400fc0480087e032012007c0240043801900900300120021fc0c004801f8080010fc06002400f80400087c03001200780200043cc18009002000438018009003001000219c0c00480138080010c806002400900400086602e812004c01d0043f815c09003f00b8021f80ae04801f005c010f805702400f002e0087002b812006001700433815c09002700b8021800ae048010005c010ba057024007402e0087f02b012007e0160043f015809003e00b0021f00ac04801e0058010f005602400e002c0087002b012006001600433815809002700b0021900ac0480120058010c0056024008002c0085702b012002e0160043f815009003f00a0021f80a804801f0050010,0x10c7108b105c10200fe40fa80f790f3d0f010ec50e890e4d0e110dd50d990d5d0d210ce50ca90c6d0c310bf50bb90b7d0b410b050ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x33819009c0270120039fc0c004e01f808001cfc06002700f804000e7c03001380780200073cc18009c02000730013807302000738018009c03001000399c0c004e013808001cc8060027009004000e6402e813804801d00738015c09c03000b8039980ae04e013005c01cc0057027008002e00e7002b013806001600730015809c02000b0039e60a804e00a0039c00a804e018005001cc0054027008002800e5702a013802e0140073e01380780118073001380400118073cc1c00980300063801980980300130031e60c004c0100031fc0ae04c01f805c018f3057026005c018f30540260050018fe07c024c0fc078f804981e00e7f00f003c01c0027fc0e004981f80c1f80e004981f00c1f00e004981e00c1c00930398183c01c00930380183c01900930380123f018009303e0103e0180078020004f00126073020798300080013e0060024c0c0040c8060024c090040fe05b024c0fc036f805b024c0f0036f005b024c0e0036e005b024c0c0036ce05b024c09c036cc05b024c098036c805b024c090036c005b024c080036fe057024c0fc02ee0057024c0c002ece057024c09c02ecc057024c09802ec0057024c08002ef8056024c0f002cce056024c09c02ccc056024c09802cc8056024c09002cb6056024c06c02cfc04981f0047f009303c008f80126060011e0024c080023,0xf820f390ef00ea70e5e0e220de60d9d0d540d0b0cc20c790c300be70b9e0b550b190ad00a870a3e0a0209c6098a0941090508bc08800844080807d9079d0761072506e906ba067e0642060605ca059b056c053004f404b8047c0440040403c8038c0350031402d8029c0260022401e801ac0170013400f800bc008d005e002f0000)) else (if page < 13 then (0x7e032015c07c02400bb801900ae030012005d9c0c8057013809002ecc06402b80980480177f030015c07e02000bbf01800ae03e010005df00c005701e008002ee006002b80c004001767030015c04e02000bb201800ae024010005d980ba057013007402efe07c02b00fc0780167e03e015807c03c00b3f81c00ac03f0180059f80e005601f00c002cf807002b00f006001678038015807003000b3e019c0ac03c0138059c00ce056018009c02ce006602b00c004c0167f032015807e02400b3c01900ac0380120059c00c8056018009002cce06402b009c0480167f030015807e02000b3f01800ac03e0100059f00c005601e008002ce006002b00c004001667030015804e02000b3301800ac0260100059900c0056012008002cfe05702b00fc02e0167c02b815807801700b38015c0ac03000b8059900ae056012005c02cc005702b008002e0167e03e015007c03c00a3f81c00a803f0180051f80e005401f00c0028f807002a00f006001479838015006001470033815006002700a3f01900a803e0120051fc0c005401f8080028fc06002a00f80400147c030015007802000a3cc1800a802000a3c01800a80380100051c00c00540180080028fe05702a00fc02e0147982b815002e0147802b815007001700a30015c0a802000b8051800ac0540100058028f807801e00e0023e006602780c004c00f7f03e013807e03c0073f01f009c03e01e0039f00f304e01e0039fc0e004e01f80c001cfc07002700f806000e7c038013807803000738019c09c0300138039f00c804e01e009001c,0x11ff11b6116d112410db1092104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d080407bb0772072906e00697065b061205c90580053704ee04b20469042003d7039b0352030902c00284023b01f201a9016d012400db009200490000) else (if page < 14 then (0x1e009003c501280162805400b1401a0058a009002d801f8017611abff81f80f803f01f00f1fc0f807981f80f1fc0f803f01e00e7fc0fc07001f80f8060fe07c03800fc0780307e03e01c007c03c0183e01e60e003c0183f81f80ce03f01f009df80f806701f00f004efe07803380fc0700277e03c019c07c038013be01e00ce03c01c009df80e006701f00c004ef807003380f00600277e03e019007c03c0123f81e00c803f01c0091f80e006401f00c0048f807003200f00600247f033819007e0270123f019c0c803e0138091fc0fc06001f80f8040fe07c03000fc0780207e03e018007c03c0103f81e60c003f0103e01e60c003c0103f81e00c003f01c0081f00f006001e00e0040fe07003000fc0600207e038018007c0300103e01c00c003c0180081c00c00398180081e00e006001c00c0040fe06703000fc04e0207e033818007c0270103e019c0c003c0138081e00ce06001c009c040e006703000c004e0207003301800600260103f81900c003f0120081f80c806001f0090040f806403000f00480207003201800600240103381900c00270120081fc0fc05701f80f802efe07c02b80fc0780177e03e015c07c03c00bbf81e60ae03f00bbf815c07e03980bbe01e60ae03c00bbf81e00ae03f01c005df00f005701e00e002efe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005de60e0057018005dfc0cc05701f809802e,0x1051103310120ff10fd00faf0f9e0f8e0f760f2d0ef10eb50e6c0e230dda0d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08d20896084d080407bb0772072906ed06a4065b061205c90580053704ee04a5045c041303ca0381033802ef02a6026a022e01f201a90160011700ce008500490000) else (0x69033809f2811404bb40ca025da065022e90328117681a40cbcc0cbac0cb7c0b601bba05b00dfb02e816ec815c02fdc0b2057aa04500add02a8056e815408b640aa045a201900a804c02401140094406201500980480228013e80f405be80b403bf408203d8203d00ec101e80b7e80f4077e80ec03b0407a03bf204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015ea03de402b980573012fa033ec06e033ca02d012da025002da029012e6023ac0473808e5011d500e8057a015002d500c80572015002f4032015a804e5803c017b007802eb006802fc01a00b9c01e007b803c00f1c0120079c012007,0x7c707a60785076407430722070106ed06d906b80697067606550634061305f205d105b00559050204e104c104a0047f045e043d041d03fc03db03ba03990378035803380317030302ef02dc02c802b502a2028f027c025c023b021b01fb01e801d501c201af018e016f014e012f011000fe00dd00be009e00800060004100200000)))) else (if page < 17 then (if page < 16 then (0x3041720b7f405e02e01640a404a7a8257d414b4a095f505ede8256f414bea0b9b9052de82e7d416766095b3052de82ceec16e0b3e50568297941520a5a90528216b41520a5d504c82566412a0859d04c8256cc1273609397049ca824f2c13608bcb047822eac11e08bcb046822eac11a08b9b046822e3c11a08ba7047821f1c112087a7044821e5c1120878f044821f1414a085c504682169411a08595046821714112085a50448216541120858d04482164c117260878b043c982162c10b0e085fa075032f903a8197e81e40ebcc067ec0e7dc0e7ac09602bf606b015ef03681afb819c04fdc0de067,0x74a072806df06ca06b506a0068b06760661064c06370622060d05f805e305ce05ac058a056805460524050204e004be04a90494047f046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201ad01980183016e015901440123010200e100cd00b900a500840063004200210000) else (0x7683ac157da0eb065fd83b41d7de0ed075f3831c14fee0e7053fb839c18fde0e7053fb83bc1cfd20e7053fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5052f4839418bda0e9072f5839fcc1cbd60e5e7072fd836c137b60cb04def836c137f60df06dfd83741b7be0dd06dfb837c1afbe0d7063fb83641afbe0d906bea831412bba0d504aec835412bea0d906aec835418bba0d906af903681ac0d404979824f6c127e60dbd7049f9835f6c1afaa093f306aed83575c1abc80d4066032018a084fd05e82b7f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbb90548267e41820b9c105c82a7e41720b7b905b8266e416e0a9,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a70592057d056805530531050f04ed04cb04a9048704650443042103ff03dd03bb039903770355033302f702e202cd02b802a3028e02790264024f023a022501dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 18 then (0xfc06782f814009303e007b9418a0bc05c024fb817c0b0057829811dce0be05c02dc126036fe07703801a00cf065031812604ece04f027012604e0208086781380980498104043fc0f8078024c102041fe07e02f81780bb04980ebe41c20c104c824e000ff07b039c1c20cf05f7f83c41de0e4049c001f00e106f03701a00c8049f202b01500a5049f141ca0cde28394193d40ae05602ac1279c09e048023c114086fe07e0380126081020ff03f01f00930408107f01f00e00498204083500930147f833c15e09f049d0018008002080f8060020dc05e02741260918f013c07c02000f806802dfe0e1060827c127b00c105002641275501277c0a004f824c11db00b80500264127ea0e805802a414dc50668327d01820bb05b82901296004001840bc05c0280083c81be0d4067827c1250006102e01600a003c010007402800c9701b807c03001780a804d0007f03d01d80c205e02c014007c020b001840bc05c02c01400417803c81d80e807102c00e2fc07f03d01d80dc05e01f5800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061f00c004502181080780205c010007103701b009e04d0186f02f814009f04d025b0417604101df0830417c0bc05c02c0081c20de06e03601a00c1e28134093f20f506afc83d41cbfa0f907afd83cfdc1e7ea0f3eb06582afec1d60abfb075832fbc1d60abef075832fec1de0eb,0x104c0ff60fba0f710f280eb80e620e190dd00d7a0d3e0ce70cab0c470c0b0be80bc50b890b400af70aae0a650a430a0709b00974091d08e108a5088d0851081507d907b6076d071606cd065005f9057c052504ce0477041303bc0365030f02ab0262023301dd01940171014f012d010b00f600e100cc00aa00880066004400220000) else (if page < 19 then (0x70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb0e060e403271637683900c9c08db20da02d6b03438330099600aaa09204800480215f8aaa09200975639683a80d55f8114086042002800c004d1065d0640123b483f01f007c03c76b07c01e3b41cfc1e4072eae0f203971419c040e28338181c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff55010c0840030012fc08003f81e80ec04f01f6e030413a09a04cf983200910007f83841b80cf0668283cc1dc0de068033c1940c802747008a03c0100074034005a002000e204101f00f0070020008c001c20c105f02f0160099a001c40c204101f00f0052020ee05d82c015e0a60477303581900c704378833c17c0af0550246000ff07983b817d2e03700f805e0230074001f20f607283141710007e83e81f20dc05dff83c81be0d404f824bfc1e40df06a033c1253a03d00f807803b015006b6016e0990498247b819e0be05782a414c091,0xcff0ccd0c810c4f0c1d0beb0bb90b870b550b230af10aa50a730a4109e809b609770952092008fb08d808b50892086f08590843082d081707f207cd07b5079d0785076d0755073d0725070d06f506dd06c506ad0695065605ff05c305a1054a04e70490041f03c80364031b02df02960259020f01c5017b013200e9009200560000) else (0x1fc0fa07a03c813c09a03e01e00def00ec06e01f00e8064019780b005682a814808cfc079837419809cf807983a41900a8f907983841b00c1d006282c0140091042dd0079827803d6004001840bc05c02481140410007903b01d00c205e02e01600700208003e41e60f005c02a3811abc1e77004001c40dc04f02680c005b9c03d016f101820bfa0030010004101f00ec07003084012006e01f00b8040012004f2075039016e0a9053f003380d4066032018009dd58e06071037819005f7004001c40dc06802680c2f808003e81d00d805c01e5f810007f03d01c40ce03e01bf5638181a80cc064eac70303881bc0c804fe406002e81680ac05402600700255c03e01800ba05a02a0132f808003e81e80e206501e4b00e206501d80bc05baa0cd05e028013a08ccd05e028013a093eac70307201e40e206a034f5638183900e206d03300b7761abfc41820be05e02e0140040eac70307201fc0de064027f4108083c818207e03901c2000fe07a03b017807c02000f806802dce0c705c02c01520a4eac70307201bc0c804f017d54042013c03e00f0027c83c41dc0ec06802c2e01600a9052023c10fe20ec073834019e0b0054f982f01700a904e8217cc13809804a8213e01e609802080e6800c004001fc08203c01b8083f01c00dd06d0350139c00df06d035819c09eea06d033019608afe07c03dc1cc0d6fc07d83bc1bf4503901680ac05400942404401200500180097d03a00f007003201200525a07401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403a,0x12b9124a11f511ac1170113410f810af107d10190f9c0f520f2d0ec90ea70e840e200dbc0d730d1d0cd10c7a0c230bbf0b800b340ac50a6e0a1709cd0984094808ef0896087e082807cf077606f906b00657060b05c20579052304da049e046203fe03b5036c033002f402c5027b023101da0183012c00fa00c80096006400320000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x12c02680f006002d0150093c41d60bb05802b4149c505b80df0417c0b8058027c13a040b801c40d6068028013c06002dd805c028013209604a74037681c40de064017db024006c010eac7030b803901000710370140092041016ff83c81c20df06a024bc81c20df06a033c1254003f818408203c01c00c005e0208003f41f40f406683141790007f03d01c40dc06c03401780a003ee202cf8a0bb01dde010007d03c81d80d0038c002080f807803801800bc054026010003bc81c20df06a027c125dc0be05802bc13608bc8054026011208604277033c17c0b705782a41233a05d01e807c03b015006a000f1077039418a0b0c004982040f20419c04c024c120041010f1418009303281025c03e01b80c005e02a014803bf01980bc04e824c119c5056024c0ca02ce2819409b4003c81c408203b00f8047811abc1b40d606a6d835783581a93a05d00f8076039015006b8804101ff02358cd816c05702380f807003701971018a045b002000c2058027812404001fb4c09800c7203501980c505482441130007c03841b80d40680320140098f107682dc15e0a9ed07582f81600af0535b82bc152091042f702f81600af055023bb817c0af055029811d9809c04802341140849700f806e03001780a801c007aa800a0030012700f403bc4079833817fc402781040600200088030011a1c38a0f302aff03801be0da06b033bcc17c0bb0568268117ac41e71c030815407601f00eee02f014009d04d0232800c0038810407c03c01c0083cc19c09e00f7101e60e106e0274133e60bc05b82b4152094,0x120d11b6116d114a10f4109010470ffb0fcc0f3f0ef60ead0e3c0de50d680d520d2f0cd80c4e0c050bbc0b730b1d0ac60a7c0a4009f709ba0956090d08d008ad0856081707e5078e076b075306ef06cc0668064305ed057c054004f704bb0472042903e0037c034a032902f902950263021a01d101b9016f012600c2009300490000) else (0xc805402401120860425c02c01520a60520223a01700b00548298149f00e907303901900a8f0070034419c0cc04870034419c0cc0640243f01da0ea0720330159d80bc05802b415408cec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149980ac04e0234114084ac04e024011a08a0426602b012008d0450213f01e00ed0750390159e00ed07503901980ac8003fc1e60cf05f7e838418209d049f903bc1d20e4055f0833c13e093048f6030415a0a90464001fa0fa0760373b584001f40f607703780fd0007c83a01aa0c505c714192085e202000fe07a0370178082020aa801f008803c009e00cc06401840a2011bf02000fe07a030815c07c037e820fc04981f2000fa07a02a80ec04001f00ef1013a093ae04f024c12008fd62093e2024c0f31c01d807c03a0190065d006082841260180085d0060828412601c008740381eaf070024c0f205a02cde010007903a01c40ce037ba00c1050824c03c010e203c41c80ad04980a36d1abc12607902c8066f008003c81c40ce05801bf8833c17c0af0530247a01b00d00648318189c40498106e80260126018ba0093048004357824c0d40660326e03341760ad04e824ee8027012601cba009e049807b1a02b812609002080c63c03e01b808003e01a008801fa083c0126070e820f804981e3e41920b704c824c123f80e005e028013a093bc04601f00b704001e40b003801b8094040019e0064024c0f205900cf0037419809c049ff038019c0be057027c126090,0x114010f710ae1065101c0fd30f8a0f410ef80eaf0e660e1d0dd40d8b0d420cf90cb00c730c370bfb0bbf0b830b460aed0aa30a800a1c09dd0994093008fe089b0878083c0824080107b7076b071f070706bb0664061805ce0582052b04e2049904760444041203d3038a0358032602da02760244021201c9018000e8009f00630000)) else (if page < 23 then (0x1d00b80548298148088e805c02c01520a60447402e01600a90520223d81dc0e8073831814de80ec07403941880a4ec06e034019a0c40466502a813408e046022fe81dc0ec0758328155800b105702b0150090ec06e03341940c40466e034019a0ca0620233b01b80d006683281190007c83d81e80e805c7c83d81e80e806c02e3fc1f40f6077037817dfa0fa07a03b01b80bc8003fc1f40f607702fa000fd07d03d01d80bc8003f41f40f406e02f3e01c00d906b0350131f00d906b0350190098f807003641ac0d40645c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80dd06d035019809cd0058024411c08c0445f02c015e0aa053023bb81600af055029811ddc0be05802bc1540a68003c41dc0ec07402c3c41dc0ec0740340161fc0df06d035819c09efe070037c1b40d604f7f03801be0d6067027bf81c00df06d033813d2c03600c005a02a0064001c20dc06c0340141d00d8068032418c088d805c026412c0940446c02e014009904b0223401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460223401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3201300900448218109b00b80500264128088c0050827813809804870028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408e,0x1251120811bf1176112d10e4109b105210090fc00f770f2e0ee50e9b0e520e090dc00d760d2c0ce20c990c500c070bbe0b740b2a0ae10a980a4f0a0609bd0974092a08e10898084f080607bd0773072906e00697064e060505bc0573052a04e10498044e040403ba0370032602dd0294024b020201b8016e012400db009200490000) else (if page < 24 then (0x12c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5300d805c028013408800ca601b00b805002681280191002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e01a0074b80dc03e01780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e00444006002000880380180088003f41e20ee06783341611002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4400a00300100044018008ed06683141600a0048823bb81820bb05782b411de20cd06082b41540918003f41e80eb05d82b6000fd07a03c41d60bb8003f41f40f407602ef601820b704f82641110007e83d01d80dc05ddb828013a09904b0222000fd07d03d01b80bbe105f027c1340960477a03701b00d50620253701780a004e8268129b80bc04e826812808cce057024011e08a0437f030017e0b6057027b0017e0ba05b02b813dfc0c005f82e816c09ef606f03601ae0c604b4001c20de06e03401410007083781b80d806870030014209c04c0243c01c00d10670320121780a004e826812808c8083f81f80f80700303f81de0ea073033815d0107f03f01f00f00704001fa0f40760370179fc0c005f82e815c09ee0060028413c09c04c57027812008f045021bc01620ae05602a0121e00c005882b8150090,0x140913b2135b130412ad125611ff11a8115110fa10a3104c0ff50f9e0f470ef00e990e420deb0d940d3d0ce60c8f0c380be10b8a0b330adc0a850a2e09d70980092a08e10898084e080407ba0771072706de0694064b060205b90570052704de0495044c040303b9036f032602dd0294024a020101b7016d012400db009200490000) else (0xec05d82bc15a0a9f107382dc15a0a9fd07c83a01b00c1f90708280132093e203cc19c0ad04f78833415a0a904efc8384132093048f0833413a093048e082741320960445b02781300970437f03e01ee0d605b7f03dc1cc0d605b7302b81500a70437302d81500a70437502b81580ab0457302d815c0a70437202b01500a50427c03dc1cc0d605b6d02e813809b0457f03f01f60da05d7f03f01f60ea06d7f03ec1d40da05d6d02e813c09c04dfe03ec1d40da05d6a02701300950427e03e01ea0e406a71019e04fc0028010407c03c01c00c00400110060022000fe07a037017808203e01e00e00600208003c81d80e806102f01600a00380104e817407f02d80f807603200edf80fe076037016c09e03e01dd000fe06102080f006e030008cb008202d015009003a0118c012407002000c8058029e60be05b828013a099043de010007903b01c40ca038be02000fa07a02a81140797804001e40e805701c005ffc1c20c105e02e015e0918c00dc04001900a004400f2e02080dc05e02a008801e3807b02d80f004001d00a7c839c1b00d00678324111a00c906082a41400910474700fa061010007402800ce106082f81700af0568103fc19e0be04f826812c08e8003f41e80f106e03341791802c00e003201600a00229006802c01400920440045b80fc06f035019809c02ebc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e5f010007d03d01d00b803c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b4054024,0x137c1340130412c8128c124f121311d7119b115f112310e710ab106f10330ff70fbb0f7f0f430f070ecb0e8f0e530e170ddb0d9f0d630d400cb60c2c0baf0b4b0ae70a830a2c09d5097f092808d1087a082407cd0776071f06c90673061c05c60570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 27 then (if page < 26 then (0x4001fa0e106f036019e0cdb4e0f004981c2f816e0af054824c06dc20d806082641270006082f81600a002055408f00f806e01f00d0064022004e2833410b8a0b8050026412c085e20304083fe0fa07b03b81c20c105f4001c20dc06c033c14004f9401c40ce03701800a40497c04001f40d806102a80f23807d02a80ec04001f00ec600f20610208074032008fa079030812408a01d00cc600b0037010007c032008be02000fa07903601ac0771c02680f004001d00d00523805c01e007c03a01400650018008002080ec06e0309400dc06002d01480980117c04001f40e807103580ee5803c01800b4054011002c7809e04101b807c034019bc02000f207603a01240711002480c004001100700325a04a015006801c00c005cb40f406e03601ac09402aa481d00d806803281100492d03a01b00d00650220092fa07403601a00ca0440125f40f405e02e016c09401a8c81d80bc05802b811802d1903a01700b005502200523e07602f01600ae04600b5040ec05e02c015c08c0168e017007602000f80740297e03f81f40ec05e02080efe41e20ee07603041530007883b81d00d0056ca00d0030014803c00ff00e00548280132093e805c02c01520a4043fb03c41ce0cf064829bf41f20e80708324183c407e83c41820b80587f03f01f00e004081076017a0b7050027c133760b0056829012208bed60f306682b413a07cec05e02b41520910467283341780ad0550232000f1077033415a091e705c02c01520a404473832416e0a90520222dc1600a9052026410fdc0be05782a815208ef106682b412208e04450017608002080ec0417803e81e40c2049014c600b004100e8064011c20c105d82bc152040c10568274126091,0x13a71350131e12d51299124f11dc11b91170114d10f710a010490ff20f9b0f440eef0e980e410dea0d930d3c0ce50c8e0c370be00b890b320adb0a840a2d09d6097f092808d1087a082307cc0775071e06d5068b064105f805af0566051d04d3048a044103f803ac0363031a02d00287023e01f501ac0163011900cf0085003c0000) else (0x5fa2e884b01580a803e813407803000670235781e40c205a02cff83f41f20d805bc780c205b01f00ec04001f0077f83f41f20f606f02f8177fe0e106e03601a00a08f017807c03b010007c03a016d5c0e10688138099fa0e106f03601a00a0ac037013c07c03c01d80c005e02d0100074017c20b00488238118088e106782f813e096048f101820b804080c75707140cb9c09303501980c804ed620d702d01537603681ac0d4ba60ac0165d305400a2fd82b805d8dc180040c6e0ba01d65f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ed840d402a6db06d016b2e030008197017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c0146d907003680c005ad0e0ce0660138099ac019c0cc02701331a830017404001d5540450218109c40bf047810007f02b808003ffe0fd07c8370177c08d5e05a02b0152f808003e81e80f205c01e7f03f41f40f807a03801b80c005e4600b00370100074032016d600ce057013805dc20cd06082741276c09804981040737e04001fc0ec05e02780dc05fd041fc09303f71427407a01f00f007603700d6af070024c0c1fc09e049810403dda0ae05602ac1155f81260450078028013abc12607f030817c0a9c504f024c0ca01ee2827812605500f5e010007903b015408a0389b02d80ec03e01c00dc064007,0xfbf0f3f0ef30eb70e530dfd0db40d500d110cc80c310be80b9f0b620b3d0af40ac20a900a6b0a460a2109fc09d709b2098d09680943091e08f908d408af088a08650840081b07f607d107920753071406d506960657062505c10585054604ef047f042803e903ad0371030d02db02770245020901cd0181013500f800bb00640000)) else (if page < 28 then (0xfc07003681a80bc0500274134094048de02b41540a90488232fd17442500ac05400dc0600260046362e882b8150037013d7e0480043880f30520274133c407903841bc09f04c824b8810007903c417c0af054eb1070018357155038a110028013c06002000c8046e008003881b80ce04901800475783800fe05f02a013f341780b005682a81498d019a0bb01700b0051d58e0607f03881bc0c955022004f02480c004001d008d5400c8044014009e806ed03e81b40cc02de203e41ae0be0530267811abc127ac0cba1c50260123570714098048e205f823c08003f816c07c02000ff6a35781c40de064027f400e283200e405a02b015002400a00376a35781f40e206d03365c07602a407402e0165c010007f03881ac09a030008df810007f03e81b80b604f01f73e376f602ec1600ad05502a7ab1c0c38807d028012405a0290088038019760ad050027c13a085bf02000fe07d037017807602faa804f008803c0091c030813407802000e8050019f20f105782a4148088ed46af03501980c9e20e505d82bc15b55022004f02681140600290100044009c00d805b82b80c002e00f0070031e60bc05c02b4132085e806ed03f81bc0c804fd506682ec14009f04eeaf07001800b405602a7c83c81b40d904c824b880e406a032018a084cd05d828013e09d04a7883ac1b80cf0668232f816e09f04e826813208eed46af011cb809e03e01d80c005e02d013702357804fb51c0e800c003f81040780380180083e41ce0b705902bc12c0368f017809e03e010007c02c011e060e403901a80cc0649d02e80fe05d02d80f807803b01950410006102f01540780380190090041da8d5e07203501980c9ac40b405602a6b103f81840be054e046af030817c0a804f,0x13f8137b133212bf1273124e121111ba1163113e10be105a100e0fc50f790f2d0ec70e880e3c0df20dcd0d8e0d5c0ceb0c9f0c1f0bd30b870b230abf0aa70a5e09d10988092408e50881083807f907bd073d06cd0684063805ef05a3055a051004c7047e04280403039f037a036202fe02a8024401f80187010900bd008b004c0000) else (if page < 29 then (0x4700c205b01d808003a0148f017807602000f805801d1002800b40400110070022f808003f81f40e804d01dfc83841820be05d82740812803c81240600290120022000e106f036019a0c50504a007003001480980220059600ec06002d01200440172c03881ac0760300168092f808003e81e40d603b016de010007d03c815c06e019fe07d03b018407601f00eed82f81780bb05902a80754003e81c408203e01c0080023f809c048010407a010afe09c04980735784781a809e04982400a804f01f00ec04001f00c8012e008003881b80d804902280c37018209d04c8232000f9079038419e0cd05002480c12c03601140780300168016000e206c0248114070030016808003a019008d041e008003e81c409204502080b404001d00cdf02bc13009302080e6000c105f02e016009d048cc016009e04101b808003e01a00c80538419a0b0050024411c088b802000fa071034013c06002dc680f605f02e016409601b7141f20f3020d8010006102f0160092020008ee02800f806002f013008002200e0044001c20c105e02e01600af04ff101dc0b0057824811c084e203e4123c403a01840aa03c012007c033d00dda07f037819005f7e04001fc0e206702f00f806fac41e0070bf40ac05401c4082031e203fc1fa0f9070027b880ff07e83e41c009cd6206a0330192000fe07e03c41d00d006703301600ae0565540148064014009eae6b1d62023d62013e203d817c0b8054827c10fc407f83e41e40f10497101fc0f907901f40417c04001f40f406102a80f3f81e00ae05601f8062011be01f40f40740360184079c407c83c81c207d0107c839c16e0b00548293e01800bc054026010007c0340160077100fe07d0107983800c00400087100fa05501c009004001f00ef903841ba0d604e824a000f907903841a00cd05c0280132092cbc1c4060027008001c,0x154314ec1495143e13e71391133a12e3128c123511de1187113010db108510210fd80fa60ef20e8e0e520de10d8a0cf30c5b0c120bbb0b3e0ae80a840a2b09fb0997091b08b70860083d07d9078d0729070406b8066e062405f205670528051004f804e00489043f03f5039e034802f102a7025e01e301b30177011300ca004c0000) else (0xcbc0c0048010002174813c09000f0042e9026012001800855504f026003c018ba409e04c00780315541c00980300062bf83f013807c00e5d204f027003c01cba409c04c00700319a0bb05782b4153f20d5050026412d5541fc0ae03f00baaa833018004c02055506602b809802ed5e09302d01580a9c406082e01600a0e20304160099048e482e0140099049fc83941780a9049f4030415a0a90536af078024c0e1c4060024c039c40708304161c0c0472e05701c80dc06401f00dc06002f016804801c0049d834016009c0488238078038010007403401900b6002a010007903b01a008203e01e00c0052026f207203581a80c806282f014009f04e8250125fc0f006001fc0e206b02f014008203e01800835883801a807d03c81840a804f02680f005a020bf04781760b704001fc0e204f01d80dc04001fb604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f00700308c0420070028010007403201600800180097403e01d80c005a02a012008003a01a00655409701b80ce03e01d80c005e00e0026002000dc04101f00c005e026010003bf81f40f407903081780b803c0100067ab1cb42f80ff07d82ec10007d03a00b7d00f807803b01800bc05402600d003a800f006002000e80680280110070032000f207403401840bc05802800e00417809402000f207603400c0052008bc04a016e08003c819406e030014f101fe0f206f835017c0b8053026e0008203e01c00b403a01a00a0046020ec06e03041760ad04e82300777408003d010407603701800a80417e04001fc0fa06b02f013c07de40df06a02e014009b04c8252000fa07903380dc0600290124400e2061018008002200e0044001f40e805b01f00ec05401d9700f8076030017809802200ba002ec10004101f00ec0700118e016c09a02000e8068028011b002000fa06102f016004001d8f017807c03b010007c03a00e8003e81d00b603b0100074029c80d4066016809402400a00344009e04901800a404001100758010007f030816009e0490104001840b004d01e0074028011a002000e204101b80b404001f,0x183817f917ba177b173c16fd16be167f1640160115c51589154a150b14cc148d1450141313d7139b135f132d12fd12cd12b51210116b10d4103d0fa60f0c0e740dea0d600cd50c4b0bcb0b4e0ad20a5209d6095a08dd086c07fb078a071a06a9063905d50572050f04ab044803e40380031c02b8025401f1018f012b00c700640000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x2f811c04001f40b603b0100077f81f40f205e0248104076037f2077839c1700b005582a41493b01800b405402000e80680198004101f00c003a01900b00233c1920b70578258110087ff07083041780b8058027e6c0b602080ec06e02600b5800fe07d030813c09a020f206b03341760a004e8247f81e00ae05402400fc0319601b006002d01200740232c036013407802d0148046f807f03e81d00e206b01e7101b80d8060828013a099b002000c205502800740332802480dc06002f01480923805c01d808003e01d0065f80fe07d037017808203bb801f40e206e0340140061c509b01d808203b01b805af807f03e81840aa03c01ddc00fe07103601a008202fbc01fc0fa07902c00e006f7804001fc0f207402c00de20050016808002200e0045e00f207403881840920388e017008203b00f80740331802c00dc04001f00c8052f808003e81d00c205b01df982f816e0b0054829010f7807c01f40f206102b80df8814104001f40ca030016c780bc04101b807c03200e8e01840aa03b010007c03be00ce06401840a2011f405e02c8152099042f101e40af0568248123c405802bc14009f043d5507e030012407c020555064026012404800c7583341600ad052022eec1600ad05202741176a0aaa0e004e018003955415c0ac04900b80595541800ae049010005dc407903c415e0ad0467983800fe05f02a013f811abc0c205f02a007fa01920c105482901237803e81e40ec058020cb00fa06501800b40552803400dc05e02d014f102000f106082e015b1802c00dc03e01d00cc700fa0550100074035920c50608274132096f906482a414c0a40447e83341820ad0550246f007f03e81e4092037e7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204e0240038010,0x145613f21390132d12c91266121011ba1163110c10b6106010090fb20f5b0f040ead0e560dff0da80d510cfa0ca30c4c0bf50b9e0b470af00a990a4209eb0995093e08e70890083907f007a7075d071306c7067b063205e9059d0551050504bb0472042603dd0393034902ff02b5026b022101d8018f014600fc00bd007e003f0000) else (0x1b20d705f028013e08ec6c0b605701fc08203fba04001e808203e01d80c004001f00e8033ac19a0c105802bc15a0a4e807302e016c0b005702a41493608c02d80ec05801f00e006e02000f8067141700b605802b8152085d6217e04001fc0fa06e03201780ae03e80030417c0b805682a4141abc1fc071037819009ffc0f2067024c0e206f032013a000ff07e03841b40d806a033c1980c98003c81c20d4067832418209904968833418a0c105682a79f83f81f80f20780204083d58e060e607201980c92006e02800f807602f016808003a0110077c02000f2076038819407803801800b405580080030817809e04902080f005e019eac7030b802000fa0710370140092030a082000e206e0248114060020008803a000fa07a03a01840b004d01e0080023f008003c81d00c205c02b80dc04001f9d04b017407a02080f007602f0168032f017007c03c010007c03a01a0070032f011805b82000f205801b8080032008c004001a008203e01e00c005202601275638185e01c807f03c81c40d406402c6001fc0e206702f014008203e0180083f81f40f207602f016008203e01d80e2000f206803081780a003801000640112003801680a404c02000e804401c008f804001e40ec07403400a404c0240044001e40e206c032814007803001680aa000fa07a02a80f00700320120076f812c04001f40c204d01800b4023d58e061c40a082000fa06601800b6000fa07403081780b605001d80838817808c02000f206101000640116105d82000fa06101d808003a00cf7070035017c0a004f825812408e8003c81840bc05002480a4040019fa07703b01d60be05e02ec11603af403e01d80c005a02a00f80740230007d03c81c40d80490180064023780b003e010007c0320160070022b80fe04f01800bc05402000f806a000fe07602780f805e02000f806ae00f807803700f80740340190077903b01d00d005801800a404c0248002080ec07002f016809004000c9e04902080dc03e01a00c8053c81ac0d406682ec14009d0465f810007f03e818409e03b017f101e80cc06403141780b804cff03e81c409e03b00f8074023c009c04901a80cc0640300072aa071007c03001780b4052011aa81c408f00f803e0190088026f812c04001f40d603b01800b6aa044009e04901800b40400119701fc09e03e01b80bc052011e2050410007d026808003a01188013c092041014808002200e,0x1b8d1b441af81a6e1a1819b5192a18d4185417fd17b1174e16d0165f161615bd157114e7145d13e0136012e2126511e8116a10ee10700ff30f730ef60e7a0dfd0d800d030c860c160ba50b320ac20a5109e0097009000890082107b1074206d2066205f30584051404b2044f03eb0387032502c2025c01f60192012c00c800640000)) else (if page < 33 then (0x10007e83b01c20cd05e02c015a0918003f41f20ec07403501920c104950010006102080f807003000ee5f0e281963005801c0080032014003eb10e204001fe0fd07d0386000fd07d03b01c20cd8c01e40aa037010007c033f00ec06e03001780b405200e0046e03681a00ce066831011808af80700364190098f807003141820a004c824f8a0c105f02dc15c0a8049fc039019a0c105682a4126091cd06082e815c0ad0548244115fe0fd06082f81700b00507141c20c105d82e01600a004f824f8b83f812606f02780bf2e02e815c0ac015e6830414009d049fe83c41d00cd0608247e41e20c105f02f01700a0048f141820bb055027c127ac42000ff07703901bc0be05d82df5881fc0de064017dc4100079034016008203e0180083880c005701fc0f204f02080c005e00ec0056027008003d01dcb807c03b01800bc05a0260075b828013e0990488216dc14009f04c822010bc0c1e00720387101e60ad04f822f880fa05e02bc15a09ad5c1c5002f0307903c01c80700326b032e87141abac40be054027807e740ba03781ac07c03c01d80caec1600ad05502901191802c012408201d00c8046000f907b039c1c20c905c4001c20c105f02bc122040cbe0c5026012008bf80f90780304082030010702361824c0c205f00fe7031412604e026012008b7401f80e0060824c038010d5e093030817c0a801f8003881b80a004d02080f80700300168083b01820ad05502a7e81820be05d82dc154041ee07303781ac0d0067832819004e9b02d80de06701f00e006e0328003fc1f20f2077035019e0bb057824afe08003881b80c205e0268114060020b802000e206502801140610006802080f80780300148098040008e283d817c0bb05c02dc15e0a98003f81f40e2049022810407602f016f7034019e0ca063030411c041ed46af0b802000fa0710370140060029c680b6057010407f3a05d01fc0fa03e01e00ec06402a,0x15fd158c151b14b71492143b13e21398134112d31270123411de1187112410c1106b0ffa0fae0f6f0f330eea0e870e3d0dca0d8b0d1a0c9c0c530bef0ba60b5d0b2b0aee0aa40a7f0a330a0109c2095e091508be0867081007d1077b072f06d90680063405aa056e051804a8044403c6034802f1027402100193013000b000710000) else (if page < 34 then (0x17807f03f01f00c805b024c120010c680ae05601040636c0ac0498240082036018cd816c07f03c80f807603801b809b8a0fe06402d812607903b81abf816c09303c81dc0d4064f806402e01520990498247b81d20e705802bc15808e0456483141700b00548298149c80d406783301920c505802a41400910477c03981c80bc05c02c015a0aa052024fc01c80cf06602bc1580a90498104063dc0ea07202e81600af05602a412608ec105f824c082031f0056024c120041018d6024c12007102080c7a01700b005682a41117e0b70498104063fc0f8072034019e0b004982040835c0ac0498240082031ea07202dc1600a9052024c06dc507583981760b005682a41270007e83b01d60dc05802b41495809c049810407be00ae056024c082031f0057024c120041018e002000fe076037017808203e01e00e0041abcba011e04f027012605e02a013c07c0200025d0096024c0d804501e00c005a0240034001fa0fa07a02b012603aba04980eb1a02bc15209f04980db5785f81c809304001fc0f207203701900bc05401f5801000790308178092041008fe83e415a0a9049e34060824c12004101b00c7841be0c105f02f0160099049d701c80dc06402480f806e03001780b40400120088038018004e406283041740b605702b4152093048f141c20c905802b01520a004e024c1239e0be050027c1275f812601f008803c0095f8220093028011406002000f80440195f812602f00f803c009820a904c824c1230007c83c41dc0e40680314160093e0617e0be05e01c807f03e81e40e406402f015008203e011004b57824c0fe05f02a007fab1c0cc680e4054824c0fe07903b8192000c105f02b4152040c680e705c02c015a0a904980db1a030415e0a904980dbf81f00be05c02dc126036afc093027807c01e004d6065d0e281840a204f8e017004001d00d0032020f507002f014009d049eaf049817c0a804f00fe082f01580a004e824c121c20cf06082bc13e093c680be05782a4126036ff07703ac1c20cf066831815e091d6065d0e281575795f838a11e049817807c037010007c03a00e,0x181117a01761170b169a163615e0158a152714d1144713ca134d12d01294124b120211b9117d110d10c410610ffd0f990f5d0f140ecb0e410da70d270cd00cae0c620bbb0b570b1b0ac20a5f099409170899085d0811079107450709069805ca057e04fe04b4044e040203ac0360031402ca0273022701d10188013c00cc009a0000) else (0x10007f83901c20de066031416c0b0057028013c0930270042000ff07c03901bc0d0067833018c0b6049813a6c0f806702d813009303f813808203b00fe3406082fc06c02e9e04980bc02200f00275638184b80e206401f00ec06e030017803abf024c05e0110078013841bc0c104f824c11dc20c90608264127d041c20de06e03401820a004981fc0dc03e01d80df5707140ab0007f03c81d80e806e034017807c0379b02d80ec03e01b809802d10027813406002d0088038011fa0f906082e01480938003c419e0c506082a4127c507f03e01820be05b824f1a03d81820be04980db3c1820be04f824c123fc0f806082ec1700b704980dae803e01c00c5060824c030010dc05e01f00dc06002f013007c03a0190074001820bc0548280122040d5e0fc078024c0da02d8003e41e20cf06282c0127ac0cba1c5032eb032e87140e2051027ff03f01820be04980ea4c0fe06f017eae0e2839743840018a0c105e02e0160093038013a000ff07b03b816c0ae02080fefc82f815e0a904980da20050018007402200e0047d02f817809301d70833c180093020008403a019e285801920c005682a4126088030815009a04000ec7c1c20c0049810004001f00e8064013ac0cba1c5002ff03f017c0bc04980eb8a0f907b02f816e093cbe1c5042e5f0e28397e817c0bb055026807597c38a0d5d6216004001f40c205e02a0140092020d625540a703380dc05e02a014009e04d007001358197438a085de05d02d815c04101fdf010007d03d01e409a04501e6b10b002000f206102a013c092020c6c0b6057010407e03b8003e81e80f206102e014009203c0104001f40f207603081780b804901c0082f008003e81e40d005801c5f82bc126041018f141f00cc064024c0f19a0cb06282f01600ad0527b03b81ce0cf06482bc153e20ee072834018a0b0bf05c024c082031bc03f01f00f0064027813009300f68832418a0b805802a4149e20bf05c024c082031,0x1655159614fe1473143413eb135e131212c9128d11e611c1114410ed108910400fe90f920f460efd0e9a0e340dab0d540d080cb10c7f0c330bea0bbb0b960b160ab20a660a0f09d3097008cb084d081b07d207880763073e06f506d0065005b60584053b04d704640418039b031e02c7028b024101eb0195014c0110009f00490000)))) else (if page < 38 then (if page < 36 then (0x32e04b81740ae05601b807c0300077e83b01b60d006783341192f08003e41e80b804001fc0dc06102f01700a003ebc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001d7e01580a802080c62006102680c005a020008803a2006102680c004001d008803a2005002080b404001d008803a800c003c818408203e01e0082e9027813806101080674018209104702301110007f03e81e40dc05e02e00ec05ff40f206102480b4052011cd062830413a09a04ce8033416009f04e824411d8d015c0a802080c6000fa079026810405a02000e8052000f107703b01920c50585f82f008003f81f40f207203701900bc05401f00e00440129601f409a03c01800b4048011bc02000fa079034015c0717c04001f40f206c02d81075707140a204f008eae0e285f023808003e81e408203e01800740330007d03c812408a04101f00c003a0198003e81d00c204d02080f807003001680675707141ab9a0bb050027c13a085a0030008203e01e00dc060020d5c1c5030814409fc509b017c0ae04101d80df8810006082839f83f01e008103f818758197438a0cc0645d204c02400c2041010ff83ac17c0af04980eabf024c09e0110078012e9027813802100c8046e9027813809804800840310006703041780b8050024c082031f00560278126041018807bf81fa0fb075038419a0c105802b8126041f805b024c082039e106082c012604101ef0833018209303e0130039c20c10498134083fa0eb05e02c015e0ad0527f02d812604101f80efa81c80de068033c198093047013b8a0b604c024c12005e01f00ec03e01d0087083781820be04f824ff41d60be05e024c0753605b01d807c03b01c00dc04dc508003841920c105f02a4126091b604f024c08203f01dfe03e018a0bc05c0290127c80e106a03301920c506082a412208cba4098048010404201ffc0780304126081020fe83c419e0c5058024c1030007883841820bc058028412608f020de02e00f807803b010007c03a00e0065b020008203e01e00e006e032018009803e019,0x1782170f16b916141598152914ea1486142213be135a130e12c51255120011b71161112210b2105b0f9c0f380ee10e8a0e4b0db10d340caa0c850c3c0bd80b990b420b120ac60a870a3b09f209a6095a09010890083a07b00774072b06d50699064305fa058a04ff04b6046d04090398034f02f9027c023001e70191011300970000) else (if page < 37 then (0x2aa838018006002a0102aa83001500400145d004c0062aa82b813002e00c55507002b812406001755507002b01240600167c83c819e0be05d82e014009f04c82581255541fc09803f0062aa83f81c007e0305d004f007ae8027003955418009c0200072aa830013c04000f57827c12408f0427c83c81e20ea074f903841b00be05b827c132092fe07e03e41800118003c81e20e806a033c18a0b00426f02f814009f04b0248112084f206f035019e0be050027c13208e042007a000f207883b81c80d006682c01535a092048823410dfe0f2077839015fe40f1077839015f8a0a904902441140899f049024411e084ec05d82c015a092046021bc81dc0e405f02c015e0a90490238109e40d4067830417c09f04e82481099e09f049023c109dc0ed073039017c0b0057829810c084f2073039019a0c105d82b4153fe0f907903901a80cf06082f8125e40ed073033415be40f1077839019f9a0ad049023410d9e092048823c109740b4e022ba45a90115d22d3827804401eff07903c41de0e4ff07903bc1c80cff2077839019e0afcf057824811e084af049024411e084d006682c01520a0049024411d0007c83c41d00d806802e01617609f04d82181092408a0430213c81d40e60727f83f41e80e106e02eefc04a015009804801e40e20300136b006702b80fe071037ec83541780b80590293f81f00df06b02ec1700b705902bc13e09b0470210077f20e106082f81780b00507c03c01c80c805c02c01520a40446a83141780bb050027c13b5c08003e81c409e03e01d80c005e02d008ff03f01f00ae04e026010007e02a00ec06e02e008f3f07c03c81e00780387a03041700b205682a4129ac40e700071037014009a03c01800b404800c,0x13ce13821343131e12df1293124711bd117e113f111a10f510b61077103b0fff0f9c0f600eef0e8c0e020d910d550d190cdd0c940c580c020b850b150ad90a5c09f90989094d091108d508990874084f081007d40798075c072006e40681061d05e105b20583053a04c7047b04320381032b02bb026501db013700eb0095007d0000) else (0x17ecba61c406d83501800be05e028013e09904202000837483880f206a02f813e061020808758850410007d03c81840aa04101c6b10e202480f807803865f0e281563805c020808003a01400650018006102080f80760380186001f40c205c02c013c08203e01c0083b51abc0de06402780beaa071028203e01e00c005e02000f8013f81fa0fa07c03d01c00cd06002f013babc3880fe078830012407e03c01c80233a05d00f807803b01900340177804001fc0f206102a80e006fc407f03e41e40f10600248023800bb05b82000fe06e02f010407c03b01b80c005f6004001840bc0550280083880bf04ff8030015c0a80480100063ac41f006102d01640a9c407f82ffc81840bc058028010407c03c01800832f87141980c8f107703b01d00e406a033c18a0b004275638185f010007d03d01d00e206601e6803141820a9050024812208e0456e02ec16e0a905002741320920424001f40f206102f013c09a02d0105f010007d03c818409a02da001e40c204101f00f00600209600f005e02d015004400bc40a0010407c03c01c00bc0400118801c40c203000e8044018008f207202dc15e0ab0538248109dc0c505f02ec1600af05682480750007f83e41e40ee07203781a80be04965c05d02b815809e04e02400f404101d80c344871419e0c105f02bc1520920267141e40e4070837819e0cd065031815e092e203c815a0a90520248122086042f883341760b00568248118086ba010006082f81700ad00e00433c19a0b005682801240910427903b81c80de06a034019e0c9049023809de40ee07202f81760b0057824811c084f207703901820be05782b412408e0427903b81c80c105f02bc1520920470213c81a80cf05f02dc14009f04902131a02d813c04101fe34057027808203fc6810007f83e41e40cf06282b808203fff07c83c819e0cd062830417c092022ff83e41e40cf06483141820be0490117f41e40ed07302b7c81c80cf05f02bc1540a60490212000ff07903901bc0c105f02bc15208ef907903c41c20cd0578246e802400217401820a104900700317401820a104900780397401820a104900780315541fc09e03f007aaa832018004802055507002780c001e,0x1925187117fe178b173f171a16c3165f15e2159615161499141913b5135112ed124911f211cf1179112d110a108e105c0fdf0f5f0eef0e7f0e0f0db80d540cfd0c8c0c280bc50b550ad70a4a09d7094c08db0878081207af072506a8062b05ae053e04ff04c0044003c30346030a029a021c01c601a10155010900bd007e003f0000))) else (if page < 39 then (0x67030417c0af049824409c01ed5e0ce05f024c12206102f815009dabc2020f106082f812607903901c00c205802a010407c03801bff03e018a0b0049820409c0418003e01980c506082f01700b0049820409c04c020f142000cc05e02e012607003001380910007003141820bc05c02c0126070030013b301820980498180082018a804001e409203801800a4040019b082000f205802480e00600290045d0080030417c0b00498070031f00c5058024c1020610270107fc1c20d8068033c1820a0c105f82bc12604100f6603041260900300104021fc0f8078033016c09804982400c201f00866030413c093030010403dc5058824c09dfa09e049824408202100cdf02f015c0ac04980ebfc1f00f006f824c10204e020f141f20930276af0b0024c10007f03081500a004d0100067c41c80d1062824c1237c0bc05782b412603ae2850419c09303e818409c01d00c80478a0ce049819409dc009c04982400820210084001fa0f4075832c1790007e83e81f20e0062830417809c049fe03e41e00c104f02701260410187141ca0ce049813b1a03e41e20e406283041520930488104063e00ea07382f81580ab0498138082031f007202f81580aa0498138082031f006702b012604e02080c7e81820bc05d82bc126041fe07d03b01d00bc05c02080ee30057024808003e019008eb032e87141e40f106f033c12408e02771017e0afd6065d2aa071422004f02080c003a0110077b02f816e0a604b00db58197438a0e5aa81c409404600e205001800a404001f00c80478817903400c005202000c8023880f204f8274132092fd07683941780b805902538183c00e6070e203c81c20bb05c0274132092e203c81e20af056829aaa044407c03c01b80bc05a02a008802b880e406a033018a084e203c814009f04e8264125c409783f818009903f018409204001800bc05a0110074400c2049018006402200ebf40ac0540104062011f207882f816e0af05502a6000ff07e83e81e40f1072035017c0b70497101f40be05e023c117c406001840aa041010dfb2e987101b40d406002f81780a4050027c13209404602000920410148023880e006b835017c0a004f8264124087e2035c17c0a004c825811e087,0x195b18f8188517b7175416af163115a6155014e0146f140913a61350130712b1122711d111a1114b1102109f106f0fe20f990f500ed20e950e3f0df50d770d070cca0c3d0bc00b500afa0aa40a4209eb096b094808bb0872084007a6074206f806a20670060c05c2054204f804a103ef0398034c02f6026b022101d700e200640000) else (if page < 40 then (0xf806082a4126078037010407603901800bc05a00e8003c81d80e806102080f807803000ceae0e281e40ec071037019c08203b01800bc054026ff07d03e41ec0ee070833fc019e0cc05602a413a0930488104063c507803301900ac0498104063f20f1070833c18a0b0049f141f20be05e02dc12603a01b4b00d803c01680a8048011b003e019809304001840bc05002280800338209d04c824ef81780aa04980ea000ff06082f016e0b00207403041600ad0548223f81f00f7074835bfc1f80f9070833c1980c9049f2035019e0cc064831415e0a904e8247f815c0ac0498100059fa0f107703901a00c506082c0127fc0f8057024c0f0040c680930480104072031fd06682b413a093c6817e08f02e015c0a604c024c10007f02f013c08203e00ff142c00ce04982000c205f02800838a0fe07e83c419c0c905702a4126090018c001fa0f207883901920c505c02c015e0a90447e83e41e20e4062830415e093ba01c5067024c0c204e008803f8a11007e03381520930308140060011fc066030413a0930467e033018a0c105682a4126088f1066830415a0a90467142c00e0066826412607f038013b8a141070033c19a098049813b8a141070033c19a0930388138040011e284041fc09303e01e40ee0700275e01fc0f806402d813809804981c4039c50bc03fc1c00cf066824c09dc50a083f81c00cf066824c09c03001000478a0fe070024c09c039e284001c00cf066824c12204e0187141fc0cf049824409c03fe0066830413a093048fc038019a0c50608260126041010fe038018209d04982468210007e83801900bc04c024c10007903881900a004e02480e0060020e284001fe0e0067833412604ef807203341820a904981e0058010f806c024c0820390087f83f41820b0054824c08203f0086342e802a412604101f80ef8a0ff07e03c01c00cf066824c0e204e00efd03c81c40c204901c008003bf80f8070032015809c04981c408201cff07e830412603aba01c5070024c100079030817809c04901f00ec03e01d0077c039019a0c806283041600a9049820409c041e282a012604ebf00f107703901c20c5060824c082031f807083201820be04f824c122041cc06082f8126091027013003dc5067024c0c004e0246af04981cfe01c00c50608264126091,0x1a3419901913186c18161799173516df167b16241599156a152e14d7148e145213ef1372132912b91270122411e8112710b6102b0f930f300eca0e4c0e030da00d570ce60c820c040b930b150ab10a2609dc096b091408cb085b0812072c06c80658060f059f054604bb045903dc03a002df024802180198012800c5007b00560000) else (0xe046ed2e807141fc0fc070030412607c03501900ae050027810407c020e046ae2e807142380b7049815c09e04001d808003e01dd5c57e0e284e8238118049815c07c03b010007c03a019d5c5d00e285042380b7049813c07602000f8077811b0c12605f027807e740ba01f00f007602300d7f82dc127abcba011e04e024c0a804f01f008003e0048e015408a03b010007c03b0007f83901c20dc0678314140093e046c32bf047812605e02780f807602000f8013f41f40be04980ebfc1820b7049e402601260790308166000fd07d03ac1820930480180082010d5c10007e83e81d60e1060824c083f00e0062830413e099049dd00548270126041010fe03e018a0c10498184082021d5e14104982000fa07903b0184076038be05e01c00cc05d024c10007d03d01e40d00388003c41dc0cf06282c0152093,0x9c408dc0828077406da068e063706150588053104c0042603ea03bb037202f40281022b01df017c00fc00640000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2582 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9312 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000200000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000005000000100000002000000000008000010000410008180024000000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9313 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9313 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9313 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9313 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9313 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9313 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9313 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9313 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9313 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9313 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9313 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9313 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9313 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9313 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9313 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9313 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9313 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9313 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9313 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9313 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9313 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9313 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9313 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9313 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9313 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9313 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9313 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9313 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9313 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9313 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9313 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9313 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9313 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9313 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9313 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9313 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9313 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9313 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9313 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9313 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 22, refAt (2560+i.val)<9313 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2582) : refAt i<9313 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9313, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2582) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9313, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2582
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a10043c11fc010f00870078c22fc01e300f1008dc419c02370d3b008dc418c023710a7008dc417402370025008dc352c0237105b008dc2a7c02370eb1008dc35b402370fa3008dc383402370f49008dc00a40237078d008dc1dac02370d15008dc00b41b9d00f18418803c60ffe00f1847c803c6243a00f18a0f803c619f600f18176803c611aa00f183a2803c601f600f18265803c601e2011b84728046e22c6011b88c48046e11b6011b820a8046e076210a48078c0b2c01e30f0b0078c2ef4231100318530800c6228a0031853d800c6006e003183a6800c612860031849f800c612760031849b800c6283e00318418800c6092e0031886e800c6006200f183ff803c6217200f188af803c611f200f1890e803c600fa00f1867d803c623ea00f1840a803c6059600f18043803c604ce00f1820182bc2010f11450043c133c010f079b0043c2094010f081d0043c3534010f0a8b0043c336c010f0713054f401f6283e007d886e801f622be007d853d801f62172007d8267801f60f42007d8412801f620ce007d887e801f620c6007d885d801f6145a13c28018c4374006304970018c033c006314250018c29ec0063074d0018c250c0063093f0018c24ec0063007d0018c20140063112f0018c1304006300310043c1d14010f07470043c4f5c010f08d50043c2a7c010f09030043c0974010f0cfb0043c10f4010f10df087e400c612ae00318067800c6284a00318412800c622d6003186a2800c62076003186b2800c6228a00318267800c60e9a00318a0f800c6105600318417800c61abe003186e2800c6106200318503800c601ea00318265800c6229e0031881c800c6151e0031867e800c61e0a00318a11800c60062008784968021e1b56008784bd8021e282e008784b78021e04360c40803ec255c00fb10dd003ec125c00fb0a7b003ec133c00fb141f003ec425c00fb049b003ec03d400fb08d9003ec461c11e100318412800c622d6003186a2800c6284600318067800c6284a0031853d800c6099e003183a6800c6283e00318004800c600fa003184ab800c600620087824b8021e21ba0087884b8021e09360087807a8021e11b2008788c3823c2006309570018c01f4006300cf0018c509400630a610018c133c0063074d0018c121c0063141f0018c03e4006308d10018c126c006307450018c2364006308f10018c00c4010f08d50043c461c010f02eb05c4401f612ae007d8067801f6284a007d8530801f6228a007d853d801f6006e007d83a6801f61286007d849f801f61276007d849b801f6090e007d8a0f801f61056007d8412801f6105e007d86af801f61b8a007d8418801f60fa2007d83e6801f6100a007d8018801f61712007d886e801f61b22007d807c801f611a2007d890e801f60e66007d83a2801f6196a007d866d801f6178e007d846a801f60956007d86a6801f608f2007d81c0801f61b3e007d87f1801f607fe007d885d801f616d2007d86a5801f6074a007d800782a72006309570018c033c006314250018c451400630a7b0018c1d34006309430018c24fc0063093b0018c24dc006308310018c1f44006307cd0018c0c44006308f90018c0c3c0063048d0018c4874006304c10018c00c400fb0d3b003ec33ec00fb122b003ec235400fb0745003ec03e400fb0497003ec028c00fb11f5003ec2a7400fb02cb003ec09cc144500318067800c6105600318412800c6105e003186af800c6228a003186b2800c612e20031881d800c6006e003184a1800c6127e0031849d800c6283e003183d0800c60f3e003183cd800c6092a0031882e800c6004a003185f2800c6009600318043800c6019200318487800c6181e003185f1800c6246a00318549800c600fa00318496800c612ca00318a13800c6024200318018803c6145e00f1865c803c6095209028004c50a4001308250004c45ac00130d450004c508c0013141f0004c03c40013000908af403c60ffe00f18067803c6105600f18412803c6105e00f186af803c6228a00f186b2803c612e200f1881d803c614f600f1801b803c6128600f1849f803c6127600f18a0f803c60fa200f183e6803c60f4200f183cf803c60f3600f181a4803c621ca00f188bc803c620ba00f18012803c617ca00f18025803c6010e00f18064803c6121e00f18607803c617ae00f1891a803c6091a00f1803e803c6125a00f18186803c612ca00f18a13803c6098200f18090803c6006200f18517803c6197200f1825482322001307ff0004c50a4001300cf0004c20940013116b0004c3514001314230004c20ac0013082f0004c357c001311450004c3594001309710004c29ec001304cf0004c00dc001309430004c24fc0013093b0004c507c00130dc50004c1f44001307cd0004c4574001303110004c13040013048d0004c002401e310670078c34ec01e3105d0078c009401e30be50078c021c01e30c0f0078c03c402370097008dc42e402370fa1008dc4cfc1e09000988a2800261062000983ff8002614f60009847c80026243a0009825b8002612860009849f800261276000988ae80026098200098a1480026104a000988b5800261a8a00098a1180026284a00098a0f8002619f60009846a800260ed2000988d18002611da000986ea80026153e0009808d8002602ba0009800482466005a0919865e832120ed308d503b4c1d140ed3094303b4c24fc0ed3093b03b4c45740ed304c103b4c033c0ed3082503b4c45ac0ed30d4503b4c508c0ed30d6503b4c45140ed304cf03b4c00dc0ed3074d03b4c24dc0ed3048503b4c20ac0ed3082f03b4c357c0ed30dc503b4c25fc0ed311c303b4c24640ed3076904dac236c136b142b04dac03ec136b0e6704dac05e4136b00a304dac47d4136b10b904dac3c14136b0f4904dac2adc136b0815082a41da610560769841281da6105e076986af81da61b8a0769840c81da608ce076989e581da6268a0769878281da6098a0769811e81da61166076983b4826d22857082b0a15c20942857082f0a15c50ac1abd) (ReplayFast.packedGroup 4 0x1d70d470075c451401d704870075c254c01d7138d0075c201c01d7135d0075c4d5401d704850075c133c01d708310075c20bc01d707d10075c1e8401d7079f0075c1f2c01d7079b0075c209401d708150075c481401d707d90075c313401d700eb0175c128c05d7081d0175c287c05d710ef0175c440c05d70ad70175c27ec05d704010175c4a5405d7099b0175c0da405d702b70175c3dec05d70b8501cc403ae104a00eb88a2803ae26aa00eb83e5803ae12a600eb89c6803ae100e00eb83e8803ae240a00eb8626803ae0fb200eb840a803ae092600eb8086803ae01fa00eb84a1803ae127e00eb849d803ae091e00eb84aa803ae00c200eb850c803ae26ba00eb86a6803ae1baa00eb86f3803ae082200eb8248803ae15ae00eb823c803ae199600eb807580bae012a02eb885c80bae1bca02eb86e580bae0e5602eb801b8031a055b00610156c0274055b000f066540486100e0121840b8048615ba0121815680486231e012183ec8422a02370a7b008dc430c0237080d09f8403c60f3e00f183d0803c6174a00f18a0f803c60f9a00f183e7803c6067200f185d682a02010f07ff0043c1f44010f07cd0043c29ec010f03110043c1234010f00310043c033c010f14250043c20ac010f08250043c20bc010f0d5f0043c4514010f0d650043c25c4010f0a610043c45ac010f04cf0043c00dc010f074d0043c250c010f093f0043c24ec010f09370043c507c010f))
def a0 : List (Nat × Nat) := [(4,0xe046ae2e807142380c105b824c0ae04f01d808003e01d), (24,0x6ae2e807142380b7049813c08203b018808003e01d), (62,0xc681c507203041740b7057024c082031), (67,0x357174038a11c07c830417c0b7049824409e04101d808003e01d), (117,0x1ab838a141056824c12004e00f807402200e), (120,0x3381820b7057027c126090), (141,0x7141f20c105f02dc12603a), (144,0x7c038418a0c10548274126090), (342,0x440092041016807402200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef0666416ee104a05bb8853816ee076605bb8159828aa0b2b10c302cac254c0b2b081902cac25540b2b11a302cac11ac0b2b02eb02cac2b740b2b135d02cac469c0b2b04af02cac4e340b2b080702cac133c0b2b08fd02cac131c0b2b0abd02cac1e840b2b079b02cac20940b2b081d02cac46940b2b0d2f02cac25b40b2b0ae902cac16340b2b04a102cac45bc0b2b11db02cac24fc0b2b118d02cac4dd40b2b0a4d02cac438c0b2b093b02cac4d8c0b2b091d02cac003c0b2b010702cac04340b2b0fd102cac3fec0b2b0d3b02cac422426bd0047842d8011e12a60047840c8011e12aa004788d18011e08d6004781758011e15ba004789ae8011e234e004782578011e271a004784038011e099e0047847e8011e098e004789aa8011e105e004784128011e10560047851f8011e1566004785468011e0e920047855e8011e0f42004783cd8011e07fe0047840e8011e234a004786978011e12da004788b78011e127e004789b88011e12760047849b8011e12660047802381656231a0595802e8165615b2059588c98165608f2059585748165624da0595824f8165621ca0595886a8165601f6059588618165602020ab88023c131c008f09530023c2554008f11a30023c11ac008f03ff0023c4694008f04af0023c133c008f079b0023c2094008f138d0023c201c008f08190023c23f4008f081d0023c45bc008f13710023c1c4c008f082f0023c20ac008f0a3f0023c4d54008f0ab30023c2a34008f08310023c4e0c008f095b0023c12dc008f04a10023c4dd4008f09c10023c0bac008f135d0023c469c008f07490023c503c008f004702cac16340b2b006102cac003c0b2b009d02cac10040b2b010102cac07ac0b2b0bc702cac4bd40b2b04ab02cac1db40b2b0b5b02cac350c0b2b04bf02cac2aa417ed040184a98100612aa040188d181006157a040184b681006127e0401849d810061a5e040189ae81006234e040189c68100608020595807d816562132059588448165614f6129e8200c4364080305950200c03ec0803049f0200c033426b103ff81ff841ca05d709530175c4e3405d708070175c133c05d708fd0175c4d7405d713550175c255405d713770075c4e3401d7135d0075c4d5401d709550075c254c01d704cf0075c22fc271d0047856e8011e08d6004783d08011e0f36004782008011e15ae004788398287a002f0487000bc254c002f138d000bc201c002f0a9d000bc2554002f0061000bc2864002f135d000bc4d54002f04cf000bc1f44002f07a1000bc1e7c002f07cb000bc2094002f0943000bc4514002f103b000bc351c002f093f000bc24ec002f0937000bc011c002f00170075c352c01d708150075c481401d707d90075c313401d700eb0175c2a4c05d70b850175c4a7405d7012d0175c0bac0b7700fb02ddc1cf40b7711a902ddc426c0b7710d702ddc507c0b7710eb02ddc22240b7713b102ddc11ac281902eb840a80bae1a8e02eb841880bae26d202eb89bc80bae230e02eb82df80bae245a02eb89ab80bae234602eb86b880bae072e02eb88868353201d708250075c1f2c01d708070075c1f4401d7093b0075c24dc01d70d4b0075c481401d70c4d0075c1f6401d708150075c018401d70a190075c20c401d7079b0075c125401d7122b0075c426401d711a10075c1cf401d700d50075c487401d700eb0175c0adc05d709b30175c24b405d710ef0175c42b405d7081d0175c3f9405d704110175c3bb405d70de70175c443405d70dcb0175c124405d7039d0175c00dc05d7072b0175c12b405d700c70175c032417c9001784a18005e127e0017849d8005e228a001784aa8005e00c20017850c8005e271a001789ae8005e26aa001784a98005e099e0017804e8005e001e0017800b80bae213202eb839e80bae01aa02eb807d80bae025a02eb89b480bae0b7e02eb88d180bae1a9a02eb845f84e3a002f0955000bc0274002f0943000bc24fc002f093b000bc351c002f0487000bc4e34002f1355000bc254c002f04cf000bc20ac002f0825000bc20bc002f0d5f000bc3714002f0831000bc4a74002f012d000bc005c05d712070175c458405d704cb0175c118c05d704710175c4ec401f5001789aa8005e12aa0017804e8005e12860017849f8005e1276001782438005e253a001780968005e151a0017869d8005e002e02eb86b280bae12a602eb89c680bae100e02eb841580bae104a02eb841780bae1abe02eb853980bae05d605bb848e816ee1d0205bb88d4816ee27fe05bb8a0f816ee22b210c28175c4d5405d705c70175c250c05d7093f0175c24ec05d70d3b0175c255405d7009d0175c40ec05d70d650175c4d7405d709530175c133c05d7047f0175c4da405d713790175c16fc05d714130175c468c05d70d3d0175c42d41ba9012d86a3804b6228a012d89c6804b626ba012d89aa804b612aa012d84a9804b6099e012d83a4804b6258a012d807d804b60996012d8126804b622c2012d82dd804b62346012d86a6804b6117e138e8075c209401d707cb0075c201c01d707d10075c481401d70c4d0075c1f6401d708150075c20c401d7079b0075c426401d711a10075c035401d7121d0075c0adc01d70afb0075c43bc01d703eb0075c207401d7138f0075c247419f9004784a18011e127e0047849d8011e126e004786a38011e2076004788a28011e090e0047850c8011e271a004789aa8011e12aa004784a98011e153a004784188011e020e004780858011e021a004780758011e08f6004788568011e22ee004784968011e1a760047891a8011e24560047884c8011e0e3a0047838f8011e0e42004783918011e0b0a0047853d8011e0e860047806a8011e187a004780598011e1a9600478023804b6177e012d8a108430a01d701070075c03f401d701010075c250c01d7093f0075c24ec01d709370075c255401d700610075c286401d704cd0075c03ac025b0d4b0096c0274025b000f0096c47bc025b02ad0096c3754025b012f0096c04b405d70bf90175c1cdc19b1) (ReplayFast.packedGroup 3 0x1ef87b9807be192601ef858a807be123601ef8158807be067a01ef8491807be256e01ef84bc824fa008f09530023c2064008f09550023c468c008f046b0023c0bac008f0add0023c12bc008f13550023c20bc008f08250023c20ac008f0a3f0023c2acc008f0a8d0023c1d24008f08310023c4e0c008f095b0023c4e34008f07a10023c1e6c008f04b70023c011c03df04c500f7c110c03df044900f7c221c03df088900f7c220403df087b00f7c345403df10c300f7c406c03df00d100f7c165403df08bf00f7c0f3403df0b8b00f7c12fc03df05bb00f7c2b9c03df0b6900f7c0e8c03df03b100f7c137403df138500f7c4d2c03df0d6300f7c3b5c03df133900f7c378c03df01cd00f7c37ac03df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x138d02cac201c0b2b135d02cac25540b2b04cd02cac20bc0b2b0c5502cac115c0b2b0f7302cac0f540b2b10b702cac13740b2b138502cac15ac0b2b058f02cac23d40b2b0e5302ac407be218601ef81e6807be15ba01ef8235807be103201ef8403807be157a01ef8417807be0f3e01ef83cd807be20e601ef85c5807be098a01ef862a807be0ff2) (ReplayFast.packedGroup 0 0xb2b04af02cac254c0b2b))))
def a1 : List (Nat × Nat) := [(11,0x357174038a093048013803e01d), (35,0x1abc38a0fd075838412604e), (117,0x38a0e4066824c10204e), (150,0xd5c1c50a0024c0f204e01f00f0060020), (247,0xfd07603a81ce0e106683201820ba05802b01520930480138082030), (373,0x7142000bc049820409c04c), (511,0x2000fd07d03ac1c20cd), (512,0x1c50a003841980bc056024c12008002700e0060020), (714,0x1c507d83a81c20df05e02e815809c04982401000710360138070030), (733,0x2000f8070837019a0c806082a4126091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138d002ec254c00bb0807002ec133c00bb0819002ec23f400bb0825002ec28b400bb135d002ec4d5400bb0955002ec20c400bb07d9002ec320400bb0c93002ec2a0c00bb121d002ec4a5400bb10d5002ec468400bb10d3002ec42cc00bb045f002ec0d2c22bd004784a98011e271a004784038011e099e0047840c8011e11fa004789ae8011e1062004783cd8011e104a0047856e8011e008e005d890e8017603de005d840e8017607de005d802e805fe0566017f8516805fe21be10b0802ec254c00bb046b002ec133c00bb079b002ec209400bb138d002ec201c00bb0819002ec23f400bb01ef002ec207400bb04af002ec128400bb1375002ec255400bb11a3002ec2af400bb096d002ec24fc00bb093b002ec24dc00bb0933002ec0c6c00bb04c7002ec469400bb116f002ec4dc400bb0713002ec017402ff083100bfc011c02ff121d00bfc0fbc02ff0d2f00bfc0e9c02ff082f00bfc1e8402ff099b00bfc12cc02ff02eb00bfc2b7402ff135d00bfc469c02ff135500bfc20ac02ff0a3f00bfc2acc02ff0a8d00bfc1d2402ff138300bfc256c02ff04cd00bfc4d8c02ff0a1f00bfc0c9402ff049f00bfc0d2402ff00fb00bfc040402ff010700bfc0dec02ff058d00bfc003c02ff09bf00bfc3a9402ff12f500bfc2fe402ff0e5500bfc1d8402ff076d00bfc272c02ff072900bfc05fc0eb9037b823580dee100e037b83e880dee0f96037b890280dee27ca037b856b80dee06f603b1822782cca064b04cf0192c1e6c064b08250192c254c064b138d0192c201c064b08fd0192c2074064b04af0192c1284064b13750192c2554064b11a30192c2af4064b096d0192c24fc064b093b0192c24dc064b09330192c0c6c064b03ef0192c34bc064b03690192c0e9c064b04b30192c0bac064b135d0192c20c4064b07a10192c1e7c064b03590192c0aa4064b135f0192c0c94076307d901d8c3b64076309fb01d8c3dec076302b701d8c2e14200d0325825780c9612aa032584a980c9626c60325826780c960f360325841280c96271a0325840380c9611fa0325840e80c9622de032589b880c9600ba032588d180c9626aa0325841780c9610560325851f80c9615660325854680c960e920325841880c962706032584ad80c960b1a0325820080c96001e032584df80c9602020325808380c9615720325859a80c96092213e8818dc254c0637138d018dc201c06370955018dc441c063700a7018dc464c153901ef8023807be12a601ef8235807be271a01ef8403807be099e01ef840c807be11fa01ef89ae807be26aa01ef84aa807be106201ef845f807be079a01ef82dd807be03f601ef80f780c6e21c6031b886c80c6e0762031b892884f6a03f7046b00fdc0f3403f705bb00fdc201c03f7081900fdc23f403f7083100fdc487403f7082f00fdc1e7c03f7079b00fdc1f6403f70fe500fdc104403f70de700fdc324c03f708e700fdc41cc03f70b1500fdc246c03f7031b00fdc115c18a901ef84a9807be26aa01ef89c6807be08d601ef845f807be079a01ef82dd807be100e01ef8267807be103201ef847e807be106201ef8023807be243a01ef84aa807be234601ef8175807be15ba01ef8417807be104a01ef8415807be147e01ef8559807be151a01ef83a4807be26ba01ef83cf807be0f3601ef80f7807ee093e01fb848d807ee06b201fb858a807ee055201fb8649807ee0ff201fb85c5807ee14ce01fb860f807ee097201fb81c4807ee1dae01fb8473807ee0b2a01fb890d807ee1a2a01fb806d8343a03df095300f7c4d5403df138d00f7c11ac03df08bf00f7c0f3403df05bb00f7c201c03df04cf00f7c206403df08fd00f7c20c403df004700f7c487403df135d00f7c255403df07a100f7c1e7c03df079b00f7c07bc03f70a6100fdc07ec064b03310192c0adc064b091b0192c0d64064b0b150192c2df4064b08690192c43c4064b11850192c1e84064b135d0192c254c064b138d0192c201c064b04cf0192c2064064b08fd0192c20c4064b00470192c4874064b09550192c07bc064b0a610192c07ec064b02b70192c1e7c064b13550192c11ac064b08bf0192c0f34064b05bb0192c1e6c064b03310192c246c064b0b150192c2df4064b08690192c43c4064b047b0192c469c064b082f0192c2094064b082b0192c28fc064b0ab30192c2a34064b07490192c468c064b02eb0192c2af4064b09450192c2504064b093d0192c24e4064b09350192c4e4c064b0e3d0192c343c064b118b0192c03ec064b01eb0192c041c064b13e90192c1244064b115f0192c3454064b0add0192c3b5c064b120f0192c1fe4064b048b0192c4edc064b0b8b0192c12e4064b032502c5c300409ad0325808380c961062032589c180c9612b60325841780c96104a0325841580c96147e0325826680c96187a0325852280c960b16032586f183f5a03f7139300fdc206403f707d100fdc1f3c03f711ab00fdc237c064901ef84a9807be26aa01ef89c6807be08d601ef845f807be079a01ef82dd807be100e01ef8267807be103201ef847e807be106201ef8023807be243a01ef8259807be12aa01ef88d1807be05d601ef856e807be26ba01ef88d3807be095e01ef8417807be104a01ef8415807be147e01ef8559807be151a01ef83a4807be270601ef84ad807be099a01ef83cf807be0f3601ef8861807be03de01fb825c807ee081201fb81c4807ee1dae01fb8473807ee095a01fb82ca807ee14ce01fb83fc807ee097e01fb8649807ee162a01fb867c807ee095201fb83b4807ee07aa01fb81eb807ee1a2a01fb8687807ee100a01fb80fd81df61536077d84e081df60efa08c9808982326148a08c985fb823260ad208c9826c8232603c60f688402c1d24100b04cf0402c1334100b08050464c1354119304d90464c0144119301130464c378c188d080583a48201600ae0805852082016188e080580f5820161bc6080580cc82fda0ed3095503b4c13740ed3138503b4c15ac0ed3006103b4c067c0ed3015503b4c4134114d) (ReplayFast.packedGroup 3 0x82b0175c21e405d7087b0175c21f405d7087f0175c4cec05d7027f0175c504c05d70c5d05af409fe099e027f89aa809fe12aa027f89ae809fe26d2027f84a9809fe099a027f8418809fe1a2a027f88af809fe1a1e027f847b809fe01a2027f80c1809fe2696027f8811809fe1ac6027f87f5809fe0b46027f8808838ca03df0b8b00f7c21ec16b5017f84aa805fe21a2017f8250805fe099e017f89aa805fe26ba017f8023805fe1a22017f89b4805fe12a6017f89c6805fe100e017f8266805fe1062017f822f805fe08d2017f81a9805fe1dae017f8592805fe1646017f8252805fe04fe017f8881805fe2696017f8811805fe0ad6017f82c7805fe2672017f87f5805fe0916017f800a8480200bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f84aa805fe0f42017f8541805fe15d2017f80bf809fe03de027f83fc809fe2206027f878e809fe23d2027f8591809fe07f2027f81b8809fe04fa027f8244809fe0692027f876b809fe232e027f8175809fe15aa027f8221809fe110e027f8444809fe1102027f899d809fa05d708310175c487405d704b70175c4d5405d709550175c254c05d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17f8418805fe243a017f825b805fe008e017f802e805fe104a017f8516805fe0f36017f840e805fe0942017f8688805fe105e017f8415805fe147e017f8559805fe26ba) (ReplayFast.packedGroup 0 0x17f84a9805fe271a017f8403805fe099e017f840c805fe11fa))))))
def a2 : List (Nat × Nat) := [(35,0xd5e1c507e838412604e), (46,0xe283f41c00cc056824c12204e), (191,0x6af0e283f41cc0cc04e024c12204e), (247,0x2000fd07a03ac1b80bc), (253,0x7e83e01d40e1066832018a0c105802b4152093)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae50192c0b84064b04a50192c0ea4064b11030192c0ddc064b03730192c2b84064b07f90192c2df4064b0b2f0192c0dc4064b02b70192c0aec064b08750192c21c4064b08df0192c0dd4064b11b9019240dd612a60375841780dd61056037583d080dd60f3e0375862a80dd620a60375859d80dd6170a03928192c2064064b082f0192c2094064b045f0192c4e4c064b11410192c2e2c064b074b0192c12ac064b0b4d0192c4b14064b108b0192c0644064b03490192c22ec064b04ad058640b860f3602e183d080b86099e02e184a980b8612aa02e189ae80b86271a02e1841280b86100e02e1840c80b8611fa02e1840e80b86105e02e1842d80b86133602e1813f80b8615ca02e181b480b8607de02e1841880b8605c20325846080c96064a0375891580dd627b6037581ce80dd611ee037585bc80dd615c20375822a80dc2064b138d0192c133c064b079b0192c2094064b09530192c201c064b08190192c23f4064b081d0192c0fbc064b135d0192c2554064b082f0192c1e84064b085b0192c266c064b03690192c0b84064b08c10192c09fc064b0ae50192c4d54064b082b0192c1e7c064b08df0192c0c9406eb08f701bac105c06eb0ae101bac0dc406eb0c5501bac414c06eb0b3b01bac2e1423390371840c80dc6105e037183e580dc6104a037183e780dc616ba037185b080dc606a6037185c982d32064b08310192c1e84064b079f0192c504c064b045f0192c45f4064b122d0192c0f6c064b0b85080340b86056e02e1843880b86200e02e181ce80b8611ee02e181ed82afa04ff0369013fc0fbc04ff0807013fc1f6404ff0ed9013fc440c04ff02b7013fc21c404ff08f7013fc401c04ff039d013fc0f6c157d017f89c6805fe099e017f83cd805fe104a017f84a9805fe100e017f847e805fe103a017f81f7805fe0966017f8250805fe26aa017f84aa805fe26ba017f89b4805fe099a017f855e805fe09ba017f84bc805fe2696017f8811805fe1ac6017f8035805fe127e017f80a7805fe1276017f849b805fe1266017f89e4805fe02fe027f86a5809fe27ca027f823a809fe04be027f85ea809fe0ab2027f80c3809fe27a213ec80bfc24dc02ff093300bfc01ac02ff075100bfc47cc02ff001300bfc06ac02ff00fd00bfc020402ff00fb00bfc2cd402ff049f00bfc4e6c02ff049109f44034e099e00d383cd8034e104a00d384a98034e271a00d384038034e103200d3847e8034e103a00d382508034e26aa00d384aa8034e26ba00d380238034e1a2200d389b48034e105e00d384158034e147e00d385598034e151a00d383a48034e106200d389c18034e12b600d382668034e270200d385168034e16b200d3802e8034e02fe00d381f78034e16fa00d3815b8034e057600d3843b8034e166200d382528034e26a200d381d58034e1dae00d388678034e269600d388118034e0b1e00d382ac8034e0b4600d382cb8034e00d200d384ec8034e01a6101c80bfc011c02ff005d00bfc4e3402ff095300bfc201c02ff04cf00bfc206402ff08fd00bfc209402ff0a2d00bfc4d5402ff138100bfc11f402ff079b00bfc207402ff095500bfc4d7402ff0d1100bfc4da402ff082f00bfc20ac02ff0a3f00bfc2acc02ff0a8d00bfc365402ff083100bfc1e7c02ff07cb00bfc1f3c02ff121d00bfc05fc04ff02ab013fc233c04ff0b93013fc12ac04ff0479013fc09fc05c307f90170c122c05c303b10170c0c9405c304c90170c504c05c3045f0170c4e4c05c3139d0170c110c05c310610170c317405c313470170c1d2c05c30b5d0170c0cfc05c3033d0170c12e405c308790170c318405c30ad30170c2df405c304ad0170c267405c303750170c0dc405c310070170c11ec05c3037b0170c4b1405c302e10200c041c08030bf902bb40c9612a6032584aa80c9626ba032589c680c96008e0325802e80c9602fe032581d880c9605560325840380c96099e0325840c80c9611fa0325841880c96243a0325825b80c9626aa032589c080c960f360325841280c96103a0325825080c961a22032589b480c96105e0325841580c96147e0325855980c96151a032589c180c9612b60325826680c961a2a032581928100621da0401861381006269604018811810060ab2040182528100626a20401808b8100600d2040180b38100626a60401876b8100603da0fc881d8c0aac0763081901d8c201c0763110701d8c0d640763046901d8c4fdc2671032584aa80c96008e0325868880c96099e032584a980c9626aa032589c080c9606f60325823d80c96105e0325841280c9610560325851f80c9615660325868a80c9626ba032589c680c96151a0325840c80c9626d2032583cd80c96100e0325847e80c96103a032580bf80c9604fe0325824580c960ff2032583e580c960f9e0325815580c9617260325823c80c96119e0325825580c9610620325890e80c9600ba0325819280ec606b203b188cb80ec608d203b183a580ec601a203b1818d80ec61dae03b1896280ec6270e03b1868780ec6029a03b180c880ec622b603b189e8822ea064b034b0192c0c9405d5037b855e80dee128a037b84a080dee127a037b849c80dee126a037b803480dee00b6037b82ac80dee04e20ef68192c127c064b047b0192c20bc064b08250192c20ac064b0a3f0192c2acc064b0d150192c1d24064b031b0192c4d94064b0d0f0192c09c4064b058f0192c3e6c0b2d031b868880c6e030602e08175c430c05d70449086240b861a2202e183a580b86258a02e1808180b86032202e186bc80b8615620c08813fc233c04ff04ab013fc0aac04ff0d11013fc1d2404ff082f013fc209404ff082b013fc28fc04ff0ab3013fc201c04ff07d1013fc1e7c04ff07cb013fc1ff404ff1103013fc43bc04ff108f013fc309c04ff0e4d013fc11ec04ff049f013fc439404ff02e1013fc318404ff141f013fc0cbc04ff0339013fc345404ff0d0f013fc430c04ff005b013fc060c04ff074b013fc03ec04ff0103013fc064404ff0d79013fc2ac41811) (ReplayFast.packedGroup 3 0x325840380c9610320325847e80c9610620325890e80c960f360325841280c96103a0325841580c960f3e03258a0980c9608be0325822180c9618ba032581b980c9618c20325887780c960ff2032583ec80c9206e7042101b9c0cf416bd0325822180c9608be0325840c80c96105e0325841280c9603de032585ae80c96169a0325843c80c962116032581a482d7a02ff04cf00bfc1e6c02ff082500bfc254c02ff138d00bfc201c02ff081900bfc23f402ff081d00bfc4d5402ff095500bfc4d7402ff136900bfc1d2402ff0abd00bfc251402ff094100bfc24f402ff093900bfc24d402ff082f00bfc1f3402ff07a100bfc1f2c02ff085b00bfc0fbc02ff099b00bfc05fc064b03690192c09fc064b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x138301bac256c06eb0abd01bac251406eb094101bac24f406eb093901bac24d406eb079f01bac318406eb0ffd01bac43bc06eb07f901bac1f6406eb01ef01bac2d7406eb10c501bac2d3406eb04b901bac0fec06eb074b01bac4fac06eb108b01bac3b5c06eb11b901bac0a8406eb09c101bac4b1406eb0d0f01bac072406eb136101bac055c114d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82501bac20ac06eb0a3f01bac2acc06eb032501bac345406eb080701bac206406eb08fd01bac20c406eb121d01bac12dc06eb079b01bac207406eb0d1101bac2a3406eb) (ReplayFast.packedGroup 0 0x1bac20bc06eb))))))
def a3 : List (Nat × Nat) := [(105,0x1abc38a0fd066024c12204e), (191,0x7141fa0e7070033012609003c818409c030), (319,0x1ce0e006783281920c506082c015a0a9049824009c041), (368,0x38a0fd07383801a00cf066024c12004e), (373,0x4001fa0f407582b012603a), (397,0xd5e0e004982000fe07902e010407c03b018008003e00e), (402,0xff07e83e01cc0e006603141820b0054824c120041), (440,0x1fa0fa07a03b01c00cc060824c118041), (441,0x4001fe0fa07b03ac1820af), (442,0x1abc2000fd07d03e01cc0e006603141820b605802b81520930480200082030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f8418809fe243a027f899e84cea01df11070077c206401df08fd0077c20ac01df079f0077c216c01df09150077c03bc04ff10cf013fc4cec04ff1339013fc09cc04ff088b013fc221404ff03a501cc403be103200ef847e803be097a00ef89a8803be08d200ef88a1803be27b600ef849f803be082a00ef849d843f2014f08070053c2064014f08fd0053c20c4014f00a70077c487401df031b0077c12f401df04690077c450c01df11610077c24fc01df04dd0077c24ec01df009d0077c2a4c01df058f0077c1f641ff100a7840c8029e014e00ef8234803be07d600ef88b080dea014f00ef0053c201c014f08fd0053c1d24014f08310053c1f44014f07cb0053c3b5c014f10e30053c4334014f00a7013fc481404ff07d9013fc3f9404ff04d9013fc137404ff04bf013fc443404ff09b3013fc3d2c04ff0163013fc054404ff122b013fc0e7404ff01ed013fc12b4115500d380238034e12a600d389c68034e100e00d382678034e103200d3847e8034e26ba00d384aa8034e106200d384178034e0f4200d383cd8034e104a00d3840e8034e01a6027f8160809fe06e2027f890e809fe1336027f81f7809fe06f6027f8170809fe04fe03a981d48438a06f70abd01bdc137406f7009d01bdc025406f7058f01bdc347406f702b7076c40dc6099e037183cd80dc6104a037184a980dc6271a0371840380dc610320371847e80dc6103a037189ae80dc626aa037184aa80dc610b60371819280dc606360371823480dc607f6037188b080dc623b60371820a84f3a063710e3018dc4334063707d908d040b06099e02c184a980b0612aa02c189aa80b06008e02c1868880b0601a602c181d880b060f3602c1841280b06271a02c1840380b06103202c1847e80b06103a02c1825080b0626ba02c189b480b06105e02c1841580b06147e02c1855980b06151a02c183a480b06106202c189c180b0612b602c1855e80b060fa202c183e680b0602fe02c1890e80b06096e02c1819280b061a2a02c184cc80b06063602c183a580b06113e02c1806880b0601f602c180e480b0606e202c1826280b06111202c1844080b0610f602c1880d80b06072602c1876b80b06138202c181bd80b0606ea02c1853d80b0622be02c186eb80b06061a02c181a480b0605820401819c81006211612b681b8c20bc06e3082501b8c20ac06e30a3f01b8c2acc06e304cf01b8c254c06e3095501b8c4d5406e3135d01b8c4e3406e3004701b8c034c06e30a8d01b8c344406e3017f01b8c0c9406e30d1501b8c0c6c06e300d101b8c0ec406e3074901b8c4da406e3074b01b8c03ec06e301c901b8c064406e3080701b8c206406e308fd01b8c20c406e3121d01b8c12dc06e3079b01b8c207406e303710200c457c080303490200c0d2c080303390200c41a408030d0f0200c060c0803032f0200c3b5c080303fb0200c0fe408030b5d0200c2c74080307f9088140cbe105e032f841280cbe1056032f851f80cbe1566032f854680cbe1062032f89c180cbe12b6032f826680cbe1382032f81ba80cbe09b6032f82ab80cbe02ae13ec818dc201c06370819018dc23f406370831018dc4874063710c3018dc465c06370449018dc0d2c0637032f018d40ec6157a03b184a280ec6128203b1849e80ec6127203b1849a80ec6091203b18834846e20727046901c9c0fe41681037b811280dee03d6037b80e480dee1062037b890e80dee096e037b84e080dee06ea037b82d080dee13a6037b80e880dee186e0fe081bac290c06eb0de304eb40dc6105e0371841280dc610560371851f80dc615660371826780dc612a6037184aa80dc626aa037189ae80dc6271a0371802380dc601a60371854680dc61a22037180bf80dc6064a0371868a80dc6100e0371840c80dc611fa0371841880dc6243a0371825b80dc60f360371840e80dc626d2037183a480dc62706037184ad80dc6099a0371855e80dc6128a037184a080dc6127a0371849c80dc6126a0371846380dc60f420371818d80dc608d2037181a980dc606960371876b80dc620d2037188cb80dc61382037188dc80dc60e960371806880dc6258a037180e480dc606ea0371824680dc621de037183fc80dc60fb20371857280dc606e2037b825c80dee144e037b87a980dee114e037b80a683b9206eb01c901bac042c06eb039301bac43e406eb077901bac168406eb0de304eb40c6e064a031b840380c6e1032031b847e80c6e1062031b890e80c6e1a22031b89b480c6e06ea031b81bd80c6e091a031b818d80ec60fb211a0818dc20bc06370825018dc20ac06370a3f018dc2acc06370d15018dc206406371337018dc430c063700d1018dc1d2c06370d11018dc201c063708fd018dc2a3406370749018dc2af406370945018dc25040637093d018dc24e406370935018dc1e840637079b018dc2b940637031b01d8c0ec408030ad50200c12ac08030b4d0200c4fac0803108b0200c46e4080302a10200c4b1408030d0f0200c042c080301910200c060c0803117b0200c43e4080308bb0200c4584080305a10200c05340b4d03b1806880ec60e9603b1825b80ec61a2203b183a480ec6106203b189c180ec612b603b1841780ec6104a03b1841580ec6147e03b183e580ec60f9e03b1825c80ec6089e03b181fd80ec6174e03b1876b80ec6138203b181c980ec601f603b1803584d220727010b01c9c0724072710f901c9c229c0727014d02d040c6e105e031b841280c6e1056031b851f80c6e1566031b868a80c6e1032031b899b80c6e2186031b806880c6e1a22031b855e80c6e128a031b84a080c6e127a031b849c80c6e126a031b80f780c6e16ba031b825580c6e169a031b843c80c6e10fe031b89f580c6e2116031b88dc80c6e0692031b815080c6e191a031b868780c6e08f6031a81bdc201c06f7081901bdc23f406f7083101bdc487406f7079b01bdc209406f7081d01bdc20bc06f7079f01bdc43bc06f707f901bdc1f6406f701ef01bdc2d7406f70b4d01bdc21e406f7124301bdc0d242115) (ReplayFast.packedGroup 3 0x1a98403806a6103201a9847e806a620ca01a98251806a626d201a98266806a6269601a98811806a61ac601a982c7806a6022201a980cf806a602a201a980d480b0626fa02c1845380b06039608aa813fc254c04ff13ab013fc255404ff138d013fc201c04ff04cf013fc206404ff08fd013fc4d5404ff1065013fc434404ff1381013fc4ea404ff08bf013fc128c04ff135d013fc4da404ff0749013fc133404ff049f013fc0d2c04ff12c5013fc4ebc04ff134b013fc408c04ff015109d2403be07d610568053c201c014f08190053c23f4014f082f0053c2094014f082b0053c28fc014f0ab30053c2a34014f08310053c441c014f00a70077c419401df00ef013fc487404ff027f0160c0fac20ad))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1a98688806a601a601a98267806a612a601a984aa806a626ba01a989c6806a6117e01a98053806a601de01a9876b806a604fe01a98259806a6270201a98a08806a62752) (ReplayFast.packedGroup 0 0x1a989aa806a6105e01a98412806a6105601a9851f806a6156601a98546806a6008e))))
def a4 : List (Nat × Nat) := [(83,0xd5e0fd07c03341900c506082c01520930308138082031), (105,0xd5e1c507e833012604e), (119,0x3f41e20e70668304152091), (212,0x35787141fa0e7067024c12204e), (397,0x1fa0f007582f01600a90498240082031), (407,0xd5e1c50b805801f00e4066026012609004001fc0e206a0308178060020), (442,0xeac7030e285c010007f03881a009a030), (457,0x7e83c41dc0ec06483041600a9), (472,0xf807003141820930480184082021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4af0069c034401a7115f0069c22fc01a70ac50069c2a3401a707490069c4e3401a704cf0069c43fc01a700d3006dc32ac01b70353006dc458401b70ed7006dc4eec1cc500d389aa8034e12a600d384aa8034e008e00d384178034e104a00d384158034e147e00d385598034e1a2a00d380538034e095e00d380688034e22be00d383e58034e271a00d384038034e0fa200d384718034e189a00d389028034e117e00d385468034e158a00d383c88034e048600d383aa8034e282200d389de8034e1e9e00d3887d84b1201a313550068c20bc01a308250068c20ac01a30a3f0068c2acc01a30a8d0068c255401a300470068c2b1401a302430068c1d5401a307490068c254c01a304cf0068c0d2401a310e50068c41a401a313bd007d4029e093e00a7806884522008f09550023c4d54008f082f0023c2094008f082b0023c28fc008f0ab30023c2a34008f07490023c4e34008f135d0023c254c008f04cf0023c2af4008f00470053c3444014f00d30053c128c014f08bf0053c029c01b70125006dc0ec401b701a9006dc036c02a303a900a8c0dec02a30d1500a8c0dc402a3093700a8c24ec02a3093f00a8c420c02a30dd700a8c342402a3016300a8c0fac02a312c500a8c4b5402a3019100a8c4ef402a3015109df40fae12a603eb840c80fae098e03eb84aa80fae0e6a03eb83a980fae0ea203eb81f580fee02a603fb826b80fee27aa04d481f5c058c07d704cf01f5c4d5407d7095501f5c4d7407d7136901f5c1d2407d7095301f5c4e3407d7080701f5c3ab407d70c4501f5c067c07d713b908a140dc6099e037184a980dc612aa037189aa80dc607620371845f80dc626ba037189b480dc6271a0371840380dc60f3e037183cd80dc612660371854e80dc606e203eb89d980fae162a03eb807d80fae192603eb83a880fae0fb20d4a81d4c20bc0753082501d4c20ac07530a3f01d4c2acc0753004701d4c034c075301a901d4c036c075304cf01d4c254c0753095501d4c4d5407530d1101d4c0494075303b101d4c4d740753138d01d4c22fc075300a701d4c128c0753136901d4c201c0753081901d4c23f407530a8d01d4c133407530abd01d4c13740753097901d4c4d2c0753102301d4c054c0753093f01d4c04440753016301d4c24ec075303a901f5c345407d7139301f5c1d2c07d712c501f5c4b5407d7019109e840ea60e9203a9841880ea6270603a984ad80ea6105e03a9841280ea6105603a9851f80ea61a1203a9884f80ea625aa03a9839a8311201b7138d006dc4d5401b70955006dc254c01b70abd006dc127c01b700db01d4c25e40753093f01d4c24ec0753093701d4c24cc0753139b01d4c4e4c07530d1501d4c457c075300d702d14036e093e00db84a98036e271a00db84038036e099e00db840c8036e11fa00db89ae8036e26aa00db84aa8036e157a00db84a28036e128200db849e8036e106200db81bd8036e1a2a00db88af8036e01a200db806b8036e01b603a987fe80ea60af203a9886180ea6056e03a9891580ea604f6091681bdc254c06f7045f09d1406a601a601a98023806a612a601a989c6806a6100e01a98267806a6103201a9847e806a6105e01a98412806a6105601a9851f806a6156601a984aa806a6157a01a98418806a6243a01a980d480dee093e037b816080dee232e037b849d80dee01a2037b849f80dee1a2a037b84bc80dee08be13a280d4c254c0353095500d4c4e340353080700d4c133c0353081900d4c23f4035300d300d4c04940353037b00d4c20c40353121d00d4c4d540353004700d4c3444035303b100d4c4d74035308bf00d4c029c035304a300d4c4da40353082f00d4c20940353082b00d4c28fc03530ab300d4c2a340353138300d4c256c03530abd00d4c06a40753093701d4c24ec0753093f01d4c453407530dd701d4c25e407530fe101d4c058c0753019501d4c4b14075301eb01d4c2d3c075313b501d4c07341a29037b841880dee243a037b840c80dee0e96037b886180dee232e037b892080dee0692037b884584342035304cf00d4c254c0353095500d4c4d540353004700d4c34440353012500d4c0ec40353135d00d4c4e34035300d300d4c22fc035300a700d4c4da40353082f00d4c20940353082b00d4c28fc03530ab300d4c2a340353074900d4c24cc03530a9d00d4c06a406f7037101bdc4ef406f700fb01bdc41ec06f7074b01bdc1d4406f70a9701bdc430c06f70d4b01bdc0f4415310371826780dc626aa037184aa80dc626ba037189b480dc6271a037184a980dc627d60371865580dc6152e037181a980dc620f6037189d184eca0353012500d4c2a74035304b700d4c133c0353095300d4c25540353135500d4c011c03530d1100d4c0ec40353135d00d4c4e34035300d300d4c22fc035300a700d4c128c0353136900d4c20640353082f00d4c20940353082b00d4c28fc03530ab300d4c2a340353074900d4c13340353134b00d4c408c03530d6300d4c4f240353011100d4c0654035301a901b8c156406e313eb01b8c502c06e30cab01b8c2a5c06e3057b01b8c0d2406e3101f01b8c4e44232d01a980a9806a6262201a98003806a6030e01a989e883f0a024b04cf0092c254c024b09550092c4d54024b135d0092c4e34024b00470092c3444024b00d30092c22fc024b00a70092c128c024b13690092c201c024b08190092c23f4024b082f0092c2094024b082b0092c28fc024b0ab30092c2a34024b07490092c1334024b0abd0092c20c4024b13810092c4eac024b10650092c4ea4024b14110092c4344024b027f0092c25e4024b10230092c1564024b056b0092c06a4024b093f0092c4874024b093b0092c0b04024b12c50092c03fc024b01910092c338c024b012501b8c4f4425a902c1849b80b06126602c1824f80b0627361196813fc254c04ff13ab013fc255404ff138d013fc201c04ff04cf013fc206404ff08fd013fc4d5404ff1065013fc434404ff1381013fc4ea404ff13af013fc4ef404ff045f013fc4eb401f5) (ReplayFast.packedGroup 3 0x243006dc1d5401b70229006dc085401b70f55006dc39e401b70d09006dc168401b701d106594034e095e00d384a98034e12aa00d380238034e105e00d384128034e105600d3851f8034e156600d3868a8034e014e00d389aa8034e151a00d385628034e0f2200d381218034e0eaa00d383a48034e270600d389c68034e100e00d382678034e099a00d383e88034e0f9600d384718034e189a00d389028034e01a200d388a48034e22be00d380fa8034e01a600db80f58036e042a00db89628036e1e8a00db88718036e21f600db861a8036e21c200db85588036e26f611608069c4d5401a709530069c255401a700470069c20bc01a708250069c20ac01a70a3f0069c2acc01a70d150069c029c01a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47008bc2b14022f0791008bc2554022f0243008bc254c022f04cf008bc1334022f1149008bc457c022f00db008bc0494022f05a1008bc29c4022f011700a8c39e402a3017500a8c053c02a30d0900a8c0844117501258257804960f2201258121804960e92012587a88049625ca012580e8804961562012586848049602d61334806dc1e4401b7) (ReplayFast.packedGroup 1 0x22f082f008bc2094022f082b008bc28fc022f0ab3008bc3454022f1355008bc2a34022f))))
def a5 : List (Nat × Nat) := [(35,0x6af0e283f412604e), (83,0x3f81f80c104981fc08203f), (104,0xd5e1c5070033c19a0bf049813807c020), (105,0xd5e1c507f033c19a093048018409c020), (109,0x1abc2f20cc05b024c0fe07d03c818408203b), (139,0xd5e1c507f033017c093048018409c020), (146,0xd5e17804981fc0fa0790308104076037), (319,0x7141fa0e006783341260910400138070030), (352,0x31a03f41d60bc054824c08203f), (445,0xe283fc1fa0e0067833412604e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1841280346105600d1851f803461b2a00d189aa80346099e00d1841880346117e00d1847180346074600d189168034611ce00d181c280346202e00d181ce8034610b600d184398034611d600d1856980346066a0c508028c011c00a3138d0028c4d5400a309550028c254c00a304cf0028c034400a314070028c344400a301170028c346c00a3016f0028c23cc00a30d0f0028c429c00a300570028c014409a9016f84a9805be12aa016f89aa805be099e016f8023805be01a2016f8a03805be1a22016f88d1805be157a016f89c6805be022e016f868d805be2812016f8499805be126e016f849d805be1bae016f849f805be128a016f84a0805be127a016f849c805be0f96016f8403805be0fa2016f8412805be11c6016f8626805be240a016f84c3805be0912016f8417805be1056016f851f805be1566016f868a805be151a016f8562805be0486016f89ae805be099a016f8844805be20be016f8857805be1312016f8861805be068e016f81a5805be20121142808bc468c022f0abd008bc25b4022f093f008bc24ec022f0937008bc24cc022f1409008bc4fac022f0121008bc4dc4022f0ad9008bc015426bd00d184a98034612aa00d1802380346105e00d1841280346105600d1851f80346156600d1868a80346014e00d189aa80346151a00d1856280346048600d183aa803460e9200d189c680346100e00d18267803460fa200d183e58034601a2011786888045e23460117808b805be02de017588a4805d622be017582d0805d602ea0183807d8060e030601a98470806a610ca01a9847e806a6240a01a981a7806a622c213f480c1c468c03070abd00c1c25b40307093f00c1c24ec0307093700c1c201c0307083100c1c1f44030707cb00c1c209403070c4d00c1c4814030710fd00c1c43a40307122b09c5405d603a201758395805d603ea017583c8805d60486017583aa805d60e9201758266805d6021601758086805d603d601758112805d6015e01758689805d61a0601758659805d61866017583b783b8a02df082f00b7c209402df082b00b7c28fc02df0ab300b7c345402df00a700b7c2a3402df0ac500b7c1e4402df024300b7c1d5402df074900b7c20c402df138300b7c256c02df080700b7c0d1c02df034b00b7c439402df08fd00b7c463c02df116100b7c03ec02df07d900b7c3b5c02df01c900b7c07ac02df020f00b7c163402df0f6500b7c454402df09c100b7c304c02df0be100b7c085c14bd011784a98045e12aa011780238045e105e011784128045e10560117851f8045e15660117868a8045e014e011789aa8045e151a011785628045e0f22011781218045e0eaa011783a48045e1062011789c18045e12b6011789c68045e099e011782668045e11c60117808b805be0696016f8872805be22c2016f807d805be1dae016f80f5805be041e016f87b2805be1382016f85fb805be14be016f88ea805be0ebe016f80e6805be1dc6016f80f984b3a022f00d1008bc3444022f0047008bc4d54022f0955008bc254c022f1149008bc457c022f011700b7c05bc02eb017500c1c343c030703d708cc405d6105e01758412805d610560175851f805d615660175868a805d6008e01758562805d603ea017583e5805d612a6017589c6805d6100e017583e8805d626aa01758471805d6189a01758902805d61a360175845f805d612aa01758053805d6151a017583a4805d601a60175867c805d60952017587e2805d603a20175887b805d621f601758538805d60aca017582c4805d600f60fa880b7c20bc02df082500b7c20ac02df0a3f00b7c2acc02df0d1500b7c011c02df0ac500b7c254c02df114900b7c07d402df0d1b00b7c22fc02df135500b7c2a3402df095500b7c090c02df04cf00b7c133402df04ad00b7c466402df0d0f00b7c428402df011100b7c2b0c0ad1011784178045e104a011784158045e147e011785598045e1a2a011780238045e158a011784a98045e2292011780fa8045e26aa011788af8045e01a2011786888045e1a360117845f8045e12aa011780538045e151a011781218045e271a011782678045e099a011788538045e15b2011786878045e01a6011788508045e022201178561815a201a707910069c1d2401a7082f0069c034c022f01d1008bc3df4022f1335008bc3f14022f0569008bc1554022f016f008bc350c155100d380fa8034e0f2200d381218034e0e9200d382b28034e0aa200d382cf8034e0e2600d385618034e02d200d387458034e1f8a00d380e783b8a01a309530068c255401a300470068c20bc01a308250068c20ac01a30a3f0068c2acc01a30d150068c029c01a30ac50068c4d5401a30a8d0068c1d2401a304cf0068c133401a304af0068c034c01a313a70068c4e0401a301170068c22fc01a300d100bac504402eb114900bac457c02eb115b00bac343c02eb018300bac3f1402eb01d100bac159402eb055100bac33840b3d011782678045e12a6011789aa8045e095e011780698045e2702011780238045e274e011784178045e104a011784158045e147e011785598045e1a2a011784aa8045e158a011783aa8045e151a011789c68045e26ba0117808b805d62292017588af805d622b6017580fa805d61a1e017580c1805d602a20175806d8049202a305a100a8c154402a30175075a4045e100e011783d08045e0f36011784128045e068e011781a48045e11fa011788c78045e103a011785168045e0fb2011781d58045e15d20b228069c12bc01a709530069c255401a700470069c20bc01a708250069c20ac01a70a3f0069c2acc01a70d150069c029c01a713550069c2a3401a70ac50069c1e4401a702430069c1d5401a707490069c20c401a713830069c256c01a7138d0069c201c01a704cf0069c133401a700d3008bc045c02a3034700a8c0d2402a3034b00a8c439402a308fd00a8c41a402a3116100a8c03ec02a30ed700a8c064402a301c900a8c07ac02a3020f00a8c3d9402a3032f00a8c270402a30d0900a8c1d7c17ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x117842b8045e10be011784338045e11fa0117862e8045e1fee011784068045e068e011782128045e18a20b5e8068c254c01a300510068c504c01a300470068c4e3401a308070068c4d7401a313550068c255401a304cf0068c20ac01a304650068c0f5401a300d1008bc045c02df016f00bac215402eb085f00bac219c02eb0c5d00bac3fdc02eb04250586405be07aa016f8417805be0f36016f8412805be103a016f81d3805be1fd2016f81b7845f2022f08cb008bc0f54022f0465008bc504c022f0807008bc20bc022f0825008bc0d1c022f0349008bc0cf4022f08fd008bc5064022f117f008bc2d2c022f047d00904034600a200d181ea8034612a600d1823280346099200d1802380346105e) (ReplayFast.packedGroup 2 0xb7c504c02df0ab300b7c2a3402df024300b7c1d5402df074900b7c20c402df082b00b7c487402df0c5d00b7c12dc02df11b700b7c0dcc02df09c100b7c227c02df119100b7c131402df00fb00b7c07ac02df020f0a014045e2826011784038045e105e011784158045e10aa))))
def a6 : List (Nat × Nat) := [(40,0xd5e1c507f033c12604e), (104,0xd5e1c5070833c12604e), (105,0x1abc1900b604e026012607f03e81e40bc04101f00ec04001f), (139,0x8003fc1f80f8072833c18a0c105802a4126041), (168,0xcc05b026012607f03e81e80f206102f00f006c020), (183,0x1d58e0610007f83e01cc0e407003301820be057827812607d0388104060020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17900d4c06a403e7055900f9c2adc03e7140b00f9c429c03e7009d00f9c003c03e7099d00f9c15ec03e7129f00f9c237403e700fb00f9c4a4403e7010100f9c3d74030501a989aa806a612aa01a98267806a6008e01a984a9806a6280e01a98028806a60f9601a989c6806a6100e01a983e8806a6104a01a989a0806a6189a01a98902806a60b1e01a98417806a6105601a9851f806a6156601a98546806a6158a01a98121806a6099a01a98389806a619c201a988ee8408a02df016f00d4c34440353005100d4c1f2c0353095300d4c4e340353080700d4c1f440353082500d4c011c0353135500d4c4d0403530c4d00d4c48140353058f00d4c20bc0353082b00d4c28fc03530ab300d4c2a3403530ac500d4c1e440353095500d4c090c0353074900d4c4d74035304cf00d4c13340353035900d4c41a403530a8900d4c46bc0353049f00d4c15640353056b00d4c472c035311cd0811405be26aa016f84aa805be099e016f8023805be12a6016f8688805be280e016f8028805be0f96016f89c6805be100e016f83e8805be104a016f89a0805be189a016f8902805be0b1e016f8417805be1056016f851f805be1566016f8546805be158a016f8121805be099a016f840b805be069a016f82b5805be20d2016f82ac805be0e26016f8670805be23ba1022808bc4d54022f0955008bc133c022f0047008bc254c022f0d11008bc501c022f0abd008bc0144022f0979008bc24fc022f093b008bc24dc022f0933008bc1f2c022f138d008bc201c022f07d1008bc2094022f1341008bc3134022f1205008bc163c022f082f008bc20ac022f0a3f008bc2acc022f0a8d008bc2b14022f0791008bc090c022f0749008bc1334022f009f008bc045c02df080d00b7c205c02df034d00b7c430c02df056b00b7c41a402df139b00b7c4e5c02df055900b7c472c2045011784a98045e12aa011789aa8045e105e011784128045e10560117851f8045e1566011785468045e008e011785628045e00a2011789a08045e099e011786888045e280e011783e58045e271a011784038045e0fa2011786268045e240a011782c78045e013e0117808b805be0362016f8068805be2826016f89a5805be12e6016f83c8805be0486016f83aa805be1062016f89c1805be12b6016f89ae805be231e016f8245805be06b2016f80b7806a6218601a9889d806a627d201a98759806a6092201a981048300202df005100b7c1f2c02df095300b7c4e3402df080700b7c1f4402df082500b7c011c02df135500b7c4d0402df0c4d00b7c481402df058f00b7c255402df009f00b7c133c02df0d1100b7c501c02df0abd00b7c25e402df093f00b7c24ec02df093700b7c24cc02df082f00b7c20ac02df0a3f00b7c2acc02df0a8d00b7c2b1402df024300b7c1d5402df074900b7c05bc0353139b00d4c121c0353140b00d4c0a84035300fb00d4c2ab40353055900d4c4d340ad501178a098045e066a0117819f8045e02de10c28068c132401a300510068c1f2c01a309530068c4e3401a308070068c1f4401a308250068c011c01a313550068c4d0401a30c4d0068c481401a3058f0068c20bc01a3082b0068c28fc01a30ab30068c2a3401a309550068c2b1401a302430068c1d2401a313830068c133c01a304cd0068c20c401a304650068c0d3c01a303530068c26dc01a30d110068c41a401a30a890068c501c01a305590068c15ac01a307130068c4e5c01a311dd081140146008e0051841780146104a0051841580146147e00518559801462706005184a980146271a005184038014626ba005189aa8014612aa00518267801461062005183e8801460f960051802880346099200d180688045e022e01a9845f806a611c601a989d1806a6189a01a981a7806a606a601a984db806a608c601a98902806a6138601a989cc84e52022f0d11008bc501c022f1413008bc1324022f082f008bc2094022f082b008bc28fc022f0ab3008bc2b14022f0a8d008bc4e0c022f0807008bc20c4022f079b008bc045c0353034500d4c0d3c0353035300d4c26dc0353046300d4c23f40353118f00d4c42bc0353081d00d4c1f640353017500d4c05bc035310e90867405d6106201758916805d626b20175889d805d6236e01758228805d62216121c80b7c344402df079100b7c090c02df075500b7c1d2402df083100b7c4e0c02df095b00b7c20bc02df082500b7c20ac02df0a3f00b7c464402df00fb00b7c07ac02df020f00b7c3d1402df0cd300b7c2ac402df09c108894045e1a2201178a038045e105e011784128045e10560117851f8045e1566011785468045e158a011783c88045e0486011783aa8045e0e92011784188045e2706011784ad8045e22c20117876b8045e022e016f80b7805d6093e01758872805d6066a0175807d805d62186017580f5805d6041e017587a2805d619a601758558805d61382111280b7c1f2c02df080700b7c1f4402df082500b7c045c02df0c4d00b7c481402df083100b7c48b402df116100b7c3b5c02df0d1100b7c501c02df141300b7c20bc02df082b00b7c28fc02df0ab300b7c2a3402df0ac500b7c1e4402df024300b7c1d5402df074900b7c4e0c02df095b00b7c2af402df094500b7c250402df093d00b7c05bc02eb10cf00bac060c02eb111900bac03ec02eb017500d4c07ac0353020f00d4c12dc03530f4500d4c270403530ab105fb405d6113e01758417805d602ea01a98628806a607b60b0a80c1c430c0307080d09ac405d6282601758417805d6104a01758415805d6147e01758559805d6158a01758121805d60eaa017583a4805d6113e017588c8805d618a20175807d805d616be017582608501202df07cb00b7c201c02df07d100b7c209402df011700b7c313402df120500b7c20c402df122d00b7c1e6c02df081d00b7c458402df0ab300b7c2b1402df07a100b7c43a402df08d300b7c05bc02eb03ef00bac0adc02eb10ef00bac2df402eb090100bac1fc402eb025f00bac2b9402eb035900bac291c161d) (ReplayFast.packedGroup 3 0x11785598045e151a011785628045e0f22011784aa8045e0486011783aa8045e26ba011786888045e022e016f876b805be11d2016f80b7806a6069201a980d4807ce204201f382b5807ce26d601f3804e807ce054201f384ce807ce253e01f38586807ce098213fc80d4c254c0353095500d4c03440353016f00d4c0d240353135500d4c133c0353004700d4c34440353140700d4c504c03530abd00d4c01440353097900d4c24fc0353093b00d4c24dc0353093300d4c1f2c0353138d00d4c201c035307d100d4c20940353134100d4c31340353120500d4c163c0353082f00d4c20ac03530a3f00d4c2acc03530a8d00d4c2b140353024300d4c1d540353074900d4c20c4035307a100d4c1e7c0353))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x117849b8045e1266011783e58045e271a011784038045e0fa2011784128045e008e011789aa8045e2682011786268045e240a011782c78045e105e011784158045e147e) (ReplayFast.packedGroup 0 0xd180688045e12a601178a098045e157a011780288045e12f20117849f8045e1276))))
def a7 : List (Nat × Nat) := [(40,0x6af0e2833c12604e), (104,0xd5e1c507f838012604e), (186,0x4041fe0e4067832417c0bc05602a412603a), (193,0x1820be05702b012603a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab869e806ae21ea01ab87a3806ae19be01ab80d580d160e620345839b80d16218e0345838084602066b04cf019ac254c066b0955019ac4d54066b0047019ac250c066b093f019ac24ec066b0937019ac24cc066b012f019ac4d74066b1369019ac1d44066b0749019ac351c066b138d019ac201c066b1413019ac34f4066b0133019ac04b4066b00fd019ac03fc066b01eb019ac4ed4066b0d4d019ac07cc066b126d019ac0cbc066b0a9f019ac059c066b0f47019ac337c066b0731019ac1cec066b0475019ac4604066b0bf7019ac1234066b04b505be40cbe008e032f84a180cbe127e032f849d80cbe126e032f849980cbe271a032f84a980cbe27d6032f885380cbe002e0a96808bc133c022f0953008bc2554022f1355008bc011c022f0943008bc24fc022f093b008bc24dc022f0933008bc04bc022f0d4b008bc1d44022f0749008bc351c022f138d008bc045c065f14130197c34f4065f01330197c04b4065f00fd0197c03fc065f010b0197c07ac065f13b50197c3534065f01f30197c49b4065f032f019ac2a7c066b13eb019ac429c066b0017054b40cbe02ce0ff480f9c1f3403e707cf00f9c0cfc03e70c2100f9c456c03e7047b00f9c47cc15390133894f804ce11a61002808bc133c022f0953008bc2554022f1355008bc011c022f0943008bc24fc022f093b008bc24dc022f0933008bc04bc022f0d47008bc4514022f138d008bc4d74022f0831008bc045c0267049f0099c4e6c026700d10099c457c026710c30099c5054026701830099c4a7c026704490099c48ac0267027b0099c4874026702b7048b404be00d6012f80348455a022f0047008bc250c022f093f008bc24ec022f0937008bc352c022f01170097c133c025f13550097c2554025f135d0097c4da4025f07510097c1d24025f09330097c351c025f09530097c1334025f012d0097c03fc025f01070097c0644025f01850097c07cc025f0a9d0097c455c025f027f0097c059c025f13fd0097c3534025f073b0097c1ce4025f10770097c431c025f01330097c04bc180d01f384a9807ce008e01f384a1807ce127e01f3849d807ce126e01f386a5807ce022e01f384aa807ce0ea201f38096807ce030a01f3840c807ce021601f3807f807ce020201f383a4807ce126601f386a3807ce26aa01f38415807ce08fa01f389d9807ce1a9a01f380bf807ce002601f384cc807ce035201f3854b807ce27d601f38845807ce054201f3854f807ce069201f38687807ce02ce01f388af807ce1fea115c80d4c011c0353094300d4c24fc0353093b00d4c24dc0353093300d4c4d540353095500d4c254c035304cf00d4c005c03530db900d4c343c0353071300d4c502c153d0185807e806160202018580238061612860185849f8061612760185849b806161a9601858499806161a8e018584a980616099a018583d0806160f36018582c380616246a018584968061602de0185823e806162766018586a68061615ca018588f9806160026018580a780616278a018585e1806160ae2018586858061602ee018583868424202df010100b7c255402df075100b7c011c02df094300b7c24fc02df093b00b7c24dc02df093300b7c351c02df135500b7c254c02df04cf00b7c2a7402df115700b7c408402df138100b7c1c4c02df13bd00b7c353402df001506dc4045e099e011789aa8045e12aa011789ae8045e26d2011783a88045e008e011784a18045e127e0117849d8045e126e011784998045e271a011784a98045e098e011783c88045e280e011780688045e025a011789fe8045e00a211568068c24dc01a309330068c127c01a3139b08a44014626aa005184aa80146099e005184a980146098e00518a038014626ba005189b480146008e005186a380146020e00518107801462766005187dc83532008f09530023c4e34008f08070023c4d54008f09550023c133c008f04cd0023c2af4008f08310023c20bc008f082b0023c1f44008f07cb0023c11fc008f08250023c28fc008f13830023c2acc008f0ed10023c256c008f0a8d0023c1d24008f00470028c2b1400a307550028c090c00a307910028c014401a313410068c25e401a3134b0068c313401a3093f0068c481401a3093b0068c24dc01a309330068c0344022f0d15008bc029c022f109f008bc045c02df0d1100b7c501c02df016f00c2c03ec030b13fd00c2c03f4030b01eb00c2c083c030b022500c2c455c030b13c700c2c340c030b0f1b00c2c06142145016f855e805be12f2016f849f805be1276016f849b805be1266016f82c7805be220e016f887e805be013a016f88a4805be153a016f8810805be1cce137e808bc4e34022f082f008bc2094022f082b008bc28fc022f1355008bc2acc022f0a8d008bc2af4022f0051008bc25e4022f093f008bc24ec022f134b008bc4d04022f0831008bc4e0c022f095b008bc0344022f0d15008bc427c022f0953008bc2554022f0047008bc029c022f0937008bc24cc022f07cb008bc201c022f07d1008bc3134022f1205008bc2b14022f0791008bc090c022f0755008bc1d24022f04cf008bc12bc022f11a3008bc4e14022f0d2f008bc3334022f0d1b008bc07ac022f1409008bc03ec022f10fd008bc4ce4022f125109c540346105e00d1841280346105600d1851f803461da200d1855e8034600a200d184bc80346127e00d1849d80346126e00d1849980346246a00d18496803460f9600d184a980346271a00d18403803460fa200d180238034626aa00d189a080346189a00d18902803460b1e00d1855980346151a00d184aa80346158a00d18121803460eaa00d183a480346099e00d1826680346282600d180688045e095e011788d18045e1196011789c28045e1a5e011782bd8045e253e0117808a8045e1a36011782b58045e28120117808b805be01f6016f88e6805be01fa016f82ac805be214e016f826e805be215a02ac808bc2af4022f0979008bc24fc022f093b008bc24dc022f0831008bc43f4022f1339008bc494c2715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x167000ec0084003b012d000ec03fc003b0107000ec0424003b13bd000ec00741a99002180238008612860021849f800861276002189aa8008612aa002184a980086093e002188af84a7a003b0047000ec250c003b093f000ec24ec003b0937000ec24cc003b032f000ec2a7c003b04c1000ec1e2c003b0955000ec352c003b0751000ec3594003b1145000ec254c003b138d000ec201c003b1355000ec1334003b0831000ec1f44003b07cd000ec11fc003b01ab000ec29ec003b115f000ec4564003b030d000ec2774003b02b5000ec45e4003b10c3000ec1234003b04b7000ec416c003b1047000ec22d4003b0a7f000ec0084003b001d01a2c1e041d1101ab83a8806ae0e9201ab849b806ae1266) (ReplayFast.packedGroup 2 0x6ae26aa01ab84a9806ae0672115e800ec011c003b0943000ec24fc003b093b000ec24dc003b0d4b000ec0cd4003b0117000ec133c003b0953000ec2554003b1355000ec24cc003b012f000ec4d74003b1369000ec1d44003b0d47000ec343c003b032f000ec2a7c003b))))
def a8 : List (Nat × Nat) := [(14,0x1c507002b013c09303c818409c030), (16,0x38a0fe04f024c09c03f), (35,0x357871412604e), (40,0x7142820fe070024c0fa06102700c005a011), (104,0x31a03f81f80c1054824c08203f), (139,0x1c507002b012607903b018409c030), (151,0x5d007c038018a0c10498184082021), (153,0x18d01fe0cf05b024c08203f), (183,0x38a14107e038012606102700b4040010), (194,0xe285041fc0fc07002b012607c0308138060020), (212,0x1c508e03f81c0093048018409c04d01e008003a00c), (213,0x38a0fe05b827c12604e), (249,0x2e804401fe0cf060827c12606102680c005a020), (407,0x1c504c824c09c01f), (410,0x1c507f8380126079030813806002d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135d006bc255401af04cf006bc1e6c01af037b006bc017401af081d006bc0c9401af1103017040076008e001d84a180076127e001d849d80076126e001d8499800761262001d86a380076228a001d89c68007626ba001d89aa8007612aa001d84a980076099e001d841580076104a001d8417800761abe001d8463800761a96001d83a880076003a00d784bf8035e156600d780868035e01ae010b8a098042e0266010b80968042e0202010b81078042e022e010b877a8042e02160131840b804c6103201318794804c6158a0131846b8473a022f1355008bc254c022f04cf008bc231c022f140b008bc0cbc2501010b82678042e0f36010b84128042e008e010b88a28042e12a6010b84aa8042e26aa010b89ae8042e271a010b86a38042e1286010b849f8042e1276010b849b8042e1266010b800e8042e021a010b806b8042e1a96010b83a88042e2826010b80998042e025a010b80f58042e276a010b840e8042e1a9a010b81078042e0216011780838045e1a7a011784188045e245a011782de8045e12b6011784158045e105e011786af8045e12fe011783a48045e22d6011786a28045e1aca011784038045e022e013181a9804c60692013189b9804c6049a013180d9804c60262027182e0809c627260271844f809c604e20335826080cd603a6033585af80cd613a20335826280cd600f60ea08138c011c04e309430138c24fc04e3093b0138c34f404e3072b0138c255404e307510138c24dc04e309330138c254c04e3138d0138c201c04e3135d0138c133c04e304cd0138c465404e30d010138c123404e310c70138c122c21dd015f83958057e0216015f83a48057e2382015f80af809c6146a027180ea809c6005e0cb68098c20bc0263082b0098c39a4026311d30098c34cc12f5011784aa8045e008e011784a18045e127e0117849d8045e126e011786a58045e0ea2011782678045e12a6011789aa8045e26ba011789c68045e228a011786a38045e12660117800e8045e021a0117806b8045e2826011780998045e025a011781078045e0212011780808045e1a7a011782c18045e246a011784968045e1056011784128045e105e011786af8045e12fe011785598045e12620117881d8045e1aca011784038045e118e0117808b804c6158a0131846b804c61512013188e783ca2022f0831008bc16f4022f095b008bc20ac022f0825008bc20bc022f0d5f008bc25fc022f08c7008bc117c022f1393008bc4184022f1373008bc0cfc022f033d008bc4a04022f0599008bc42a422e9010d846380436105e010d83e5804360f36010d8412804360f9e010d8244804362812010d883480436102e010d882c804362116010d86ff804361dea010d840e8043621da010d813884d6a01af001d006bc035c021b09550086c011c021b09430086c24fc021b093b0086c24dc021b0d4b0086c1d44021b13550086c254c021b012d0086c045c021b115f00864045e12aa011780238045e12860117849f8045e12760117849b8045e1a96011783a88045e003a0117806b8045e025a011781128045e0392011780838045e271a011784158045e104a011784178045e1abe011784bf8045e1aca011788a28045e1062011782de8045e12b6011782e18045e213e011782678045e26aa011789ae8045e26f2011783a48045e1a8e011784a98045e100e011782668045e068e011781a48045e0696011788348045e26e6011789de8045e1bc6011786a68045e182a011784eb8045e03660117880e8045e1382011780988045e0f0e0b348086c011c021b09430086c24fc021b093b0086c34f4021b01eb0086c0434022f010b008bc041c022f001d008bc035c022f138d008bc20ac022f0825008bc20bc022f0d5f008bc25fc022f0d65008bc4514022f0831008bc16f4022f095b008bc170c022f109f008bc133c022f1355008bc2554022f135d008bc4de4022f0937008bc24cc022f0583008bc48d4022f092d008bc352c022f0751008bc1d24022f103b008bc254c022f07a1008bc1e7c022f079b008bc045c066b121d019ac3f84066b0185019ac227c066b072b019ac43e4066b0d01019ac1dfc066b0965019ac2fd4066b12e7019ac01e4066b073905ff406162186018588a480616101a1196808bc011c022f0943008bc24fc022f093b008bc34f4022f082b008bc4d54022f0c6b008bc042c022f0831008bc16f4022f095b008bc4514022f0d65008bc2094022f082f008bc357c022f097f008bc25cc022f0d47008bc4e34022f0955008bc254c022f04cf008bc231c022f079b008bc216c022f0967008bc045c030b128100c2c0cbc030b0ef500c2c4ef4030b002b00c2c2074030b0f5700c2c060c030b122b08854045e0392011782e18045e099e011789aa8045e12aa011789ae8045e26f2011780238045e12860117849f8045e12760117849b8045e1266011786a38045e12a6011789c68045e100e01178a058045e22b6011788578045e277a0117854e8045e069a011781a98045e1a9a011786e484dca01af05c3006bc4d5401af0955006bc254c01af049f006bc035c022f115f02d24007612aa001d8023800761286001d849f800761276001d849b800761a96001d83a8800761266001d86a3800761aca001d88a280076271a001d89ae8007626aa001d84a980076099e001d841880076025e001d808b80076066a001d800e8061603560185887a80616096e0185890e80616030a0339896280ce627360339880180ce621860339891580ce6056e0339813d8245a030b004700c2c4514030b083100c2c3594030b094300c2c24fc030b093b00c2c24dc030b0d4b00c2c0cd4030b011700c2c0074030b01ab00c2c43d4030b04b700c2c4874030b082b00c2c4d54030b082500c2c254c030b04cf00c2c502c030b0b5900c2c2554030b093300c2c04bc030b135d00c2c4da4030b0d4700c2c4e34030b079b00c2c083c030b13bd00c2c3534030b081d00c2c4b1c030b0185019cc05fc067303ef019cc0da406730a2d019cc0eac1661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9550086c4d74021b13790086c1f2c021b09530086c201c021b07d10086c4814021b0c4d0086c12fc021b07490086c24dc021b09330086c24c4021b0d470086c1e6c021b081d0086c34e4021b0a850086c09fc021b13d50086c3334021b0a9d0086c3ca4021b01db08174042e104a010b80238042e228a010b89aa8042e0f96010b84a98042e271a010b84038042e0fa2010b89028042e189a010b83ec8042e102a010b86a38042e26ba010b82678042e1062010b83cf8042e117e010b88818042e21de010b802e8042e05c2010b890e8042e23420c60806bc209401af0047006bc451401af1355006bc1f2c01af0953006bc4e3401af0807006bc1f4401af1205006bc313401af07d9006bc351c01af) (ReplayFast.packedGroup 2 0x21b138d0086c20ac021b08250086c20bc021b0d5f0086c25fc021b00470086c250c021b093f0086c24ec021b0d650086c4514021b08310086c16f4021b095b0086c0074021b00d70086c170c021b109f0086c231c021b01170086c3bd4021b04cf0086c4d54021b))))
def a9 : List (Nat × Nat) := [(14,0x7141c00ac04981e409c030), (107,0x38a0ff07002b412604e), (133,0x7141c00c905b02b412604e), (134,0xe2838019009303c818009c030), (175,0x38a14105b01e40ae04101f00ec06e019), (194,0x1fc0eb06082f812603a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8150010c4814004307d90010c035c0043010b0010c3134004311a10010c20740043121d0010c3f940043110d0010c26cc11ed001d8023800761286001d849f800761276001d849b800761266001d86a380076228a001d89aa8007612aa001d84a980076099e001d83cd80076104a001d800e800860b7e002180978008600a20021840e80086022e002180108043603d6010d89da84eca004301170010c2554004313550010c00740043010d0010c1644004307510010c133c004309530010c011c004309430010c24fc0043093b0010c24dc004309330010c16fc0043012f0010c4d74004313690010c351c0043138d0010c04c4004313b10010c1724004300fb0010c29a400430c3f0010c008402df10c1069d404c62826013188d4804c6026600fa808bc20ac022f0825008bc4d54022f0051008bc2d54022f04cf008bc1e6c022f0047008bc4514022f081d008bc2554022f001d008bc0434022f0591008bc1d44022f0953008bc250c022f093f008bc24ec022f0937008bc24cc022f05bf008bc04bc022f135d008bc4da4022f0d47008bc137c022f139f008bc4e04022f13af008bc4ef4022f034b008bc03ec022f115b008bc4eb4022f1413094f4014612aa005189aa80146003a00518086801460b22005183a880146008e005184a180146127e0051849d80146126e00518499801460b0a0051891a80146125a005182678014612a6005182df80146025e005189ae8014626d200518546801461566005184128014622d6005186a2801461a8e0051881d80146228a0051826680146105600518417801461abe005186e28014610620051825080146117e005186ea8014600a201178a098045e245a011780998045e2352011782d48045e01f60117807e8045e0206011780c88045e03e6011782bf8045e065e011788128045e0aba0117879e8045e27da011788568045e094a011780a68045e02de011789ed8481a00a300470028c128400a30dd50028c4d5400a3001d0028c043400a305910028c133c00a309550028c4d7400a305bf0028c4da400a308310028c20ac00a308250028c20bc00a30d5f0028c371400a305c70028c257400a309430028c24fc00a3093b0028c24dc00a309330028c4e3400a309530028c4ec400a301310028c137c00a301170028c205c00a308190028c2a5c00a309610028c034400a30051083d404c626aa0131800e804c60b92013189d8804c6008e01318250804c61baa0131845f804c612aa01318086804c60b22013183a8804c6099e013184a9804c612860131849f804c612760131849b804c61266013182df804c6025e013189ae804c626d201318546804c60b8e013186a3804c62076013186b2804c6228a013189c6804c6100e01318415804c6104a01318417804c61abe0131823f804c608fa013189d6804c622ae0131807d804c6020201318084804c6025a0131869d804c61c6a0131800a804c6156a01318876804c608f601318767804c623fe013188ac834f2002b00150098c1c4c1b71012d81d5804b6104a012d8516804b60f42012d83cd804b604e6012d89ef804b615d20b48808bc4d54022f001d008bc1724022f13b1008bc2554022f010d008bc1644022f0751008bc011c022f0943008bc24fc022f093b008bc24dc022f0933008bc1614022f1235008bc24b4022f04cf008bc254c022f05bf008bc04bc022f103b008bc4e34022f04cd008bc137c022f0013008bc053c022f01170096c34ec025b10990096c30fc025b01010096c03f4025b01a90096c42ac025b056f0096c15fc025b02a108454045e0ea2011788b98045e14d20117807e847ca021b001d0086c011c021b0d470086c4514021b09530086c4e34021b08070086c4d74021b13550086c133c021b08310086c20bc021b082b0086c1f44021b07a10086c1e7c021b07cb0086c2094021b08150086c4814021b07d90086c035c021b0c4d0086c0434022f110f008bc0174022f1103008bc43bc022f010b008bc0b84022f09dd008bc0ad4022f01ab008bc43ac022f0885008bc2e14022f0b3b008bc222c072d010d89aa80436003a010d806b804360b92010d89d880436104a010d802380436228a010d83e58043612a6010d89c680436100e010d83e880436240a010d8626804360926010d82678043612aa010d84a180436127e010d849d80436126e010d8499804360b7e010d80978043626ba010d89b4804361a8e010d813f8043627aa010d89d080436152e010d89d9804361432010d800b80436187e010d8534804360afe010d8860834ea003b0047000ec250c003b093f000ec24ec003b0937000ec24cc003b0d47000ec4514003b0953000ec4e34003b0807000ec4d74003b1355000ec2554003b04cf000ec1f44003b07cb000ec1e6c003b0825000ec1d24003b001d0086c2054021b12050086c3134021b00d70086c4de4021b010d008bc04bc022f01170096c2074025b027f0096c4f54025b0a9d0096c2a5c025b13b30096c005c025b107b0096c343c025b049f0096c4e6c025b01ab0096c4d3c2005011780868045e003a0117806b8045e104a011780238045e228a011789aa8045e0f96011784a98045e271a011784038045e0fa2011789028045e189a011783ec8045e102a011786a38045e26ba011782678045e1062011784178045e1056011783d08045e0f3e0117845f8045e2206011788778045e02160117802e8045e02fe011784ee8045e056a011780d58045e21d6011784428045e170a0117859d8045e111603968086c0074021b00d70086c4e34021b07d90086c254c021b08150086c011c021b09430086c24fc021b093b0086c3594021b11450086c201c021b135d0086c4d54021b09550086c133c021b082b0086c2094021b082f0086c357c021b08310086c25fc021b05bd0086c256c021b05c30086c427c021b010d008bc43bc022f010b008bc1234022f02bb008bc29ec022f115f008bc4564022f0fe1008bc43ac022f034b008bc45e4022f10c3008bc1244022f1373008bc451c27f5) (ReplayFast.packedGroup 3 0x831006bc48ac01af012d006bc29540215005180238014612860051849f8014612760051849b8014612660051801080146153a005184aa8014612a6005189c680146100e0051800e80146220e005186a380146228a005189aa80146106200518415801460f3e0051845f8014620ca005181d28014621fa005189158014612020051813980146056e0051864680146243a0051848a80146111603988010c0074004300470010c250c0043093f0010c24ec004309370010c351c004311450010c254c0043138d0010c201c0043135d0010c4d54004309550010c133c004308310010c1f44004307cb0010c1e6c004308250010c11f40043009d0010c2a4c004310b90010c352c0043122b0010c29ec0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d841280076003a0021801080146153a0051802880176145a005d806b8017621fa005d802e84f0a01af04cf006bc1e6c01af0825006bc011c01af1145006bc014401af081d006bc250c01af093f006bc24ec01af0937006bc24cc01af0021006bc2a7401af0955006bc254c01af138d006bc201c01af001d006bc441c01af0d47006bc4d7401af) (ReplayFast.packedGroup 1 0x76008e001d84a180076127e001d849d80076126e001d849980076228a001d89c68007612aa001d84a980076099e))))
def a10 : List (Nat × Nat) := [(10,0x8e018409a03c016808003a019), (14,0xe2838012604e), (150,0x39019e0cc06483141600af05602a4126091)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb810d803ae1ee200eb87ab803ae098200eb83c1803ae153600eb825b803ae206600eb806b803ae24a600eb8830803ae18a20cec806bc032c01af082f006bc20ac01af0b3d006bc345401af116d006bc3d6c01af03cd05624035605d200d5840380356013e00d584718035618e200d5845f8035600a200d5855e80356003a00d5849d80356226600d5884180356094600d586eb80356127e00d584a18035600ba00d5849980356227e00d5806580356056600d580678035611e600d5826780356002e00d582668035609a200d581d980356105e00d58415803561c9200d585938035608ea00d5813380356071a00d5806a8035e211a00d780108035e005600d7872f8035e212a00d787d28035e095200d786ba8035e167a0b20806ac31c401ab0051006ac0acc01ab00cf006ac23cc01ab0807006ac0ba401ab03b3006ac20c401ab0d0f006ac119401ab1253006ac418401ab1257006ac16ec01ab11ad08134033e067600cf81378231200bb02e9002ec005c00bb1409002ec2a7c00bb0747002ec0174019f08070067c0acc019f009f0067c227c019f002d0067c2a54019f13650067c09bc1189002d8417800b6104a002d8415800b6147e002d8768800b6246a002d8496800b6152e002d8389800b60e8e002d83a9800b60f42002d83cf800b60f36002d8067800b6006e002d8a0e800b6009a002d8025800b60192002d855c800b61876002d8014800b6005a00d584b2803561dc600d583858035618560a52804fc0acc013f10c3004fc2034013f0331004fc0d64013f0c31004fc11ac2261005d8174801761062005d84ab801762456005d856c8017604e6005d893680176008e005d824f80176019e005d848080176191a005d886180176056e005d816884872008f09570023c2a5c008f07530023c5024008f00170023c133c008f141d0023c040c008f0a070023c03d4008f0ed70023c132c2801001d845f8007600a2001d8638800760766001d800b80076099a001d849b800761266001d8a0480076152e001d83a980076003a004784ab8011e15b2004789368011e153e004783a38011e008e005d869e80176210e005d824f8017621ba005d81a08017601f2005d8861801760202005d808180176006e005d8a12801762836005d848f8507200a3080b0028c31cc21e5004789368011e01aa0047839e8011e12ae004781398011e1062004784718011e24560047854b8011e0ea600478a048011e05d20047845f8011e09460047800b8011e099a004784158011e0f3e004783898011e0056004780238014621860051848b80146056e0051890e80146122a005181c08014605a2005181cf80146191a005182568014622220051807c801461eee0051807f8014602060051837b801461e260051861d801460ebe0051886483752008f002b0023c0354008f073d0023c255c008f02730023c1d4c008f02e90023c005c008f0a610023c1cac008f00370023c3b34008f0ccf0023c031c008f01030023c1244008f11c50023c44441919001d863880076126e001d849980076152e001d8a04800760766001d800b80076099e001d826680076105e001d84158007609a2001d8853800760566001d884c80076153e001d838980076003a004781a58011e067a004789b28011e0676004781988011e167a004788618011e163e0047801b8011e09520e4a800ec24dc003b0933000ec429c003b0a9f000ec4264003b02b3000ec201c003b0c71000ec2a5c003b1409000ec0ba4003b08bf000ec005c003b0831000ec0074008f046f0023c4a3c008f12110023c3fbc008f080d0023c2064008f0d4b0023c430c008f10270023c027c008f05b90023c0084008f0a950023c09bc11890021838980086006e0f98800ec29ec003b0937000ec24cc003b0a9f000ec0acc003b04cf000ec005c003b04cd000ec1344003b0c71000ec2a5c003b03b3000ec22fc003b082b000ec2094003b0b57000ec4e24003b126d000ec4a7c003b002b000ec0074004304650010c30c400430d750010c39cc0043080d0010c12ac004304ad0010c430c00430f490010c01341ae5001d8417800761056001d859e800761ade001d844d800762292001d825580076006e001d87a480076009a0cce800bc133c002f082b000bc2094002f0953000bc2554002f1355000bc4d74002f138d000bc011c002f0943000bc351c002f093f000bc24ec002f0937000bc24cc002f001d000bc468c002f0d71000bc3534002f0dd5000bc22fc002f0d1b000bc5024002f0a97000bc0084002f1089000bc4264002f126d000bc1cf4002f032f000bc005c00a30b570028c2a7c00a302b30028c09cc00a313670028c1c4c00a3002b0028c2c9c00a30c3b0028c11e400a3038d0028c011400a30ab90028c16ec00a310c30028c11ac00a3034f0028c0d2c11dd002180238008612860021849f8008612760021849b8008612660021800e8008612a6002184aa800862346002186a6800861a360021854b80086271a00218a0480086228a0021807580086117e002186ea8008626ba002188d3800861ae2002186a380086100e002189aa80086099e002180108014615260051854e80146002e0051854a801461196005181548014607ae005180d58014620be005188578014622e20051888f801462352005181a58014608f60051807d8014611ce0051807e801460716005181c680146055a0051856b8352a004300470010c250c0043093f0010c24ec004309370010c24cc0043001d0010c254c004309550010c468c00430d4d0010c346c00430a970010c4e34004314090010c4514004300eb0010c22fc00430dd50010c4d74004311a70010c35c400430d470010c201c004313550010c20ac004308250010c11f4004310a70010c0acc00430ad90010c419400430b570010c2a7c0043126d0010c4a74004310fd0010c4d9c0043139f0010c1c4c004300fb0010c0404004300ff0010c30ec0043002b0010c34f40043115f0010c45640043034b0010c430c004305bb0010c12ac1e91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xabd006ac007401ab093b006ac44cc01ab1083006ac128c01ab0dd7006ac24fc01ab0943006ac017401ab0933006ac20bc01ab0825006ac20ac01ab0a3f006ac2acc01ab114d006ac0ecc01ab04cd006ac251401ab0941006ac24f401ab0939006ac24d401ab0831006ac44fc01ab00cb006ac035401d7047b0075c03ac01f70ef1007dc343c01f70465007dc494c01f71061007dc3fbc01f71257007dc2b1401f70987007dc3b5c01f711ad007dc462401f70e51007d403ae0e5600eb8065803ae14f600eb844f803ae234e00eb8267803ae002e00eb8266803ae09a200eb8417803ae104a00eb8415803ae147e00eb8559803ae11c600eb8418803ae211a00eb8015803ae1e7a00eb805d803ae0192) (ReplayFast.packedGroup 2 0x3ae056600eb8067803ae18e200eb81d9803ae106200eb8417803ae105600eb8412803ae069600eb8872803ae067a00eb859e803ae1ce600eb85cd803ae16ae00eb81e6803ae251e1342806ac31c401ab08bf006ac014401ab02b3006ac033c01ab08f3006ac0ba401ab0807006ac027c01ab11a7006ac238c01ab))))
def a11 : List (Nat × Nat) := [(11,0x71412604e), (14,0x6340e2838419a0af054824c122041), (16,0x27812408203b01b807c03a019), (22,0xd5e5d005d0270126054027812408203b010007c032004), (35,0x1abcba01c507703001600a904e024c0a804101f00e003e004), (40,0x1c20c80548264126091), (46,0x1abcba01c5072038415e0a904e026012609102a0124082004), (79,0x7083041700b0057824c12203a), (103,0x1820af050027c126091), (106,0xe2838419a0c105f02bc1520930488104070019), (107,0x3a085f81fc0e1068033819a0c1050027812606e02f0104076037), (117,0x70833819a0c8062830417e0af04c024c122041)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b90017c075c005f00b90017c00bc01930ee30064c310c019302230620402e60e8200b98057802e61d8200b9805c80326099600c9860e8032609520cea801ec238c007b08bf001ec03ec007b003d0064c24ec019309370064c24cc01930a970064c27f4153d003d8395800f6096e003d800b800f6157a003d8418800f6105e003d8415800f6104a003d849f800f62266003d88a6800f62106003d84a1800f6147e003d89c1800f61536003d8559800f612b6003d868a800f61372003d80eb800f6021a003d801e803260e8200c9801580326015e00c9876080326044200c9826580326115a00c988a98032603fa00c9840c82b12007b0abd001ec2514007b0941001ec24f4007b0939001ec24d4007b082f001ec2094007b082b001ec28fc007b0ed1001ec48cc007b0017001ec1534007b0975001ec00f40193074d0064c4254019301170064c0324023b0223008ec2fa4023b0c41008ec00cc1dc5011783958045e1a26011780638045e098a0117824882dc2021b0abd0086c2514021b09410086c24f4021b09390086c24d4021b082f0086c2094021b082b0086c28fc021b0ed10086c48cc021b072b0086c042c021b054d0086c25d4021b074d0086c00dc021b10950086c2f94021b0fcf0086c0134021b00bb0086c0324021b0d8b0086c2f1c021b0ee30086c1ccc021b003300574042e0e56010b84fe8042e0e82010b80158042e1cbe010b80578042e212a010b805d839f201f70017007dc133c01f704cd007dc2af401f70945007dc250401f7093d007dc34f401f70565007dc167c01f70551007dc262c01f7093b007dc013c01f70111007dc045401f70ab9007dc24cc01f7093f007dc013401f710c904a140176003a005d84ac8017604e6005d856c801761062005d8471801762456005d845f8017600a2005d81748017618e2005d800b80176157a005d84a2801761282005d846380176105e005d8415801760fa2005d83e680176104a005d86a0801760b5a005d82a9801761306005d82d9801761496005d82b38017624ce005d849f801762266005d8841801762272005d849b8017612b6005d8389801761286005d849980176147e005d85598017600ba00fb868a803ee137200fb8065803ee283a00fb8025803ee019200fb810d803ee226a00fb806a803ee1a7a00fb8843803ee100200fb815a803ee068200fb8186803ee168a00fb8861803ee098200fb8248803ee006e00fb8620803ee147600fb8771803ee02ba0bcc806ac1d0401ab002b061d4032e093e00cb80738421a00bb08c7002ec499c00bb0581002ec2af400bb0945002ec250400bb0983002ec24dc00bb0933002ec48d400bb092d002ec425400bb0d41002ec24fc00bb0943002ec423400bb0567002ec1c4c00bb0831002ec48ac00bb141f002ec167400bb0741002ec00ac00bb0c3b002ec012c00bb10c9002ec39f400bb049f002ec46dc00bb0901002ec0adc2439001d845f8007600a2001d81748007618e2001d81d98007611c6001d825180076002e001d826780076157a001d841880076105e001d841580076104a001d800e801761276005d849f801762266005d88a6801762106005d86eb801761286005d851f801762706005d84ad8017600ba00cb80658035612ae00d589158035615b200d581398035611e600d5806a803ee093e00fb8888803ee01f6010b8a0f8042e0686010b807f8042e1dae010b88a58042e139e010b868c8042e2186010b83a58042e1566010b81748042e01f2010b80e48042e0216010d80868045e149e011781238045e151a011785628045e2176011788738045e088603fe8086c2acc021b0abd0086c2514021b09410086c24f4021b09390086c3afc021b0a6f0086c3f64021b04b90086c261c021b0ac50086c206c20fd010b85598042e0996010b822e8042e1fb20ac4807fc1184280100fb84ab803ee106200fb849f803ee128600fb89c1803ee12b600fb8417803ee104a00fb8415803ee147e00fb8559803ee157a00fb8841803ee229a00fb800b803ee099e00fb8687803ee1a2a00fb8846803ee137200fb806b803ee27e600fb886d803ee151a00fb8468803ee044a10be806bc20bc01af0825006bc20ac01af093f006bc250c01af0a3f006bc2acc01af0d15006bc2af401af114d006bc005c01af0ed7006bc452c01af0ec7006bc3f1c153500d5863880356117e00d5802880356019600d584ab8035615b200d584798035604e600d584188035611c600d5891580356157a00d5800e80356127600d5889980356210600d58251803561bae00d5849f80356128600d5802e80356126600d589c18035612b600d5841780356104a00d5841580356147e00d5855980356229a00d5817480356076600d5800b80356099e00d583cf80356120200d5872780356227e00d5852a80356191a00d5815b80356243a00d5848a803561fc200d5816580356070200d5816880356210a00d5886880356073e00d5886180356233e00d5868a80356095a00d584dc8035603ae00d5886580356099600d5886d80356047600d588a783b5a019708bf0065c0144019700170065c133c019704cd0065c1344019700eb0065c393c019702e90065c201c0197009f0065c238c01970c710065c22fc019700510065c2af40197001d0065c24ec019711330065c420c019704a30065c375c0197093f0065c250c0197005d0065c24cc019704cf0065c005c019704cd0065c1344019700eb0065c44fc0197072b0065c032c01ab0a7b006ac0acc01ab00cf006ac23cc01ab089f006ac469c01ab0945006ac250401ab093d006ac24e401ab0935006ac20bc01ab0825006ac20ac01ab0a3f006ac3b4401ab1233006ac2acc01ab114d006ac0ecc01ab08c7006ac20c401ab00d5006bc3be401af054d006bc25d401af108d006bc00dc01af1095006bc420401af00bb006bc032401af013f006bc086c01af0d13006bc031c01af0787006bc2a6c01af1015006bc047401af00d7007dc04e401f70465007dc494c01f70145007dc495c1dad) (ReplayFast.packedGroup 4 0x3b08e3000ec22fc003b04cf000ec20c4003b082b000ec1e7c003b03b3000ec31c4003b02e9000ec0144003b001d0017c2564005f122b0017c2b64005f02730017c0174005f08070017c0acc005f0c830017c027c005f0bc10017c2c9c005f04790017c099c005f03870017c439c005f085b0017c2454005f10850017c0e7c005f04ad0017c00bc007b0a55001ec3234007b089d001ec40ac007b0491001ec1274007b0819001ec11bc007b0471001ec02e4007b003d0064c038c019300df02d5402e6118e00b982bc802e6250a00b9847f802e6220a00b98070802e60e5600b980f484002005f03b30017c0074005f09590017c09cc005f08310017c238c005f122b0017c133c005f02e90017c0174005f02b30017c2c9c005f03870017c22fc005f082b0017c1e7c005f0c830017c099c005f10e70017c216c005f09150017c0e7c005f04ad0017c4214005f04b70017c0e34005f04790017c3924005f04750017c2f04005f08070017c027c005f0ad90017c0144005f0c710017c005c005f0abd0017c2514005f09410017c24f4005f09390017c24d4005f08c70017c20bc005f08250017c127c005f03370017c00f4005f0a950017c3bc4005f0ef70017c15e4005f0d050017c341c005f12850017c15f4005f09330017c1c4c005f072b0017c256c005f09370017c24ec005f093f0017c250c005f0a3f0017c2a6c005f))
def a12 : List (Nat × Nat) := [(14,0x7141c20cd05782a4126091), (101,0x18d015e0a904981fc07e01f), (106,0x460092037010007c032014), (107,0x197438a0fe078030012605e02080f8060020), (125,0x1c506402d813c09c04c024c0bc03e01d80d803e00c), (127,0xff07883b81c20cf06282c0152093), (133,0x16c09c04981d80bc04f01f00ec06e02000f8064018004), (139,0xe284e81dc0ec075832817403e01e00ec06e01a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd510165c3dbc05970def0165c0edc059703c3091140ade060202b7817d80ade05de02b786ac835fa056b0809015ac0ac41c0500e9807480ad60e9202b5892f8257a056709490159c08c4128d02a9823482b52018f0f790063c3aec018f072f00634033612a200cd84ac80336128600cd86a380336127e00cd849d803361a7e00cd849b803361a7600cd8499803361a9600cd806680aa624d602a9894680aa623a202a9803080aa600360fde8145c1f2405170851062d40a1610a60c58813fc2cfc04ff0b69013fc0fe410390273815c809ce0622027383da82bf204e302d10986409be0fb2026f863e809be14fa121c8061c1e3c0187078d0061c34fc0187003700614093623a20dec8123c478c048f0f0f040e400a61436002986ef800a6005211f8811dc48dc0477022d011dc0e942449022d8876820720447049d0111c1d54044703590111c11a4128d022182368088607ee0ad0810dc2534043704cf010dc201c1fe501ff81998491a03fb078f00fec1e3403fb00c5069f407ce099a01f380f5807ce041e01f38784807ce223a0dd480f4c4aa403d3039700f4c0e5403d3081d00f4c0e0c03d3037f00f4c34ac03d3036d04194075e14a201d7892b8075e07f2081c8058c40dc016311210058c4914016308b90998401c600e200b180eb802c203930eb900e4c2f5c0393007f06c3406fe074a11e080dbc205c036f026900dbc2714036f094d00dbc2544036f07ff00dbc36fc036f0da100dbc3e5c036f07f700dbc0684036f040300dbc0b3c15d9005f802f806de00c60efa80dac2244036b084d0419406ae0ff601ab83fb806ae25ba01ab8582806ae24ca01ab8926806ae12a201ab8406806ae19de01ab84a6806ae0ffe01ab84dd806ae06ae01ab88df806ae14c601ab83ce806ae0f7601ab83d9806ae062601ab8447806ae08a601ab8419806ae14b601ab8424806ae109a01ab8195806ae035201ab85b0806ae171a01ab821d806ae087201ab85da806ae16fe01ab8627806ae170601ab816c82822035302db06864068625ba01a184a880686129a01a1814580686034201a98582806a6160e01a98149806a6244201a981e9806a626060c4e80d0c25340343028b00d0c209c034312dd00d0c2544034301a100d4c487c0353122100d4c4c24035308a100d4c0f6418ad01a184a680686051601a1896e8068614c601a184a880686260201a183dd80686189e01a1818980686052601a184238228202ff08170764405ee1032017b823580d5202df04cd00b7c133c02df035f00b7c0d8c02df09cf00b7c06e402df0a4300b7c044c0cf1015d8857805761172015d824380576248a1258809bc201c026f0cf7009bc0d5c026f07f1009bc1fcc026f0b7b009bc2d4c026f0b13009bc217c026f0379009bc1104026f0285009bc20dc026f002f05aa404c600720cc88040c071c0103012f0040c052c010304cf0040c1334010300810098c290c0263114d0098c044c0263100f0098c283402630a370098c08b402630d950098c051412bd0081849f802061286008180e380206025e008180a580206099e00818266802060102013187ac804c614ee013186e8804c6036e013187f6804c6153601318714804c612be0131856f804c625320131894b846ea0103093f0040c250c010301c70040c052c010301b10040c133c0103048f0040c12f4010304b50040c064c010301a30040c0204026308090098c2b44026309eb0098c04c4026f0bdd009bc06d4026f0fed009bc2a6c026f0e29009bc4ca4247d01318247804c6034601318040804c610120131825e804c613d601318267804c6096a01318568804c603260131849f804c61286013180e3804c60296013180d8804c6098e01318122804c6045a013180df804c6028a01318251804c6026e01318098805761c52015d80ae82522028b04cf00a2c1334028b0dd700a2c28dc028b0abd00a2c3654028b094900a2c4a64028b129700a2c353c12c50137825b804de10120137809b80516098e0145826780516099a01458251805160026014580958051617e2014580bd8051603fe014586638051609220145803d80516028a016f86ca805be1292016f8212805be02ba016f855e805be2026016f894b817b202bb093f00aec250c02bb132900aec46ec02bb123f00aec4f841a210145849f805161286014584de80516146e014586ec8051612fe01458890805162652014588dd8051625260145890e8051610ea102c8040c24fc010309430040c071c0103012f0040c04dc0103008100a2c052c028b01b100a2c257c028b014500aec365402bb013100aec003c02bb0a3700aec375c02bb017b00aec04ac17e1014580978051612be014586ca80516146e014584a28051612820145849e8051612720145849a80516029601458935805160c16014582b7805160ada014582ec8051612660145891980516126e014584bb805161276014584b480516127e0145881b80516229a01458899805161b76014584a1805160262014586e88051614ee014588028051603460145826580516048a01458123805160c02014586eb805160c0a014584ac8051622ca014587f380516000a0eee8098c36d402630dd10098c064c1eb1012f811f804be03420e46808ec252c023b00df04a74043608d6010d823283c1a01c709370071c34f401c70d3b0071c352c01c707ff0611402de0df200b780058286a014300170050c2af4014304870050c24fc014311330050c420c01430e5d04a1400fe007e00a1806f802860aca00a182cf802860aa200a182c4802860b4e00a18538802860e2600a180a380286014200b7800783aba000f00170003c02e4000f0007005bc1534016f054f005bc003c2305000780648001e0ad2000782b28001e0ac6000780a38001e000e00b783a0802de1e9a00b7805b846520193071308fb402e6233604d4802ec158400bb04d3002ec153400bb055f002ec3e440ab5003d8463800f624e2003d84fe815ca005f08070017c2274005f0cf70017c1fc4005f046f0017c11c4241d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x333817780cce05d20333893180cce06620333852880cce1632033385a080cce0602033381c480cce269e0af28198c1064066312510198c1074066308650197c2c5c065f0b670197c210c18d10301852880c061632030185a080c062576030181c482bca05d302ef0174c203405d3085b0174c105405d302d10174c4fa405d30b430174c288c05d307bb0174c319405d30cb10174c21ec05d311290174c0ca405d30a590174c1f9405d3121f0174c1ea41b6d02e1894480b8624d602e1840b80d6205b7093d016dc34ec05b70989016dc260405b70933016dc203405b7128901ac40b6605f602d9818280b6605de02d984c480b66126602d986a580b6623ae128c8165c0fd4059709450165c49740597) (ReplayFast.packedGroup 2 0xce61266033986a480ce6014612ac8009c004c179d033783d88317a066b0389019ac2094066b079b019ac1f2c066b07d1019ac44ec066b134f019ac2074066b0af3019ac0ddc066b044d019ac4f34066b08e503fe40cce101a0333867780cce099e0333840480cce204e0333872180cce08da))))
def a13 : List (Nat × Nat) := [(3,0x38a0c805b02b013809804982400ec05e02e00f807803b013008003e00e), (9,0x88014009a030016808002200e), (20,0x2aa017807c038010007c0320140088038014004), (23,0x1c80e1064030417c0b00548280110040), (30,0x1fc09c04c024c0fc05e01d80dc03e00c), (31,0x3c01900b60560270130093048013c07e03c01d808003e00e), (46,0x3f81f80f004e026012609002780ec03e018), (47,0xba4098048018404201d), (56,0x13605b01fc0ce03e01c00dc06402f), (64,0x32e871425a100067830417c0af04e01f40e204f01800b4052011), (80,0x197438a11e06a024c12003e01d808003e019), (88,0x6b032e87141e40f1067827c12404e), (91,0xaa804500e804401a006), (92,0x71416c09c04c024c12005e01f00ec03e010), (97,0x32e04e817407301f00f003e01d), (99,0x2e807c03c01d80c005a02a010007403400c), (100,0x5e02e00f807602000f807403200e), (102,0x35703381740ae056027012006e), (113,0x31a03841820be02000d805c02c), (116,0x1dac1fc0fc02080fc072011), (134,0xe7e10107083040fc07c), (142,0x71007e01f), (151,0xb801f40f207102780c005a029), (152,0x96812807602a00e803801800b), (155,0x18a0c105f02c01520a004f8264110040), (162,0xcba1c507c83c819e0c105f01f8098048), (174,0x79035019e0be050027c132084), (183,0x3ab1c0c38a0ae04281c40de04f), (189,0x3f41c20c105f02e0140040), (191,0x7903901ac0d406403141820a004f8274128092), (208,0xe203f01d40d706a02f01700a004f8254124084), (212,0xed05882b815608a), (213,0x1c406f83581a80c1050027c13409604a824810e084), (218,0xfb06f83581a8092), (219,0x3880fc07903341820ad050027c13a092), (223,0x33c19a0b004f827412208e), (228,0x76a357955025c072037019007c03b01800bc01c004), (235,0x4001e40f107703a41a80d006282c0152084), (244,0x55407903b81c80de06a034019e0c5049023810804e), (249,0xd5c1c50a082000fe07d03d01e4078037), (254,0x19702740ba03980f807802a), (255,0xf206a033c1820bb04f8274124084), (269,0x1820b605802b8152085), (272,0x3e41e20d506283041700a9), (273,0x76b078830417c0b8058028008203d), (278,0x3901a80cf06603141600a9050024411c084), (285,0x1c80d406783141600a90500248122084), (291,0xe406a031418209d04d026412c084), (294,0x6ae2aa071422004f0180080032011), (311,0x7903c41c80bb05b82c015a0a9), (312,0x7903c41d60be05d82dc15e0a9), (313,0xbe05c02dc1640b0054829010e036), (319,0xf107703b01c80dc06a03401940c505802a4118084), (322,0xfe07e03ec17409b), (325,0x6582e813809b), (340,0x1fa0fa07883b01b80c1), (345,0x76b07f03f0102041), (346,0x10007c83c81c20d00668304132092), (347,0x17442580f106082c40fa04d01e00c005c00c), (357,0x34485802000f907903c41a80c906282e016008403f81f409a020), (364,0x18d82580f106082c40fa04d01e00c005c024), (365,0x32f04001820be05c02c015c09201d00b803c01c), (368,0x5d0080030417c0b8058024803c01c), (372,0x1f20f107583141820be05d82d815e03a), (384,0x10007e03c41dc0ea074031417c0bb05802bc12403a), (407,0x8003f81f20f407403981700b6), (408,0x2000f907903c41de0e806282e016c0af), (409,0x3f01f20c105f02ec16c0af02080e8060020), (410,0x4001e40f107683a81c80d106282f81780b805802bc12603a), (411,0xe406282b01500a5), (412,0xbf010006082f81700ad054010406201c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf816680f3e18ee03cf84fd80f3e189603cf83e180f3e0f7a03988147c1f64051f10df0147c32a4051f07a50147c0a3c079f121f01e7c3cac134903cd84a680f3612a203cd840780f3605ee03cd820380f3604de03cd850080f36091e03cd855580f360fb203cd840080f3613c603cd815f80f361e2a03cd87a180f36085603cd89f280f360f4a03cd814780f36243e03cd8795826920787095101e1c253407870a29063f4056610460159841480566147a01598416805661a86015986998056602b2097c81adc0d6c078703cf05ba40eee046e0cd681dcc2cfc07730413058c40676033a0f1681dbc0744076f0f4f01dbc08a4115103b3896b80ece12a203b3844b80ece112a03b383f480ece0fde03b383fa80ece087e03b3858480ece16be03b3875380ece15b6032a80cac066c032b01950714405860fde016183fc8058604b20b7e80adc058402b7015b069b40ea6120e03a9891682d8a074f095101d3c0a54074f081101d3c298c074f0b9301d3c2ea4074f07c101d3c212c065501a781ad8069e079e0baa809dc07ac0277024f009dc130c0277073d009dc4bec02770f4106c240466088e011982048046608b60ad48041c4b7c010712d906064008e00b6002384a58008e0e7a0023808e8008e12a2002384a78008e129a0023811e8008e1c16002386448008e0206002380f58008e044a002386948008e1d86002386e98008e25f20023897283612003f0b37000fc209c167100198012800660032001f851b8007e1b2a001f855e8007e141a001f89178007e08c6001f800f8008e05de0023817d8008e0276002382828008e135e002384f28008e017a002384a68008e12a2002388df8008e1c36002388288008e0912002384af8008e14da002386f78008e1d8a002384a38008e088e130a800fc008c003f001f0041c0094010700190041c11ec01070e210041c387c01070abd0041c069c01070083008cc48cc0233092f008cc25ac023309af008cc02f40233094d008cc254402330cef008cc203427cd00bd8266802f6023204ce8041c388401070e1f0041c2af401070a0d0041c24d4010709390041c356401070e3b0041c4a8c010712a70041c4a94010708fb0041c288c010704cd0041c133c010709590041c29ec01070d5b0041c355401070d5d0041c1234010704910041c0464010700990041c1c940107074b0041c264c01070a7f0041c020c017b00bd01d3c3354074f09df07b84069e004a01a7800c8069e08f601a787108069e1c3e01a7855e8069e141a01a784a58069e14e201a782668069e099e01a7808c8069e135e01a784b58069e125e01a789198069e126a01a786ac8069e11f601a7895e8288a02770e21009dc387c02770abd009dc0bbc02770305009dc35640277096b009dc24d4027712330497404e6034e08a28095c2af402570a0d0095c48bc025703e90095c2c64025703b90095c29c4025704350095c2c34025701b505af4047e0276011f809c8047e0252011f80958047e1b0a011f808f838a2073b09af089140e5e172a0397845f82bda0513028901cbc0af4072f0b0701cbc4cac072f088f01cbc296c1f5d038d86a480e36126e038d849d80e3611aa038d826780e36099a038d86eb80e362052038d870f80e361c42038d849e80e3612d2038d849c80e36125a038d84c2848d20717075101c5c1c940717074501c5c03cc0717010505fe40e2600320389846980e260aea038988da80e262462092c811fc252c047f0743011fc059c07050127811f83e9a021f010f0093c306c024f012701c4c331407130737060e40e1e0fb2038784a880e1e101e038784a680e1e10020387853180e1e129e0387857780e1e1b860387818e80e1e059a0387816780e1e13ba0387890e80e1e15fa0387857d80e1e0f460387843580e1e243e038783da80c4a070b07d901c2c2544070b080f01c2c2534070b080101c2c0bdc070b026f01c2c0fc4070b040701c2c0dec070b0ca901c2c2bbc070b0dc301c2c1e8c070b02cd090f40e0e0986038384a780e0e129a038384a580e0e150e038387e680e0e1cde0dde81bdc0fc406f707dd05bd40de6265e0df08164c253c0593074f0164c1e440593094b0164c1d0c059304c30164c26f405930f450164c3d0405930d7d0164c349405930c170164c339c059301d306ee4081e042a0207810380b26129a02c984a580b261d3602c98754836d2032f095100cbc2534032f132f00cbc0b24032f131b00cbc0af4032f019701bcc0b9406f30f2301bcc29f406f3041501bcc1eb406f30a2301bcc1ef4243d0371876980dc6161e0ee081b7c1f6406df02f3057e40d8e1066036380da80d8e10920b5a81afc224c06bf046701afc254406bf080d01afc253406bf07ff01afc298c06bf035f01b1c2ecc06c7083501b1c20f406c70c7b01b1c21841179035f842e80d7e2642035f841d831ea06af07df01abc2eec2439035584a780d5612960355803b830b200f30b35003cc2fe400f3007901aac1c9c1435035383ec80d4e12a20353840780d4e129a0353840180d4e191e035386e180d4e15de0353886f80d4e059a035383d18487a069f0c9101a7c2dfc069f03f3090e4015e12960057839e8015e1472005784a78015e0e960057802b80d3e19de034f804e80d3e01f2034f808380d3e00ee034f866884bb204bb025d01a7c0c0c069f03bb01a7c2c8c069f0b2b01a7c323c069f07bd090f40d36129a034d86f980d3624c2034d81e08296a057f0951015fc2534057f0cef015fc278c057f07ff015fc20341375019784a88065e129a0197898d8065e1b660197815f8487200ff0949003fc26f400ff0dc5003fc12d400ff0197003fc36d400ff007f01a6c22d4069b04bb01a6c1e14069b0b3f01a6c3374069b040b078340d2e1296034b824680d2e26360df881a4c25440693045d01a4c111c20e9034780f580d1e020a0347867480d1e0e720aae81a2c2744068b0d8d01a2c216412b50097804b80d16014a05da81a0c111416b9033f83ec843ba067b126d019ec00ac2515) (ReplayFast.packedGroup 3 0x27d863e809f61002027d84a7809f61296027d8147809f607ee027d8216809f607f2027d8215809f60852027d8492809f6053a027d86d6809f6134e027d83d2809f60f56027d85ab809f613f2027d857e809f613f6027d8183809f60612027d8190809f607a6027d813e80a7e1692029f85d682e5a04fb027d014fc0a7c07ab0b9905cb40f4e24d603d3893d80f4e091203d384a780f4e129603d384f880f4e162203d3808e80f4e006e03d3806a80f4e005603d385a480f4e009603d3823d82f6a053b094d014ec2544053b080f014ec2804053b07d9014ec253c053b03cf014ec323c053b0f43014ec2694053b031d014ec0a7413f503cf841480f3e12a203cf840780f3e122a03cf890f80f3e207e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29f84fd80a7e1666029f818380a7e0612029f819080a7e1222029f814780a7e18ee029f859d80a7e189609208147c20b4051f08290147c2284051f0b050147c0a041421027d81e6809f6129a027d84a8809f6101e027d817b809f6080e027d8137809f61402027d8240809f61052027d8411809f6091e027d8555809f6081a027d8205809f60fb2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29f841680a7e1052029f841180a7e0fb2029f840080a7e129e029f84a580a7e0f32029f86d680a7e134e029f83d280a7e0f56029f84cd80a7e16ae029f84fc80a7e15fa) (ReplayFast.packedGroup 0 0x29f84a680a7e12a2029f840780a7e1402))))))
def a14 : List (Nat × Nat) := [(12,0x35883fc1e20e406a03381820be04802100a804f026812003e00f), (15,0xfe070037c19c09e), (17,0x358871012407f030813c08201f), (43,0x155038804101780b403e011), (60,0x55409601b007803b01800b4018006), (63,0x1abc2f812e07f03c41a00b005682000fc079034819007c03b01800bc052026), (65,0x6b10b003e010006102f01680a0020), (75,0x2b815009c038810406201c), (94,0x71409a005), (135,0x3a01b00d006502c014009a04901c006402c008), (140,0x1fe0fd078837019a0bb), (143,0x1ac429c0ce03701900bc054028013c09a00e), (147,0x3e81e40e206c02480c0032011), (149,0x6b108003fc1e20e707203581a80c905f02c006c010), (156,0xb802000e206e035813c09a030), (157,0x35885040fa0790308168082037), (172,0x1abc1e60e003c81680b2054), (173,0xd620d606a01e40b2049), (176,0x1ea0e80548298132085), (202,0x6b103c81a80d2049), (203,0x3880f207882bc15a092), (206,0x4a00f206501b80bc05a029), (211,0x3f41e80d806a8334192094), (259,0x1da8d5e1c40be82000fa07903500c0052024), (287,0x5540e205e025811804001e40c20300168080032011), (302,0x1e20e105b82a41480a004c8248122084), (318,0x17403880f107682b41520a1), (324,0x1a80be05b82bc14009f049023810e036), (327,0x7f03cc1c00be050027c134096), (334,0xe203cc1dc0e606803201600ad0548284124084), (335,0x7102000fc07c03cc1dc0ea06803301900b005682a4140085), (351,0xe203c41820a0), (356,0x1d00e046af0e205f02f008003e81e40c202d), (414,0x2e8030414209e04900dc038017), (415,0x32418a0b805802b41520a6), (416,0x4001fe0fd07a03b01b60bc), (418,0x70303901a80cc064), (419,0xa082000f207103380dc060029), (420,0x6b10e203fc1fa0e1), (421,0x31b17443880f207882b4150027), (422,0x7101e40e105f027c132092), (423,0xf207503241700b70548298148088), (425,0xe203b01d00b005682a4132092), (426,0x71025c04101780b4022007), (427,0x8003f41e80f207302ec15a0a5), (429,0x3f41d80d5068033419208c), (431,0x3880fd07c83941aa0c1), (433,0x10007e83d01e40df06b0350178092), (439,0x1820b805682a414c088), (440,0xe203041700b004f0270130090), (444,0x38810007903c415e0a9), (445,0x1e20e505c02c0152088), (449,0xaa81c40bc04b023008003c81600700300168080032011), (450,0x3880f207882b4152092), (451,0xe203c81d80e405802b4152092), (452,0x5d207f833c15e093027804401e004), (453,0xc004001a008203001680a4040008), (454,0xaaa1c50540130090028), (459,0x38a0f0070034419c090), (462,0x6b12aa053819c08403701780a8050027813403e004), (467,0x7101b60be050027412808b), (468,0xff07d03d81e40e406a033c17c092), (473,0x1c407f83e81f20f607a83c81d20a6), (475,0x8003f81e80f207402f016007c037), (476,0x1fa0f107703a01a00b0), (477,0xa003000fe07902080ec06e030), (481,0x1c407882bc15a0a9), (487,0xe203cc1dc0e606803201600ad052024810c084)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd985b4803661b2a00d9858e80366095600d981f28036612be00d984a480366099600d987908036601b2037f89b780dfe11a2037f82ea80dfe032209ee8193c390c064f123b04d6407c6246e01f18645807c605fa01f18955807c604c201f1845f807c614ae01f183dc807c60f6a01f18471807c604ce01f18206807c6076a01f180f880c9e192a0327858e80c9e082e0af880f8c250c03e3095300f8c238c03e308bf00f8c103403e3010300f8c41ac03e3021700f8c2e4403e301f10193c47f4064f01cf0193c3654147d021782138085e167e0217857c8085e13ee021784358085e120e021781cf8085e173a021781bf820ca03e3040d00f8c22fc03e308e300f8c254c03e3010300f8c132c03e3094900f8c2e4403e304c700f8c47f403e301cf00f8c20cc03e3092500f8c284c03e3062f00f8c3c8403e30c9b00f8c172c03e305e100f8c1d4c1fb501cf88358073e105201cf891d8073e167e01cf857c8073e10d601cf85ce8073e071e01cf845c8073e16d201cf81e882e1a020703e70081c0f94020703e10081c2da40207037f0081c0e4402070b3f0081c2be4020709f70081c21ac02070b9d04194021604ce0085820680216076a008583a480216010a0103824a8040e092e0103863a8040e04fa010383ec8040e27820103864c8040e099a010382678040e12ae0103845f8040e19e6010384718040e12a6010383f18040e0fd60103824e8040e1036010381b08040e2476010384d48040e25a20103892b8040e243a0103825a8040e09960103825b8040e0702010386cf8040e1e5a010380b58040e0f3e010383e68040e1056010384178040e2202010388798040e122a010384cf8040e08c2010381ef8040e07ca010386b48040e1332010381cf8040e1646010384798040e1a1e0103823d8040e058e0103807a8040e0626010380818073e03d601cf81128073e039e01f1887b807c6156601f1852f82b12039f07cd00e7c3764039f094300e7c45ac039f093f00e7c3514039f093b00e7c508c039f0e4500e7c4f4c039f0f3d02b0405ae246e016b89278322a024712a30091c4a9423e9011380b18044e0f22011386778044e099a011382678044e0226012380888048e1c3e012387108048e240601238091805ae224a016b8756805ae188a016b8108805ae07b2016b80ca805ae042e016b83c28304a02470cef0091c1334024704cf0091c0444024703eb0091c480c02470e230091c2af402470a370091c2834024701630091c044c024704c90091c12bc024704a50091c054c0247012300b5c444c02d7022900b5c07b402d701e700b5c27bc02d70e8f00b5c12ac02d7016b00e7c3614039f0d6100e7c3fc4039f01cf00f8c12ec03e3104f00f8c32cc03e308a900f8c442403e304c500f8c07c4064f09730193c3634064f09670193c0c9c07e7093f01f9c24ec07e70d3f01f9c24dc07e70d3b01f9c24cc07e702d101f9c288c07e7128d01f9c27cc244d0327825980c9e13320327867780c9e099e0327825d80c9e22120327844c80c9e0942032781f980c9e167e0327857c80c9e07ea032784a080c9e225a0327896980c9e224e032786a880c9e256a032781c080c9e10660327811d80c9e0a2e0327880b80c9e109e0327827280c9e064e03f783f382ea207eb04bb01fac133c07eb093d01fac0fd407ef09f301fbc0f4c07ef0d3b01fbc262407ef098101fbc24cc07ef0fab01fbc49ac07ef12cd01fbc3db407ef1237069840fd6127a03f5894680fd6126603f5849b80fd6131203f584c080fd6201603f5816880fd6065203f5853880fd60932101481f9c12cc07e70cef01f9c133c07e704bb01f9c442407e7089901f9c128407e703fd01f9c21fc07e7087d01f9c34c407e7101701f9c0fcc07eb052501fac406407eb032901fac29c407eb0499080a40fce13e603f3848980fce103a03f382f480fce0cd603f3841080fce241a0b3a81f8c074422d103eb86c180fae02c603eb83c880fae028603eb888d80fae1d5a03eb811380fae1d3e019481ecc089c07b301ed08ec40f561b0203d586f480f5612920d9481d7c133c075f095701d7c0ebc221103d3891380f4e144603d3847d80f4e165603d3859380f4e0f6e03d383e08487a079f094b01e7c28e4238903cd826780f3612ae03cd821280f36245a03cd894d80f3601f203cd88e280f36093603cd869e80f360862090c81d6c2194075b086305c540a9e07ae02a781d680a9e054e0b1e81ccc4c7c2081031d838e80c760e46098c8184c25440613094d0184c4b5c061304470184c10dc1611030785dc80c1e176e030782028487205ef064b017bc19a405ef02bf017bc328c05ef0489017bc382c0ccd029f84a680a7e283e029f855084f7204fb0951013ec253c04fb094d013ec203c04fb02f7013ec1f6404fb027d014fc370c053f0aef014fc0c74053f02cd014fc0a74053f0385014fc09bc053f141f014fc2aec053f0aa1014fc3b6c27b1029d83ec80a761062029d850080a761e86029d83d58487a04fb07d9013ec253404fb0c7d013ec0bdc04fb0951013ec203c04fb0801013ec123c04fb094b013ec102c04fb0407013ec09bc04fb0aab013ec208c04fb0829013ec20b404fb0a01013ec0ae404fb042d013ec0fe404fb042b013ec10a404fb029f013ec0a7404fb0489013ec09f4060f07a50183c24cc060f0afd0183c24dc060f03070184c24ec061309110184c24fc061309430184c28fc06130d950184c251c06130e0b04a440ae6129a02b984a880ae6101e02b9850080ae60fb202b9840080ae6129602b9857d80ae621be02b9865480ae6060e02b983d280ae6243e02b9850780ae6059a02b983df827ea053f02f7014fc2544053f094d014fc101c053f026f014fc20b4053f048f014fc2aac053f040d014fc102c053f07d9014fc29f4053f0c7d014fc2004053f03f7014fc10b4053f03f9014fc10ac053f0429014fc0a7c057303cf015cc1e74057302b90184c3d0c061309ab0184c266c06130afd0184c285c061307b90184c312c0731) (ReplayFast.packedGroup 3 0x1f1884983eb2039f09a300e7c1334039f04cf00e7c0444039f095300e7c24dc039f11df00e7c24cc039f0d4900e7c49ac039f127b00e7c1d4c039f136f00e7c03cc039f06ed00e7c1b8c039f019100e7c3c8413dd00d981da8036605fa00d982068036604ce00d9895580366246e00d986458036604c200d9845f8036611c600d984a980366099e00d982668036606c200d9852b803660f6a00d983dc80366020600d9806c807c202070b1b0081c2cfc0207010300e7c27dc039f106b00e7c085c039f0b9100e7c47f4039f01cf041940366012200d983a280366128600d984a98036611c600d9845f80366099a00d9824480366247600d9820d80366072200d9849280366142600d984f48036613ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd983da803660f7200d9808180366083600d9891d80366111a00d984fb80366163a00d981c88036616d200d981f280366172200d9840d80366112200d9897580366099600d9825580366124a00d9808880366141a00d9820f80366091200d980e780366127600d9849f8036601b201f18349807c60c3601f18347807c60d0601f182e6807c61e42) (ReplayFast.packedGroup 1 0x366076a00d9817e80366081a00d9813380366255600d9891b80366191600d9813080366117e00d984718036612a600d9826780366099a00d981b08036614ae))))
def a15 : List (Nat × Nat) := [(66,0x3e01e40f106682b415209103c810406202f), (108,0xe283e01e20cf066830015a0a80490244108041), (129,0xf807883b81d80e406a034019e0cd06403181800b00540284130096049023811804f), (137,0x6b107c03c41820be05e02e01600a004001fc0fa079030817809204101f00f0070020), (145,0x2fc03c81dc0e406082f815e0920470210082031), (181,0x1e20cf066831415a0a90490244114084), (318,0x1c407882b815a0a9), (334,0xf305f02f016e0b005682a411a08a), (335,0x1c405702b012602c), (339,0x2000e106c033c13e091), (348,0x7101e60e805802b4152092), (379,0x3880fe07c03c41700b005601e008002c), (387,0x8003f41f40f407903c41cc0bb), (388,0x38810007f83f41bc0d7), (398,0x23a07401e00e0046014), (403,0x1c507c83c41d80e4068033c160041), (460,0x1c0c1e0070), (470,0x2000fd072837018a0bc), (471,0x7141e20ee0728300160091), (486,0x6340e285002000ff07c83c81de0c002080f0060020), (487,0x7102800c002080f0060020), (489,0xee06802f81600af0500248122084), (490,0x1abc1fc0e0030817c0a804f), (492,0x2c208003f81f40f207203701900bc05401f00e0044012), (501,0x35882000fe07d03c81840a804f02480f8070020), (504,0x8003f81e40e806e034017807c037)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c3817382622038301c300e0c07041669026582258099612a20265896b8099605360265816a80caa04c300530130c3c7c1ae500bb824b802ee011600bb864e8352a009b094f0026c013401770e7f0019c04740067094b0019c1d0c0067094f0019c1cac0067004d0019c02ec00670a0b0019c3494006700330130c07540169024585128489a03f3122d00fcc48a403f303430924405de1b1e0177805d8459a029f086f00a7c220424390039896e800e612a2003984a6800e61002003983ec800e605ea0039870e800e6193a003989588487a0017074d0005c1c4c0017000b001cc00e41d5d013584a5804d60e7e013584a7804d601ba01358036804d61d2a013587388286a008700110021c05dc0087014f0021c010c026b013500fcc47c403f30bc300fcc06e403f30bf100fcc2fcc03f3070f00fcc1bdc143501b98008806e6029e01b988f8806e60dfe0bc280c6c16dc1e610141812084b22027f0951009fc312c027f0295009fc0e6c027f0395009fc220c1335013d8449804f608ce013d840482d9a025312370094c0eac0253026505944045617be011580e28300a01cb0a230072c4af411f500df84898037e257a0aa48059c279c01670e5b0814402be1fe200af86e38361200df03c70037c29ac19fd002b86ab800ae1272002b849a800ae0bae002b8919800ae12ee002b871c800ae1bee002b8700800ae1282002b84a2800ae0bee002b876a800ae0056006f8971801be0bfa006f811c838c2005704af0015c28dc00570d950015c386c00570e2b0015c38c40057024504a34009603f20e128001c1c4c0007074d066d40006005600018243800060e820001824180006129a0001863680006099a000182678000612ae0001806f80006004a000180728000617b6000181308000600960001805d80006027e0001837b800060002000389348000e0ace000382fa8000e24d6000382fb8000e1256000384998000e12b600038001801be0e02006f8381801be126e006f82f7801be22ce006f8059801be1306006f8470801be06ba006f8260801be0e62006f84a0801be25ee006f883c801be2052006f85e5801be128a006f8254801be0ece006f851b801be206a006f86c2801be1a6e006f84d8801be0252006f81b3801be027a006f85ce801be0282006f8535837ba0003094d0000c1334000306f70000c00ac000300e50000c009400030bdb0000c02ec0003004b0000c0134000307410000c1c4c00030d1f0000c085c0003075f0000c000400df12830037c22fc00df0ee70037c336c00df072d0037c1d5c00df00b30037c02bc00df048d0037c1c7c00df07830037c01b400df006f008ac1d9c022b127d008ac0454031b093700c6c260c031b094100c6c2514031b0abd00c6c387c031b0d8500c6c487c031b0e9100c6c11dc031b0993075e40456117e011587738045614860115847080456099a011580258045600560115868f804560ebe0115823a80456031a011584ab804561266011586a580456246a011583ec80456125a0115878680456022a01b984b4806e6226e01b9889a816ba022b04c1008ac1e2c022b0d41008ac24fc022b0943008ac16c4022b05b5008ac365c022b095b008ac0744022b0d95008ac3f84022b0949008ac0fbc022b0423008ac0da416f1000184a680006099a000180158000601ca000180128000617b600018025800061a3e000183af800060e260001810b800060dee0001823a800060176000180268000612ae00018267800061a82000183a080006118e0001849580006185e00018380800060002011588b3804560166011583b3804560e5a011587cf80456178e0115866d8045608f201158814804561bae011584c1804561dfe0115881a804561b0a0115849b80456246e011580b6804561a92011586f7804561ad60115824b804560606011588aa8045603720e30806fc253401bf04cf006fc133401bf002b006fc1d0401bf0593006fc179c01bf0d3b006fc3c9401bf0713006fc260c01bf0941006fc4bdc01bf0945006fc40d401bf02d3006fc037c022b0d2d008ac0b34022b0bc9008ac012c022b0be7008ac26bc022b00bd008ac0454205102cd869d80b36130602cd84a080b36128a02cd897b80b36206a02cd82c980b36243e02cd823b80b360e2602cd879280b361aae02cd84c480b36099e02cd826680b360dee02cd871280b361bbe02cd849580b36135e02cd830b80b360a3202cd800180b3617ce02cd881480b36009a02cd866d80b36093a02cd83ab80b361a9602cd892a80b36059a0dfc8169c34ec05a709830169c179c05a707130169c164c05a70f250169c253405a704cf0169c133405a7002b0169c1d0405a708cd0169c098405a702170169c013405a700bb0169c1bdc05a710290169c24ac05a70cdb0169c1c0405a7072d00594039e01ce02d38072819da04c3002b0130c1d0404c308cd0130c012c04c300bb0130c2f2404c307310130c1c4c04c307150130c02cc04c312690130c179c04c3006f04954085e00560217806a8085e009608cc80f8c255c03e304cd00f8c133c03e3036100f8c29ac03e308e300f8c33cc03e30ba300f8c2e7c03e3122b00f8c4acc03e302d700f8c0db403e3036b00f8c487c03e3121d00f8c2dcc03e3031f05b84073e14d601cf89168073e257201cf82178073e073e01cf89fc8073e06da01cf81b58073e065a01cf890f8073e243a01cf85d08073e18a601cf816982dca02230a7b01864040e076a0103817e8040e081a010381338040e192a010389558040e0722010381f182da201b31237006cc322c01b302fd006cc4aac01b30261006cc22fc01b30a57006cc1ee401b307b5006cc133c01b304cd006cc0d8401b30953006cc238c01b30489006cc099c01b3040d006cc0ed401b3047d006cc040c01b3123b006cc106c01b30391006cc283401b30925006cc27dc01b30b69006cc044401b30b1d006cc0f9401b304cb006cc0364039f06c100e7c3824039f06bf00e7c3504039f062300e7c1744039f0f2100e7c424c1f59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13110024c00d4009300490076c061c01db13330076c22c401db0c0d0076c349401db00ed0178c1db417c902ef820680c9a05db04af0176c0e8c05db0e570515403ce00c200f384a9803ce226600f386dd803ce0ea600f38996803ce01fa00f2816bc44cc05af0dbb016bc133405af0e87016bc36c41bad02d5840380b5607da02d5865280b56162a0b7c8169c1f6c05a707a9057e40b36128202cd84a280b36146e02cd826780b3612ae02cd889680b36225602cd883c80b36224e02cd85e880b361fc202cd892e80b3625a602cd84358329a0537029b0166c0b3405a706170169c0c140c3102cd817680b3605e20620814dc13dc053704fd014dc0bbc09e901c389468070e126601c3849e8070e1dfe) (ReplayFast.packedGroup 2 0x15b094d0056c252c015b01eb0056c0414015b01a50056c2d44015b00ad0755405a602d20cde817ac1e4405eb0aaf06e640bc6030e02f1807e80bc6146202f184a980bc6129e02f186448254202cb123700b2c0e94165100ed85ea803b6178600ed8382803b60e120a1a8024c054c009301650024c01a400930f1f0024c2b2c0093))))
def a16 : List (Nat × Nat) := [(0,0xc005b02b8138086042013c080037010007c034019), (1,0x47009a03b0100074034019), (5,0x5001d80c004001d00c804401c00b), (18,0xbe01f40e806c030816c07803b), (21,0xe203e418009c040818408001c), (25,0xe046af0e2047c0f206102d009803e01d), (28,0xe203d81e40ad054827c124091), (33,0x55408e81b00c204d018008003a011), (36,0x702357955018206102a012408203000f8064022004), (38,0x1c08d5e1c408f81e40c2026010007c03a014), (55,0x2000fd07c83c81c20d40678334132092), (86,0xe2050410007902480c0052008), (87,0x1ac42fc08003f81f40dc06402f015009e03e), (89,0x197c2e00c504001c40dc06c027811406002d), (93,0x2fc02ec14809104580c405e029), (108,0x7141f00f106783341800ad0540248122084), (111,0x1e40f1072033c17c0b70578248122084), (114,0x1e40ee07202f816e0b0057824811c084), (115,0x3f81800ae02000fc06e01f), (118,0x554088014006002000b8044010004), (121,0x1ac0cba5540e2830010004101c00c003a011), (129,0x4001e20e106c833c19a0ad049024410804f), (136,0x7141ec0b805b82c814c096), (138,0x10007103701a00a003801800a404c024), (148,0xcf06482b414009d0490244110084), (154,0x5540e204b825003001780a4022006), (158,0xfd07c83d81d00c1), (159,0x3880de068033c1980c604e826c11c08a), (160,0x3e81e40c205e027813405a020), (167,0xfb07b83c81de0e4), (178,0x6783341400920488230110084), (180,0x8c01e4092037010007c032008), (187,0x2d80ec05e02780f806e026010007c02c011), (198,0x55507e03000f8040), (220,0x88018409a0300100074022007), (224,0x4b010207103480b405400c), (225,0x19781620a9048010005c010), (231,0x8003fc1f20f207203841b40d706a034019e0ca06002d813c09c0490238118084), (248,0x7141fc0f207603841ae0cd065030017e0b604f024811c08c), (252,0x1fe0f2072033c1760b005782a4124084), (267,0x4f02480f806e02000f8068032014), (290,0x16e0af054824812208f), (304,0xe046af08f01840a803e01d807c03a016), (306,0x7101fe0eb06d82f016408b), (333,0x2c415007002000b8050010), (358,0x3ab197c38a10007e83c81e20ee06002c014c066), (361,0x18a0b805802a414c085), (362,0x7e83e41ce0e106082c01520a604c024010c084), (363,0xd6065d2aa071422004f01800a4040011), (374,0x4001e40e106e035019e0cd0640280130092), (375,0x38a0f907883901a00cf06682c015a041), (376,0x11106002000c2058024810404001f), (378,0x76a35785e010007d03c81c40da037)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59817f80166092e005988df801660996005984a880166098e005988e3801661b52005980db8016603fe005986a58016624160d468025c06b40097079504ea401161292004586ca80116146e004584a28011612820045849e80116131200458499801160b360045834980116008a004b834b8012e1c72004b870c8012e0a46004b82448012e00b2004b80318012e00ce004b89368012e24d6004b898a849ea008b04af0022c253c008b094b0022c131c008b0d3b0022c24ec008b093f0022c250c008b09490022c3654008b0a370022c2514008b09410022c24f4008b09890022c24cc008b059b0022c3ba4008b06910022c130c008b02410022c1e44008b03610022c1224008b035d0022c01140097011d0025c00dc0097126b0025c4a2c009702ab0025c059c009705230025c079c00970f450025c012c018301710060c349401830e690060c076c018301df0060c3e2c19bd004b83c88012e0482004b84a78012e02ce004b80f38012e1e8a004b808e8012e0986004b83a78012e12a2004b84a58012e1fa6004b86088012e1a4a004b80608012e1c6e004b88388012e0e2e004b80258080e19760203837e833d2006f011d001bc253c006f074f001bc3654006f0179001bc00dc040701dd0101c080c040b0205010ac2f14042b0f11010ac3d74042b0719010ac3c7c042b0261010ac3a34042b0705010ac1c24143501dd83c880776048201dd84a580776098601dd80bc807761fa601dd83a180776129e01dd83a7807761b2a01dd87a28077613aa01dd86be807761a4a01dd8672807761c0e01dd80ee808560ef60215860b8085603a60d868022c131c008b04af0022c130c008b03610022c1224008b07910022c0904008b094b0022c1d0c008b094f0022c1d3c008b072b0022c2544008b094d0022c2524008b0d950022c28dc008b09450022c2504008b093d0022c2624008b09330022c166c008b126d0022c4a1c008b12890022c0a8c008b02a10022c0a94008b01670022c1c4c008b01790022c148c008b12090022c0804008b0e170022c0304008b0bc50022c0114042b01dd010ac2a1c1319020183a18080609860201810080856042a036785438264206bb04c701aec12bc06bb04c301aec0d8406bb048901aec1e4406bb024101aec252c06bb074301aec253c06bb074f01aec1cac06bb094d01aec34ec06bb093b01aec24fc06bb094301aec252406bb0d9501aec28dc06bb094501aec250406bb093d01aec262406bb093301aec166c06bb01f701aec0d7406cf017901b3c348c06cf020101b3c085406cf0f4101b3c083406cf128701b3c059c06cf071301b3c2a1c1321020d810680d9e0406036784a780d9e023a0367801b80d9e1e760367848280d9e1e3e0367869280d9e0f120cbe81b0c0afc06c30b8d08df40d761292035d86ca80d76146e035d84a280d761282035d849e80d761312035d849980d7624d6035d84a780d7603ee035d83c880d760482035d83a780d76129a035d83ff80d7612a2035d869d80d761276035d849f80d761286035d84de80d761b8a035d82cd80d761dd2035d824480d760556035d894580d762512035d829180d7602ce035d87ea80d760d02035d80f380d761cd6035d866e80d761822035d866980d760c82035d825c80d760956035d878280d761e2a035d813483a8a03cf011d00f3c252c03cf020100f3c081403cf0f8b066f402d603a600b583bf802d6182e00b580f3802d2006b003501aec01cc264d02fb84a880bee129e02fb812883222050f09510143c2034050f0a630143c2534050f0e590143c4b2c050f0f630143c1e8c050f0f370143c20e4050f0c6f0143c0a1c1065029581e580a56052a09268179c252c05e707430179c253c05e70aa700c4405b602da02f3801d80bce03160c0680c4c30dc031308af00c4c361c031307390736405ce0e36017380b9822da00eb04c7003ac38641719001182e78004612960011838980046185e0011801a80046008a00118774800460dea001186ef800460cee001184a7800460e9a001182398004608fa001184a8800461a760011849d80046127e001184a180046137a001186e2800460b3600118008801d6184a007586dc801d61e0e00758340801d608220075891c801d603460075856b801d60d1a007587b584afa002305cf0008c252c002307130008c30bc002301890008c2534002306770008c1ffc002304850008c11cc0023047d0008c25440023094f0008c166c002306930008c11e400230011003ac1a0400eb01a3003ac1a3400eb0157003ac01d405e704970179c359c05e70f6b0179c492c05e70f610179c1f6405e7123d0179c104405e70e0f09044068e05f612ae803ac004400eb0681003ac11e400eb05cf003ac252c00eb0713003ac30bc00eb0189003ac01d40347003500d1c3ba4034706f500d1c377c0347067700d1c1214034706f300d1c11f40347094f00d1c25340347069300d1c252403470d9500d1c28dc0347015700d1c3a6403470dbb00d1c3474034701a30179c427405e702f301aec2b5c06bb07d901aec132c06bb123d01aec104406bb0f6101aec383c241101a383838068e1a7601a3849d8068e127e01a384a18068e137a01a386e28068e129201a386ca8068e146e01a384a28068e128201a3849e8068e131201a382cd8068e0d2601a3830e8068e243201a386568068e0d2e01a3825a8068e0346035d870c80d7612c6035d878380d760742035d823380d760822035d81ad841f20687015701a1c4afc068706ff05e740cb6129e032d84a580cb6006e0a90818fc4b7406990251867780946137a025186e28094604a2031f812780c7e25d20f04801dc05b40077003b084840c36057e030d85c180bfa060b0bfd0182c01cc17a5000584a5800160e860005803380016000a030585fe80c16264a0305803a83eca029b014d0182c06cc038d02ff84a680bfe0ffe0ee080e3c229c038f01c705fc4072e095601cb81e88072e12da01cb80a68072e036601cb86038072e039608a6817ec0bfc1dbd) (ReplayFast.packedGroup 3 0x1ad83ac806b6139201ad8025806b6017e01ad83b5806b627de01ad87ee806b6131e01ad80ea806b60e2201ad83b18273202e3019900b8c252c02e3074300b8c1ca402e3079500b8c1dcc02e3094f00b8c1cac02e301b100b8c1d6402e301c700b8c2fe402e3015500b8c078c02e3020900b8c263c02e30cc300b8c475402e309c900b8c012c02e3071100b8c28cc02e3076500b8c1bec02e3076b00b8c26540eb5007b80d8801ee19a6007b803d805c604120b3480b3c4a3402cf093300b3c24dc02cf093b00b3c24fc02cf094300b3c26f402cf050f00b3c3c0c1bb900c180d880306035e06588033c196c00cf0f6703164016612860059849f8016612760059849b80166129e005984a58016601ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x94f0013c1cac004f01b10013c1d64004f01570013c052c004f01550013c009c035b0e0b00d6c06b4035f021300d7c0824035f099100d7c3304035f0be100d7c271c035f0a3300d7c1d94035f075b00d7c06f4183101ad80b8806b6001e01ad84a5806b60e8601ad8261806b60e5201ad83ca806b60ee601ad84a7806b60e5601ad84a8806b60362) (ReplayFast.packedGroup 1 0x1b01710006c0034004f01990013c252c004f07430013c1ca4004f07950013c1dc4004f))))
def a17 : List (Nat × Nat) := [(2,0x38808003c81a00c20300148090032011), (6,0xe202000fa07903881980ca05102600c005a011), (8,0x3880fe05f02b815a09803f018408002e0100074022007), (26,0x15503881110388140060029010007c032011), (27,0x3b51abcaa81c403e81e40e406a030808003e01d), (29,0x4700c205b01d808003a00c), (34,0xe203f81820ae03f01f40c202e), (37,0x5f010007d03881940b803c), (44,0xd5c1c407903341820ae050027c13a09203e81c405e011), (51,0x4b01c00ce05602a00d80600270134078011), (58,0xe204041fc0f207803800fa020), (61,0x8003e81d00e206b01d80c005a00c), (90,0x2000f2074034819c0b003e01c00dc064016), (96,0x3801980ac03e81c40da060), (166,0x100071034018409a03c01800b404800c), (179,0x7802b012007d03801b40cc010), (182,0x80030816c0b005001d808003a00c), (185,0x8003081600aa05001e008003a00c), (196,0x1da8d5e17809602000f207603901c40cc05801d80e006002d), (209,0x7883341820bb0568248118086), (227,0x10007103601a00a003c01800b404800c), (229,0x6b034383f41ba09d04001c40d006102c00c005a020), (238,0x3b51abc38817c03e81e40e406a030808003e01d), (243,0x2aa07102fa058010007c032011), (256,0xbe82dc10007903a01600780370190080032014), (262,0x70235787102fa07a03581840b805601e008003e01d), (296,0xd5e1c407f024810207e0390184082011), (323,0x3880f206e03681820a90500274132092), (330,0x1fa0db06082ec13a099), (377,0x76a35787102f012c04001e40ec072038816006002d), (381,0x1abc38814007f02480fc0720308104040011), (382,0x1c406082a4132091), (383,0xe203041600a0), (386,0xd003801800a40480200088038018008), (390,0x7101820ae05602a0140090), (399,0x3880f2070827c132092), (406,0xe2047807c02000f8074022007), (417,0x110038818406002000e8044018007), (432,0x7101fc0fc07c03801820a0)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32983a180ca60482032983c880ca602f203298031827b205f30d57017cc24e405f30833017cc212405f3084d017cc0b9c05f30d21017cc130405f304ad017cc255c05f3094f017cc252c05f300e1017cc0ca405f30e0b017cc07d405f302f9019dc24cc06770985019dc24dc06770989019dc024c06770983019dc292406770941019dc087c06770d51019dc06ec1159032984ab80ca61296032984a780ca601c20329833a80ca60d6e0329831380ca60d5a0329836180ca61f0a032980dd80ca6046a0329810f82fb206230b910188c255c062309510188c253c0623094b0188c28e40623073d0188c1d2c06230ca10188c3a4c062301910188c07ac062302250188c0c4406530cb30194c2fb4065309470194c365406530a370194c485c06530329019dc1b9406770687019dc1b5c06770095082540ca600d60329860680ca6094a032980a480ca6195e06da8188c3284062303030188c1ba4062306e10188c1a64062306ef0188c01ac062301490188c025425a90303878d80c0e0c1e0303837380c0e00c20e8e8020c1304008304a90020c255c008309510020c4a34008309330020c24dc0083093b0020c24fc008309430020c26f400830dc50020c0104060703c90181c10f40607043b0181c2dfc0607090b0181c0c44060703030194c3c1c065304f30194c151406530065070c40c0e12ae0303851c80c0e1bee030384a580c0e06060329829f80ca60a020329877980ca60a42032982a180ca600da0329804880ca603760329811e80ca600ca0eb68181c252c0607073d0181c28e40607094f0181c382c060702310181c32cc060703030194c0894065312fd0194c27840653051d0194c024409f50311894680c4612ae031184a780c461296031186ab80c460a560311829480c460a660311827380c460a320311829880c460a4e031186fc80c4601c2031180dd80c46045e031180bc80c460286031188fd82f8a008309570020c3484008300410188c0c44065305330194c382c0a610311894680c4612660311849b80c4612760311849f80c461286031184de80c461b8a031184ab80c4612960311873080c4614720311839e80c4619420311807a80c460606031180c880c46044a0311878080c4606220329874780ca61e0e0329829f80ca60a42032980dd8432a0623053b0188c151406230d17028e4010612ae004184a78010612960041802080c4614720311839e80c4619420311818180c4625fa031182a280c460a82031187e28150a060712ff049a4010612ae004184a7801060a5600418294801060a6600418273801060a3200418297801060a62004180dd8010600820303811a8479a05f304a9017cc20cc05f3084d017cc212405f304ad017cc256405f3094f017cc252c05f30d41017cc24fc05f30943017cc26f405f3128d017cc49ac05f30063017cc25fc05f306b9017cc1a9c05f30671017cc365405f301bb017cc0b9c05f3095f017cc348405f30743017cc251c05f30f51017cc08ac05f3022906de40b9e24be02e7821d80d8a05cb12dd0172c254405cb121f0172c488405cb1309058240a4e0fee029385a980a4e14ea029383d380a4e0f6e0293816180a4e078a0afe8141c2534050702830149c4b74052708910149c20c4052709510149c2ec405270df50149c0a4c05cb0d9d0172c30e405cb07a70172c4c24243d006984a8801a613c60e76802dc27d40a59004f88d88013e2366004f877e8013e009e0f008029c47ac00a70ef70029c014c1ddd005586a78015612820055849e8015612720055849a8015600aa005b82e98016e00b60ef6802ac01a400ab0055030840b4607920c288146c2c04051b028d058140b3e157a02cf850680b3e095602cf870280b3e18160dee815ec2564057b035104ab40ac6099e02b181de80ac619fe02b1873980ac6056209568157c4944055f02e5058d409a604d20ba68155c184c055705c50155c481c055709690155c37140557092d0155c26f4055712350155c250c055709330155c24fc0557093b049b40a96106602a386ca80a8e146e02a3881b80a8e239202a3849d80a8e1b2e02a386cd80a8e126e02a384b480a8e126602a3891a824b2054308d10150c089417d90267822482dc2042b0933010ac085404cf07e10133c298404cf0a7b0133c0c4404cf030f0133c223c04cf08750133c099c05430c670150c49e4054309890150c3c9c054307970150c24f40543080f0150c44ac054311270150c354c0543121d0150c22fc054302cf0150c3994054308330150c210c05430b2f0150c1fdc054307d30150c287c15d9026782678099e099a0267815e8099e243e026788968099e0f5e026781b28099e0f620267849e8099e243a0267849c8099e05a2026784c38099e101e0aec810ac200c042b07ff010ac3cbc042b1279010ac255c042b0acf010ac3dd4243d01b380d983d9a039b035900e6c4844039b046b00e6c257c039b094700e6c073414bd019383bb8064e03260e288109c205415d500a584a8802960e9600a587498029601ee00a5871780296014a0213879a813e2041307e50104c1fc40413032904c04071613ae01c580e28300a040b07f70102c1fb4040b02af05a94080e0fbe0203843182baa03ff026700ffc48f415e101df819d8288a03b7081500edc0be413f501bd83c9806f60eee0bf48062c1c84018b07230062406de128201b7897b806de1b0a094480d8c08dc182901af83f7806be0ff201af818182bea035b0adf0502406661582019984a880666129a01998501806661006131c80b8c253402e3043100b8c4b5c02e3095100b8c35ec02e30d2700b8c38b402e303dd06bb4052e129a014b849d8052e1a82014b849b8052e1a76014b84f18052e0ffe014b84998052e1a92014b89368052e24d6014b8173829e2017f0a0d005fc28dc017f0def005fc3654017f0e1104af4009e16ea002785b58009e10fa0ae28006c1e54001b09510006c253c001b01b10006c1d64001b01990006c0034004f0fbd0013c229c004f00bf0013c084c1825) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27982fc809e60452027983a183d4204db06c50136c17f404db06b90136c1a8c04db06c70136c1d0c04db02410136c05e404db0063088a401060f3a004183cf801060f2e00418401801060fe6004183fb801060fce004183fd801060fa6004183eb801062542004184ab801061296004184a880106069a004189818010610660041814c8010611420041858280106095a00418484801061092004184268010608f6004181368010604f2004183d9801060f760041819580106165a00418189801060922004182548010609820041802080b9e05ce02f984cc80be61a4202f985aa80be627c602f9842d80be610de02f9864880be618c602f9818880be605f20329836280ca60bfa0329835c80ca60d8e) (ReplayFast.packedGroup 2 0x8ae1296022b8136808ae0456027982fd809e60cea0279835b809e60d4202798313809e60d8602798031809e60e7e02798049809e6046a027989b6839020457094b0115c253c045700e10115c382c045701f50115c09e4045706b50115c08ac05cf079101db409e6045e02798031809e61152))))
def a18 : List (Nat × Nat) := [(6,0x71010007d03c81c40cc06502600c005a011), (19,0xfc07803901b80d0066831015808c), (32,0x1e40c005f02dc14009f04c825812a087), (39,0xba409e04e0260120021), (41,0xba409e04e02600c2021), (42,0x38019809e04c0130082021), (45,0x3e41e60e106c0240080010), (52,0x3880f9070830413a040), (82,0x2fd07102800f2067030015e0a804902000e204e02080f8076038), (95,0xd621c403e81e00c0020), (98,0x4e817407a01f00f0076023), (165,0x197038804001700a003c01c), (184,0x1c407f83f41f209e), (201,0xd6207103501a408a029), (204,0x1c4070837013a099), (214,0x2000ff07982f813c01e), (215,0x1ea0f107402a414c091), (216,0xbf01fc0f407903b01b808203e), (217,0x4b00e204d01e00b4052011), (219,0x32f87140b4056), (222,0x5e010007903b019408a038), (226,0x10007103701a009a03801800a404c024), (230,0xed6178070830417c0bc05c02c014008003f81a00ce038), (237,0x1820ad055029012208c), (239,0x3b81820b005782a813e08e), (255,0x79039819a0bc05802b4154091), (257,0x1ca0c505e02c015a0aa), (258,0x1820a504c8258122088), (260,0x1978c6a0fa05f02a814a03a), (265,0x1d80c105802b41540a4), (266,0x5d12aa87141d80be05d82dc150096049024011408802400b8058018), (277,0xe203f81f80f807003201800ae05402700ec05e02c0100022008), (307,0x3f41dc0ec07583281760aa), (308,0x37019a0bc0568274134094), (321,0x7101e60bc050027c13a099), (326,0x1bc0b7050027c13408e), (329,0x7082e014e0a5050026412c090), (336,0x18008003f81d80dc05e02080f8060020), (337,0x76a2aa87141aa092), (338,0x1da8aaa1c507903681ac092), (341,0x15541f00f207802480f0070), (343,0x8003c81e20ec072034015e0ad), (344,0xe284001fa0e106f035c19a099), (350,0xe283381620a1), (359,0x6b10b003741ac09d04001780b0050), (360,0x3e41ce0d00678324132088), (370,0x1c407d02f014009f04b024810c084), (385,0x2f016007f03e01c009c04001f80fa07602f0160082011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b8582809ae08f6026b8135809d604ee0275813a80c0e0f8a030384ab80c0e1296030384a780c0e12a20303853180c0e262a0303803680c0e09520303813180c0e16aa0303841080c0e094e0303850880c0e08aa0303822980c0e0656030385d780c0e093a0303840780c0e04a60303813680c0e03c60303835680c0e0cea0303832680c0e0bf6030380c680c0e0d6e030380a480c0e01ba0303804780c0e00ee0303898c844f203c7095700f1c253c03c7094b00f1c061c03c7074300f1c1e4403c701e30181c0374060706710181c19b4060705e70181c0904060701530181c018c188901e384ab8078e129e01e384a58078e03c6030382f980c0e0d4e0303833880c0e0d3a0303893f80c0e0c92030380a380c0e011e0303803b80c0e2632113c80f1c090403c7017d00f1c07b403c701e30181c0794060702f90181c018c060705e70181c49a4060705e30181c023c060700770181c4b0c06070a1d049540be600e602f98747817ba030f06b500c3c17e4030f06ab00c3c1a7c030f064b00c3c018c030f014900c3c01cc030f0187073d409b612ae026d84a8809b6129e026d84a5809b61472026d839e809b604da02f9803580be605ce02f9812480be604aa02f9874980be6032202788173c01ac05cf09570173c252c05cf073d0173c28e405cf02970173c1b7c05cf060d0173c1a5405cf06670173c052405cf00950173c003c18910297803580a5e12ae0297851c80a5e049e029788f680a5e03220297860680a5e1c82029780a481b2204db09570136c252c04db073d0136c28e404db09510136c253c04db02570136c095404db06870136c1b3c04db06d70136c181c04db06630136c025404db01470136c018404db000f06244095e0cc20257836a8095e0c0a0257804e8095e001e025780308285204ab0f1b012ac090c04ab01eb07494094e12ae025384a58094e01220253851c8094e0e7a02538129809560a82025582a1809560a3a02558286809561e360255812180956011a025580f5803da04a709570129c252c04a7073d0129c28e404a709510129c253c04a70253012ac151c04ab04f1012ac14dc04ab053f012ac148404ab0513012ac019404ab0143012ac023425a9025381248094e01ea025380c88094e03d60253878d8094e09de0253803283a3a01eb09e1007ac322401eb0065007ac139401eb008d02714024612ae009184a5802460a5600918273802460a5e00918293802460a62009182948024602f2009181208024602fa009180a18024603da0c0a8036c200c00db0c9f0036c29d400db02e50036c1f5c03690041890f8010624420041814b8010612a20041841980106099e0041841f80106106e0a74800dc200c00370797000dc1e7c00370041000dc2d4c00370a75000dc11d400370253000dc1edc0037125b000dc095c003707b3000dc0954003704a9000dc3ffc003704ad000dc2c140037084f000dc3a7400370da5000dc20dc003703c1000dc20d400370839000dc133c0037094f000dc254400370a63000dc4c5400370317000dc0c8c00370321000dc0c4c00371215000dc13040037048b000dc006c00db128d0036c028c00db018f0036c024400db0d570036c14ac00db052f0036c13dc00db006d029340246129e009183a78024612a2009184a58024614720091839e80246012200f582a0803d609de00f58124803d602f200f58032803d6181200f580c8803d201230f1b0048c090c012301eb0048c278401230c890048c125c01230b470048c08ac012300650048c147401230091027d408ae09ca022b804881382031f050100c7c151c031f053100c7c150c031f04f100c7c14dc031f024f00c7c0694031f006500c7c3224031f01eb05a74028e16b600a382298348200db01a50036c252c00db02410036c1e4400db017d0036c3efc00db01e10036c37e400db0e750036c125c1e65001b82608006e129e001b84a88006e0642001b81918006e1296001b82568006e0456001b81ed8006e08b2001b82298006e1442001b85d78006e0146001b86ab8006e0036006d80368063e031e026d8031809b624d6026d82fc809b60bde026d82ee809b61bf2026d8120809b60f22026d80d283efa00db06710036c1ad400db061f0036c1a7400db07910036c069400db00930036c01b41f39018f80c7809b600e6026d834f809b60bde026d812083a3a031f018f0136c07b404db017d0136c189404db06730136c1cfc04db00930136c01b417f5017d83a1805f60482017d83c88305a01f3073f007cc024c01f3006d05fd401ce02a600738458801ce02fa0e40800dc17ec00370675000dc1adc003706a1000dc189c003706ad000dc006c00e700630039c054c00e700930039c2f5400e7007307af4028e129e00a384a58028e147200a3839e8028e0e9600a381738028e04da00a38051803e6049e00f98343803e60d9e00f98303803e60c6600f9804a803e600c200f9807c80be6020a0f5e8051c1cf4014706370051c1b94014706950051c1b4c014700a3017cc01ac05f300f9017cc04141ebd02e784a780b9e0e9602e784a580b9e0e7a02e7851c80b9e12a202e7817380be6048602f9812480be60d9a02f9830280be60d0a02f9831880be600c202f9804a80be6258202f9808283d7a05cf0e930173c03f405cf01910173c07ac05cf0f1b0173c0b9c05f3006b017cc01840c0902e7813c80b9e0daa02e7836680b9e0d0a02e7831880b9e00360f80813cc390404f30e8f0300408ae12a2022b84a7808ae0646022b818b808ae14c6022b84a5808ae095a022b8909808ae1a42022b8115809e614720279839e809e6194202798749809e60322027980f5809e6044a02798136809e6196603028136c28e404db09510136c253c04db094b0136c1cf404db0e930136c064404db01050136c09b404f302790173c01ac1c810279851c809e612a2027984a7809e612960279839e809e61d2602798372809e60d0e02798319809e6012a00ac8136c1cf404db062b0136c19fc04db00a30136c01b417f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x91826080246003600918401802460f32009188228024604b60091812c802460f4e009183d4802460faa009182678024614ea009184a580246129e009184a88024614c60091898a802460952009185aa802460ffa0091841080246093a0091840980246101e0091818a80246062e009185828024608f600918140802461422009185d28024608b2009185a180246092e0091813c80246031e0091804880ca614720329839e80ca60622032982a080ca609de0329829e80ca600ca032980bc84bc206230f1b0188c090c062301eb007b409e6129e027984a5809e606220279851c809e60e7a0279813c80ca6052e0329830380ca60dae0329833180ca600c20329800782852052f006b014bc0a5c065312f30194c18dc065306df0194c1b4c065300fd07c0409e612960279839e809e61472027984a8809e6129e0279812a809e604ae02798035809e6049202798979809e6032202788188c252c06230d410188c24fc062309430188c26f4062302750188c061c062303030188c1acc062305f30188c1a9c0623061f0188c1a74062306490188c25fc0623095b0188c051c0623000f06e040c0e0482030380be80c0e03da0303817c80c0e00c6030382f780c0e0bba030388f28178a04eb0627013ac1b0c04eb064d013ac17ec04eb06b7013ac1a8404eb073f013ac1c9404eb000f013ac018c04eb01a50182409ae108e026b8256809ae08ea026b8260809ae0036026b8401809ae243e026b823b809ae0082) (ReplayFast.packedGroup 0 0x246108e009182568024608ea))))
def a19 : List (Nat × Nat) := [(13,0xf206002f816e0a004f826412c087), (32,0x3c81ac0b8050027c13609904b024810c084), (54,0xe2037c1b00d605b828013e09904b024810c084), (57,0xb001f40c205e02c0124040011), (72,0xf807b83d01e40e006f830017c0b7053028013e09904b0248112085), (81,0x1fa0fa07c03dc1e80e006f83701800bc), (122,0x2800c005d82b815809c04802000c204101f00ec070010), (124,0x4a006e02f0148090022008), (190,0x5e00fa07903b01840b0037), (195,0x3e01c00ce064030015809c03e81e00bc058020004401c008), (241,0xf807003381900c005702b013808604201f40ec05e02c015008003c0088038014008), (277,0x5702a013809002080c4038010), (297,0x3f01f00e006703201800ae056027012007602f0160078010), (298,0x17607d03c81d80b004101f00ec070011), (299,0x7101f00e006702b01380780300104022008), (309,0xf807b83d01e40e006f83701800be05b828013e09904b0248112084), (310,0x7e03e01c00ce064030015c0ac04e01d80bc05802080f0022008), (314,0x3f01f00e006403001580a804e01f0080037018004401c008), (331,0x1f80f806703201800a803e01840bc05802080f807803b01c00c002200e), (371,0x7e03e019c0c806002b815809c03e01840bc05802080f0022008), (380,0xb0032018009c04001f40c205e02c0100040011), (385,0x1900c005602a013807d03c81d80c205e02c010006e011), (392,0x18007d03c81d80b004101f00f0070030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa983cc802a6208a00a9812c802a60f4e00a983d1802a6242a00a9824e802a6102600a9818c802a6101e00a9818b802a6160a00a9823d802a6050200a985d2802a6142200a98171802a616be00a98265802a6015200ab8055804060202010782958041e0a820107827d8041e0a6a010782868041e1472010780d28041e01320107839283f2a0203094b0080c0404020f052f0083c13dc020f05270083c141c020f07430083c321c020f01a50083c1c94020f01e106024040612a2010184a78040612960101851c804060e7a010180808041e13c2010786448041e00ca010782708041e013204e28080c0644020301eb0080c09dc020304e90080c13bc02030c870270402ae0a0200ab82a3802ae0a6200ab82a1802ae09e200ab829b802ae0a2600ab8032802ae034a00ab804c80e2a015304cf0054c252c015300a90055c02ac020301010083c189c020f064d0083c026c04e9010184a3804061b2a0101851b80406128a010184a080406127a0101849c80406129e010184a58040614720101839e80406261e02968055c251c01570d950055c28dc015709450055c25040157093d0055c24e4015709510055c253c0157094b0055c1adc015706330055c1b3c015706e50055c28e40157073d0055c3a4c0157130f0056402a6099e00a984a8802a6129e00a984a5802a6015200ab86f7802ae128a00ab84a0802ae127a00ab849c802ae01560101851c804060e7a010187498040604ae010189878040604aa010180808041e01fa010780828041e041e010786fd8041e03aa010789358041e00c2010787c18041e1efe0107889e8041e1b4e010782528041e20da0d4c8055c187c015701870055c1a74015706490055c1cfc015701a50055c026c01570b510055c0784222500a984a7802a6129600a98054802ae1a8200ab80c3802ae127e00ab83a1802ae0f2200ab8181802ae03aa00ab80e9802ae128600ab83c5802ae0de200ab84ad802ae12f600ab80558041e00c6010780bc8041e1d1e010780c58041e03da010781088041e1efe010788898041e1a46010784ea8041e12de010780fb8041e0eea09d08055c17bc015705dd0055c47940bc500a984a8802a6129e00a984a5802a6147200a9839e802a61d2600a98035802a6032200a9813b802a600e600a98606802a6029205fe8044c200c011300910044c006c0113018f0044c09ac011302630044c2d54011308370044c133c01130a630044c0c4c0113048d0044c4c54011309510044c253c0113094b0044c129c011308210044c12a4011304750044c487c011300410044c11dc01130b050044c11ec011312650044c49140113124d0044c1ef4011307c50044c2bfc011302c30044c0b14011312150044c40c40113049d0044c204c011300a90044c022401570a390055c1cf40157026d0055c02ac020f010700cdc01ac0337024900cdc3a4c0337019100cdc09dc0337007300cdc30340337014902ff4041e12960107839e8041e1472010784a88041e129e0107812b8041e0486010780e98041e1d260107807e8041e020e019b83298066e0bca019b831e8066e24ea019b832d8066e00c2019b804a83782020f094b0083c1cf4020f0a390083c2544020f094f0083c3a4c020f020f0083c0424020f010700cdc03f40337009d00cdc3cfc03370f8900cdc411c033709db00cdc3e3c0337127700cdc19f40337006107c3402ae05ce00ab8303802ae0d0e00ab836b802ae0cc600ab8030802ae001e00ab804a82852011300890055c1ab4015706750055c1934015705fb0055c0634015706b70055c1a84015700dd0055c023c015700770055c018c0157131907c3402261a820089849f8022612860089837880226030e008980f18022603aa008980e9802260e86008983c5802260156008984bd802260112019b82f98066e0d4e019b83388066e0d3a019b893f8066e0c92019b80078066e011e019b803b8066e028e019b898c82fba011307910044c09040113008900cdc178c0337064700cdc190c0337006300cdc05e40337014900cdc3ab403370fb500cdc445c0337019b0105c25bc041701f701a2402260112020b82f38082e00c6020b80078082e1f6202f88044c023c011300770044c2f64011300890105c082c04a70f890129c3c6404a70f450129c0d1412dd00a984a7802a6129600a98129802a60f1600a98055802a60152031584ad80c56062a0329877f80ca60a560329827380ca60a5e0329829880ca60a320329828380ca612820329812080ca603aa032983c880ca600ee032984a280ca61d2e0d84818ac094c062b03150194c151c065305430194c13c4065305370194c14fc065305210194c144c065300650194c050c0653008d096a40c56251a0315849980c56126e0315849d80c56127e031584a180c56137a031584a880c56129e031584a580c5604f2031582a080c560a3a0315828680c5612fe031580e980c5604860315804680c561f6e00f6813cc092404f300f5013cc042404f30191013cc09dc04f304e5013cc13ac04f304e3013cc02341b3102778124809de00ca0e8e8135c200c04d70b2d0135c410c04d70b530135c1fcc04d707e70135c1f5c04d7030f0135c29ec04d709510135c0b9404d712210135c228404d7084100da402461006009180c780246003600918048809ae165a026b8821809ae16a6026b8421809ae0082026b83f9809ae0fae026b8450809ae2542026b80da809ae12ae02e480c7c2094031f082b00c7c3b74031f0b550461402461006009180c780246108e00918048809ae10ea026b8185809ae1332026b84a5809ae07b6095680c7c2284031f125b00c7c096c031f07a700c7c1ea4031f07d500c7c133c031f0a7500c7c253c031f095100c7c298c031f084300c7c2d54031f0317090a40246100600918423802460122018f83fd8063e14ea018f81318063e10720b548048c211c0123001b0048c200c0123009100c7c487c031f004100c7c09ac031f0b0500c7c2124031f027700c7c20cc031f095700c7c20d400d9) (ReplayFast.packedGroup 3 0xab82a0802ae0a3a00ab829d802ae0a1a00ab80468412a015308030054c133c015309570054c33c425410089800d802261006008980c78022601220089813580226011200a9853a802a60fce00a983ea802a6061e00a9892d802a614f6006c8044c006c011308030044c063c011300910044c09ac011302630044c0a4401130b550044c20e4011308370044c133c0113094f0044c254401130a630044c0224015308a10054c496c015303170054c1e9c0ff9008984018022601220089800d80226031e008981358022604c6008985aa80226106e008982678022614c60089818980226091a0089898a8022612a2008984a780226106a00898253802261042008982548022608ea00898256802260112))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10782888041e0a16010782848041e09c60107828a8041e049e010780b18041e0286010780328041e03a208b28080c1d2c0203073d0080c0404020f04ef0083c147c020f00650083c01dc020f008d052e404060e7a010181278040601ea0101808480406044a010180808041e011a10468080c148c0203051b0080c0744125100ab8295802ae0a8a) (ReplayFast.packedGroup 0 0x41e12a2010784a78041e12960107851c8041e0202))))
def a20 : List (Nat × Nat) := [(68,0x3e01e40e006b030017c0b7050027c132096), (72,0x3e01ee0f2070030017c0b7050027c132096), (84,0x7141e40d406002f816e0a004f826412c092), (85,0xe203f81f00e0067030015c0ac048018002000e), (128,0x3f81f00ce06002ec15c0ac04e02400f406102080f8076037016809802000e), (131,0x1c407f03e019c0c806002b815809c04801e80c205e020809802000e), (199,0x1f00e005c0280132093), (309,0x1ec0be05b828013e09904b0248110086), (315,0x5800fa06102f016008201d), (316,0xce06002ec15c0ac04e02400fa06102f016008203e01d80e004c010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f00b1c0b1402c702c700b1c2bd402c70e2700b1c058c030f104900c3c061c033706b700cdc1a9c033706b500cdc27fc0d49018786a08061e127e018784a18061e137a018786e28061e1296018784a78061e01c2018788de8061e03a6018785648061e0336018783a18061e03a2018780808061e0f26018781148061e030e019f86668190a033706c300cdc17e40337006307054058e041e01d480a3c1234028f04c500a3c02ac028f094b00a3c253c028f00e100a3c2544028f047500a3c1124028f014700b1c1d2c02c7016300cdc2bfc03370c6700cdc2dbc033701ed00cdc0864033703e900cdc21c40337006b00cdc08f4033703b900cdc2684033704a500cdc03f40337022500cdc39ec03370bd500cdc040403370095031f4058e091a0163823a8058e09060163812f8058e058e016384ee8058e03aa016385bb8058e080a020e80a3c1234028f00ab00a3c252c028f094f00a3c0384028f047500a3c087c028f025f00a3c0b1c028f09dd00a3c12c4028f0b7700a3c12e4028f040500a3c103c028f016300a3c1a74028f067100a3c1a9c028f06b500a3c1ac4028f014700cdc06ec0337019f00cdc08cc14c9016380708058e02c6019b83258066e0d76019b811c8066a02c7104900b1c038402c7023500b1c066c02c705e300b1c190c02c7064500b1c058c1d05021f84a58087e129e021f80708087e091a021f823a8087e15fe021f86338087e16de021f80f68087e0432021f81f48087e10e2021f81dc8087e094a021f81088087e0202021f810f8090e030e0243831c8090e0c8e024387c281852042306250108c19cc04230093010840406046a010180e8822a20157094b0055c253c015700e10055c2544015704750055c02ac020301070080c04040487025f0121c13dc048705190121c141c0487008b08374078e098a01e382468078e12a201e384a78078e129601e3823a8078e03c6024381bb8090e04be024381be8090e18ce0243842a8090e10b6024384388090e262e0243862b8090e03ee024385b78090e07720243810c8090e0156024381208090e01c2024380808090e09ee0243828c8090e0a0e0243896d841ba020300e10080c1cf40203023d0080c0404048700f50121c14440487050b0121c08940315024184a780906129602418299809060a0602418291809060a2a024187b5809061472106e810cc253c0433094b010cc07b4043302190120c3dac0483021d0120c28e40483073d0120c01ac048312f30120c03f404830e990120c2f5404830149036e40876129e021d84a5808760c52021d806e808760c9e021d8837819da0433094f010cc252c043300e1010cc083c04330d57010cc4b6c04330939010cc084404330235010cc0744043308a9010cc0864043b021d0120c37ec0483126b0120c018c0483113d0120c3a64048301490354408460c4a021183398084620de064a8107c252c041f094f0107c0384041f09510107c1cf4041f006b0107c08f4041f0acd0107c3a4c041f02250107c22a4041f01d10107c257c041f0d950107c28dc041f12170107c1b64041f01bb0345407b6129e01ed84a5807b61bde01ed84a2807b6128201ed849e807b6127201ed80f68083e1472020f812b8083e261e020f81058083e046e020f80e88083e0776020f8112822a20417126f0105c1a24041706350105c3e340cc901f7820882bb203db094b00f6c1ae403db061f00f6c19c403db06a700f6c1ad403db00dd00f6c074403db01bb00f6c3e1403db021f04564078e091a01e384a78078e129601e3823a8078e100601e382418078e1f2601e3857f8078e1b4601e3815d8078e058a01e381638078e10ae01e382588078e192e01e384318078e171e01e380838078e03a601e380ea8078e0d7201e383388078e0d4e01e3835a8078e0c9201e3806e8078e03a201e380dd8078e011e01e388238078e043e08ac80eac095c03ab01d500f1c18f403c7065b00f1c199403c70095082540756129601d5839e80756147201d584a78075603aa01e380f1807b60d1201ed86d7807b60cfa01ed811b807b6031601ed810c80ab203c7009d00f1c253c03c7074b00f1c252c03c7073d00f1c28e403c7007700f1c412c03c70a5d00f1c01840c1101d5804e807560e9601d586f7807560c0601d5868e8075600c201d5803b8297203a7094f00e9c252c03a701d300eac28e403ab073d00eac01ac03ab01d500f1c027403c712f300f1c03f403c7010900f1c39ec03c7104700f1c052403c70153033d407561a9601d5849b80756127601d5849f80756128601d580ea8078e047a01e381278078e0dd6025080eac352c03ab093700eac24ec03ab093f00eac250c03ab006b00eac075403c7095f00f1c19a403c7063f00f1c197403c712ef056640756129601d5839e80756147201d584a880756129e01d5874980756032201d5885e807560c7601d5832b807560ca201d5804a8412a03a7094f00e9c252c03a700dd00e9c074c03ab019b00eac178c03ab064700eac193c03ab064b00eac190c03ab006300eac052403ab01d100eac058c116501d386a08074e127e01d384a18074e137a01d386e28074e099601d380ea8074e168201d383628074e0472120680cdc074c0337014900cdc061c03370d4100cdc24fc0337094300cdc066c03c7095f00f1c19cc03c706c500f1c4bbc17d500dd84a780376129600dd806e8078e01c2067680cdc066c03a501d5826580756049601d5811a80756168206bc80e9c350403a7093f00e9c1abc03a7097900e9c1a6c03a7066f00e9c17c403a7104f00e9c054c03a7008f00e9c018c1c7d019b86a08066e127e019b84a18066e0292019b80c38066e0316019b84a48066e0bfa019b833b8066e25de019b803183f7a031701d104944061e04320187810f8061e1cf6018780318061e0bce018780478411a020f094f0083c252c020f00ab0083c041c030f052f00c3c14a4030f051900c3c141c030f053300c3c0374030f007700c3c08d4030f01bb00c3c0744030f0c1500c3c087c17c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x93d00b1c24e402c7093500b1c253c02c7094b00b1c11d402c7048700b1c120c02c7016300cdc097c0337010700cdc38540337018700cdc28e40337073d00cdc0754033712fd00cdc4bcc033700fd00cdc3ce417a9018784a78061e0d720187806e8061e0d46018783278061e0cee018789898411a02c7021901204051e13f6014785768051e058a0147816e82e020157094b0055c253c015700e10055c1314015707fb0055c1204015707f70055c210401570c9f0055c207c015708030055c063c015709090055c12b40157048d0055c4c54015708270055c11d4015704870055c120c015700ab00a3c051c02c7099f00b1c068402c70b9100b1c265c02c7085b00b1c21ec02c70c6700b1c2db402c7) (ReplayFast.packedGroup 2 0x1a184a4806861b2a01a1851b80686128a01a184a080686127a01a1849c80686126a01a184a780686129601a1824380686147201a1839e8068603aa01a1897e80686033601a180cf80686013a01a1804a81902033f12f300cfc03f417a9019b80a48066e02a606ca80b1c252402c70d9500b1c28dc02c7094500b1c250402c7))))
def a21 : List (Nat × Nat) := [(85,0x3880fb07c03c81c00df06b83381940c406002dc15c0ac053828013e09904a824011808904302100fe00e), (110,0x3880fe06002b808003f), (128,0xbf01fc0f4079030817807c037), (131,0xe203f81f00e006703201800ae056027012007a02f009802000e), (163,0x1800bc05702b41540a70520240118089), (177,0xe203f81f00f207803801b00d4067030017c0b705702b013e09c04c824011207e03d017804c00e), (195,0x3880fe07003201800ae05602640fc040018009802200e), (197,0xbf02000fe07a03c813c07c037), (205,0x3f819c0c803f01840a2011), (207,0x6001840a004101f00ec070030010004401c008), (208,0xe203f81f00f207003601a80ce064030017c0b705702b013e09c03f01e808202600c004401c008), (241,0x3880fe07d83e01e80f207003681b00d406703141800bc05b82b81540a705202701320920480230112086042017803c00e), (246,0x7101fc0f807003381800ae05602a013807a0300178022008), (251,0x3f419a0bc05682a814808c), (261,0x7101fc0e005702b015007e03000f8060011), (264,0xf806002b81580a803c010007c03b01b804401c008), (270,0x7101fc0c005702b015007e02000c001c008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9182a2802460a96009182798024600ca0e188047c38e4011f05210047c1394011f051d0047c01941c31008b80458023e0a86008f829d8023e0462008f80dd84b820117073d0045c08f4011712f30045c4b84011702250045c06ec01170cb3029f401de24be0077871c801de129e00778295801de09ce00778293801de0a520077828c801de0a0e00778299801de01ba00778298801de0286007780dd801de00ee008b81178022e02f2008b88fd82f5a0113043d0044c0b1c0625006d84a8801b61006006d853a801b6165a006d83fd801b60faa006d892d801b62442006d803680226160a00898219802261bb6008989328022616ca008981638022610da0c668031c31e400c703c70930401860036006184018018600c20063803180226099e008984ab8022619e2008988578022607ae0089892282c1a00c7034d0031c2aec00c70aa10031c1e6c00c707a104524018600360061840180186031e006180488018604d60061823a8018601120061840f80186104e00618054801861296006184a78018612a20061853180186262a0061818980186091a00618055801860f32006188228018604b60061812c801860f4e006183ea801860f460061853a801860952006187ff8018610820061823d8018611420061819180186062e00618190801860ffa0061825f80186020e006180458018601c2006180b18018602920061813d8018618ce006185b78018610aa006184368018610e2006186268018600c2006381088018e0e86006380e88018e013a006380478018e0c72006382f38018e0ce20063830b8018e00c60fc08047c355c011f09390047c0414011f00930047c023c1a69010586ab8041612720105807080416034a010587a780416046a010583248041620de061e804ec1d0c013b0b6f004ec1294013b009d0082c0ee4020b12db0082c01ac020b10470082c41bc020b01e50082c22bc0c41006b8336801ae02a606708030c038400c3073d0030c1d2c00c300950030c018400d70d930035c03f400d701050035c042400d7009d0035c411c00d70cd50035c003c0bb50061804a8018600d600618030806060bd6018182ef8060620de05e4804ac025403030d590987403f61b2600fd807e82f52013b04a5004ec0ee402a9000f80308003e013a000f8007806061b260181807e82f4a02ab015700aac194c02ab0155032f4055e02a6015780ab819520293094b00a4c253c029300e100a4c25440293018700a4c06040293073d00a4c08f40293006b00a4c3a4c029300fd00a4c0414029301eb00a4c3d3c0293095f00a4c365402930a3700a4c25140293094100a4c24f40293093900a4c4c3c02930dfb00a4c067c02930bd300a4c49ac0293015300a4c05240343000f0328406060342018180c08074e0bf201d383128074e0c9601d380318074e0e7e0fc080c0c355c0303093900c0c1d0c0303023500c0c074403030f4f00c0c0764030301a500c0c026c0303006300c0c311403030e7b00c0c06040c8d009b82ee8026e013605e280d2c0784034b01d900d2c37ec034b113d09354068602a601a180a481a6a030f094b00c3c061c0343064900d0c1a740343061f00d0c1ad4034301a500d0c026c0343072500d0c07441f39018786f78061e128a018784a08061e127a0187849c8061e129e018784a58061e261e0187812b8061e07760187811b8061e03d60f4e80b1c252c02c7094f00b1c038402c7016300c3c14ac030f054100c3c13ec030f053500c3c1434030f074b00c3c0744030f023700c3c0694030f009907654058e1296016380b18061e0a5e0187827b8061e0a4e018782838061e0e860187811a8061e1e9e018783928061e034a018780f08301202c7094f00b1c252c02c7074b00b1c08f402c7016300c3c2684030f006500c3c4bf4030f04e900c3c1384030f1305049a4058e020a016380f58058e1e9e0163827f8058e0a220163804c83352020f09fb0083c0b7c028d008b823d8022e091a008b84a78022e01160107813d8041e05c6010785b18041e020e0163829c8058e0a92016382998058e0a06016382798058e0a8a0163828a8058e034a016381278058e1472016383a58058e01320163803284032020f094b0083c041c02c706b900b1c18a402c705fd00b1c193c02c7073f00b1c018c1f81010784a48041e1b2a0107851b8041e128a010784a08041e127a0107849c8041e126a010784a78041e12960107851c8041e0e7a010789878041e020e0163897e8058e0336019e8083c1824020f06350083c1994020f006107e04022e08f6008b84a78022e1296008b85d28022e18ce008b85b78022e10aa008b84368022e10e2008b86268022e0752008b84a48022e1b2a008b851b8022e128a008b84a08022e127a008b849c8022e126a008b80458041e030e0107851c8041e0e7a010789878041e0416010789798041e25fa0107807e8041e033e0107874c8041e094a010780a98041e077206d08045c253c0117094b0045c14cc011705030045c148c011705150045c28e40117008b0837402ae100600ab8048802ae031e00ab8044802ae103e00ab8054802ae14c600ab8189802ae091a00ab898a802ae12a200ab84a7802ae129600ab8413802ae003600ab8135802ae08ea00ab8243802ae243e00ab892d802ae244200ab8950802ae095a00ab8420802ae121200ab8422802ae160a00ab864f802ae14ea00ab823d802ae24ca00ab8926802ae0f7a00ab83e3802ae0f8a00ab8172802ae0fee00ab83fd802ae098a00ab80f1802ae028e00ab80558041e02c6010780838068604be01a186338068607d201a1855180686094a01a180d08074e0a6601d382818074e0a4601d3828a8074e147201d38045841ba0343094900d0c365403430a3700d0c25140343094100d0c24f40343093900d0c24d40343094f00d0c252c034301ed00d0c061c03430a3900d0c1cf40343130f00d0c4bf4033d018783148061e0cee0187804980872020f04830083c041c030f01a100c3c193c030f067700c3c023c030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7783fa801de102600778407801de16a60077892f801de15fe00778044801de00ee008b82468022e0616008b85b38022e0996008b8045802360a56008d8273802360a4e008d8294802360a32008d8299802360a62008d80a18023602f2008d87ca80236044e0c0a8045c497c01170e390045c25440117094f0045c252c01170a390045c1cf40117008f0045c022c011b00910046c14ec011b050d0046c06ec011b008d09704024604f20091807a802460a6e0091829f8024609e2009180c88024600ca0e848045c15140117027902a5401de24be0077871c801de14c6007784a8801de129e007784a5801de06260077857d801de09820077821d801de092e0077803b8022e1472008b80478022e0116) (ReplayFast.packedGroup 2 0x1de00c200778775801de0152007784a8801de003600778036801de1b4a0077814c801de160a0077823d801de077e00778450801de036a00778484801de095a007781e4801de095200778401801de24e60077871c801de264600778531801de129e007784a5801de00c600778172801de24ca007783f8801de0fe6))))
def a22 : List (Nat × Nat) := [(7,0x18007f02080f007002d00e804401c008), (48,0xf8079030017c0b7050027c132096), (49,0x7c83c81c20be05b828013e099), (53,0x7003201800ae028810005c011), (54,0x7101f20d805f02dc14009f04c8258124086), (59,0x1e40c005f02dc14009f04c8258124084), (74,0x15c0ac0540104062011), (77,0x6002b015009c02000c4038011), (126,0x3000fe05002080f0070030010004401c008), (131,0x1800bc05682a814e0a4048023c118089), (170,0x3c01c00c80560144058011), (171,0x3c01900ac0308144058011)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f84a78023e0e96008f84a58023e0e7a008f851c8023e24be008f871c8023e047a008f8047802460a6e00918289802460a0200918278802460132009180328024601ee009180c8802461d0a053e8047c08f4011f094b0047c1cf4011f0a390047c38e4011f094f0047c3864011f0cb30047c0194011f02250047c1384011f04e30047c026413c10089892f80226011205328046c2544011b080f081e4022e1126008b840981ff2011310490044c03840113072b0044c497c011305310044c3bfc0113052b0044c139c011304f70044c149c011305290044c141c0113022f0044c05e4011301f50044c25040113073f0044c1c94011301430044c302c011309450044c3eec011302270044c2b1c1a6d) (ReplayFast.packedGroup 2 0xfb7007b402460e96009189468024612660091849b8024612760091849f802461286009182a18024609da0091827d802460a1a009186d3802460462009180fa802460e4a0fba8047c253c011f074b0047c252c011f073d0047c28e4011f125f0047c38e4011f008f0048c150c012304fb0048c1434012302310048c32cc012300990048c089401ed))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73d0032c28e400cb0e390032c4a3400cb09330032c24dc00cb093b0032c24fc00cb09430032c386400cb00650049c4c1c012704e10049c138c01270d250049c02640127) (ReplayFast.packedGroup 0 0x24e1b1200f68032c253c00cb074b0032c252c00cb))))
def a23 : List (Nat × Nat) := [(50,0x7560e203f81f20f206002b015009c04001f40cc06102d0158082010), (68,0x1fc0fc07c83801ac0d406703201800ac054027012005e02c0100076037), (69,0x3f41f20bb05c02c8148094), (70,0x1c407d02bc15a09a), (71,0x1c407f03f01f20f207003381900c005602a013807f03b01780b0041), (72,0x3f01c00ac054027012007f03001680ac04101d80e0064010), (73,0xc004001840bc05502080f807803801900c0048020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2582 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2582 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2582 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2582 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2582 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2582 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2582 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2582 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2582 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2582 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2582 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2582 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2582 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2582 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2582 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2582 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2582 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2582 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2582 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2582 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2582 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2582 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2582 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2582 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2582 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2582 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2582 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2582 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2582 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2582 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2582 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2582 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2582 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2582 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2582 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2582 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2582 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2582 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2582 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2582 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2582 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2582 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2582 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2582 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2582 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2582 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2582 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2582 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2582 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2582 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2582 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2582 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2582 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2582 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2582 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2582 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2582 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2582 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2582 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2582 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2582 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2582 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2582 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2582 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2582 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2582 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2582 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2582 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2582 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2582 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2582 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2582 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2582 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2582 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2582 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2582 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2582 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2582 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2582 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2582 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2582 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2582 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2582 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2582 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2582 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2582 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2582 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2582 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2582 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2582 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2582 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2582 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2582 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2582 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2582 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2582 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2582 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2582 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2582 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2582 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2582 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2582 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2582 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2582 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2582 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2582 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2582 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2582 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2582 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2582 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2582 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2582 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2582 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2582 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2582 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2582 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2582 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2582 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2582 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2582 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2582 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2582 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2582 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2582 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2582 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2582 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2582 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2582 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2582 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2582 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2582 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2582 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2582 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2582 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2582 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2582 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2582 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2582 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2582 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2582 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2582 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2582 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2582 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2582 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2582 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2582 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2582 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2582 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2582 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 18, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2582 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9554) : outRef i%2≠0 → outRef i/2<2582 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
  · by_cases he0_37 : i<2368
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
        · by_cases he27_32 : i<2048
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
              · by_cases he30_31 : i<1984
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
                · have h := routePg31 ⟨i-1984,by omega⟩
                  rw [show 1984+(i-1984)=i by omega] at h
                  exact h
          · by_cases he32_34 : i<2176
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · by_cases he35_36 : i<2304
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
                · have h := routePg36 ⟨i-2304,by omega⟩
                  rw [show 2304+(i-2304)=i by omega] at h
                  exact h
    · by_cases he37_56 : i<3584
      · by_cases he37_46 : i<2944
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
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
        · by_cases he46_51 : i<3264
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
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
      · by_cases he56_65 : i<4160
        · by_cases he56_60 : i<3840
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
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
        · by_cases he65_70 : i<4480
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
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
  · by_cases he75_112 : i<7168
    · by_cases he75_93 : i<5952
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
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
        · by_cases he84_88 : i<5632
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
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
      · by_cases he93_102 : i<6528
        · by_cases he93_97 : i<6208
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
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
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
        · by_cases he102_107 : i<6848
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
    · by_cases he112_131 : i<8384
      · by_cases he112_121 : i<7744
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
        · by_cases he121_126 : i<8064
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
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
      · by_cases he131_140 : i<8960
        · by_cases he131_135 : i<8640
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
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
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
        · by_cases he140_145 : i<9280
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
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9554 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9554 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9554 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9554 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9554 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9554 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9554 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9554 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9554 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9554 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9554 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9554 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9554 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9554 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9554 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9554 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9554 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9554 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9554 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9554 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9554 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9554 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9554 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9554 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9554 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9554 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9554 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9554 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9554 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9554 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9554 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9554 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<9554 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<9554 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<9554 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<9554 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<9554 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<9554 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<9554 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<9554 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 22, newAt (2560+i.val)<9554 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2582) : newAt i<9554 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he28_29 : i<1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
