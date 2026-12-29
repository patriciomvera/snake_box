import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x19a468f1a3901319c10121a0cff3950652694664e994964e842042ec0ba907894924e740c81a43ce8653188862126a86322714b772dd8614264e51694064e69394ba029e02dc29d02da29c8a710b6419a219419721648550940498121417e0afc47611bc46e0dd03870dd837509c0261 else (if page < 2 then 0x1ac56f55bd06b55d6846311a049c5ac171509f967d59dd6755abd6a65a9412a5a281265a09680957a54494a64ec34c0df64ab0dd6333d1fa3310cd23314ccc47d8cd948213a233391f93345385957654394a251b93aca4d4184a589572527946a4ea209083b209467a1a251351a21007 else 0x53414d565825c995fe563956654994bd3ae4ec13b961d93bb96fa57e958a54894ba4f1487d21c48757f748797f95fd17f6455d14e452195b653904741190505c2904a5c1e5a7965257d95ae561955e54794b651f942a4f034098aa2ef8bc92ef57682ef0bc728c17005bf46be1acc6b9)) else (if page < 4 then 0x87b222574b9d2d849e12672e2125874a1cd872a1c96f49bce6f3dbcc847a152851a14577cdff27709feb6ebdbb26eb5d17744dca56f2561758898fd63f962764099a163fd628640d9a258b1904668d9da97365cb97065ab960657795be565956e54b94c64f4972a5c095da53065ad4c5 else (if page < 5 then 0x8f99cbf72fa38872f63868e163848e0dbd88e05bd68df9bd58dda3955a760cd57b960257bd65b595a0f183d166859620f683bd66959660f7598e0f08b396678c760f58cda0b988ca0a882ba22b8b9e0b188be29051ed4e18761f894d713634d753c678ce1a187d9e1c861a227789a190 else 0xe642848d8e3648da23658da636b8d9a36a8db236d8cea4688cfe46a927a4b18c1a309926e447912244c912a48c923a249882e20a885a3f88fde3f686ee1b286ea3c6921a4169112415910a0c590163ec804de43790a3e579123fe78f9e418f7e3de7435806605580e60118116015813))) else (if page < 9 then (if page < 7 then 0x3010b572d4cb502d34b482cf0b2b2c74af22b90ad62ad05b716d45b216bc5a8167858b160c54e14fc51d13b56088dcd67468319ff67e59e6678d9c667059a865f196c65859546521931631d8b1624982f5dcd70c55f95274b8123e45690914144f533c10e143414bcb28cc7881b1c4a7 else (if page < 8 then 0x4287ee0ac80ee984260c67459cb66cd98363a58e463858dc5d4d7515d3974b5d1573d5ba56e75b896df5b616c74d113424cfd33c4ce132d4c6d31247551cf47311c646f11a0466116a4431106440d0ff43d90da42d50a43ac0e9f3a48e713994c873208c7f31e8c6f3160c4f3090c15 else 0x8e3e48891f24787d15f417d000016a2d6708c7e1ff8b8e2d0802628c7d7e1308c9212c84ae1298489f297b0deaa7aa5c1d6cc1ab766f99b1423d7263d44eff5a4487761c47ff2edcbac2ed513e5264bb344e549740e4a0b4fe90384e110354e0880350207fd4bd07fc4bbcef339a0e4b)) else (if page < 11 then (if page < 10 then 0x7d09f3a7d0dc987bcd63766923fb8fd5f3368259a78f119fa67b9f0c6dc1aef58e163b58d8fe275f9f3f7ac9eea737def26ed1f464e9def632c5cdd7ada1368ed1f60478d27936bd5493604daa49f5f8458056f392064b087661dd8f5e3d692661db8f56497925615c922a12d84be12e else 0x5d5c00865fc0315bb19ab581d5998b854908a2937967f99f6982a602980660097fa5fd97f25fb97ea5f997e25f697d65f497ce5ec97a65e5976e5d00dc1a01071938f54e55ed528a0e1045064728e5fff0748d176c344087ff95c37cbdf3073fdb6f4d619ef08fd80858e92dd5931ec2) else (if page < 12 then 0x53920e26660cb7682df1110f9d3b682904f7469f3143e976d644da932d88cbc7afa13c7419cfd68aa3f984ddc4671e5a318cdd1d0852527053e59145fbce26335d9755fc197d488c6d6001a0518249bfc6fedb0b90c801038e54eb4b98eef62e9374476111229b885263ed86e6485897 else 0x8cc23327395a0f841216e85b1d607209c7e71f21ea878dd837669bf572064588afd9f00514c9367290337439f4867891f156b84d89835884142418e88e96507c18c787c5590f7c69f197d11f3d24f199c642d9d76435f0d7519edf7c41f377b206557c045ba3b413cb83545528d3e30d)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x605cdb50d442264f981ba06f154255103ed0fcc40910d581949fd28011281da0c081f40c79cd5741e2648ae22fe8815ce86bc208988720ea8c61d596e5e140724a2c562924618cd631c8c654326dd022c61fa04b8131cfb84e2265904e09382583636dd9b64711e25e898a2608b0a32f else (if page < 15 then 0x31ccc9202196ea66693527b055f059aa3277514eca3465f2c7e20f1644907ae0c01073213c84318a8da233554b686ae20d6431aed7885e116e4a2ec578db73763235a8a222876c1db096fc5bf26fddb0a8a1a2de91362dc8b6cd2f0c61efc0ca0bb049d42d01f0231009158b710f0dad else 0x36f45bb3d34f4c42285bd42a0694187a1672565f475b256ca1a646303dc402a982d38d480d49f0c8d7f36a3dc94026818b3c640fc983936117495380c04391895841a0704816107c1b464d24203f9d16e5d651144dd91da5bb989377bd4fd7b65eff46fd60367eca5a46c58f73111bf3)) else (if page < 17 then 0x57459ea6649dc513c05082a91ff747511d7663d1a260d1dc7803deb57c1e3f2666d331893ceb701950001b5c8060a143fd0134d2a33880fa54d81db3894d784e7c410115d11c10843c940fcd7d0751d99089cff62e24b5d497c3d5337112c5fec1d14991040553de47292900d3b20dc0 else (if page < 18 then 0x3d50d1574315605570d1877a210683317f85fb1ef948a22b3862c3b808a83d708c43064a043ef4f304110f7c1ce11342fe35e81d31854990260cd650c2033b0fd8da40c5c61a52446717c15ec0086c2161841f322e493873350a3b20a06a70d0d5fd334040341046622f0861708bde14 else 0x3889d477af5ee27601f277c822dd7cd1f124c915f87c240874d6841c5f2cce63381865103cb797868baf8fc20d8078560a08cc4436f956497ae20ce58c1ee148810927b9560e559444c10dc1328abc240355cd4d49892634cb83d685de174356191a0d843d24941022356618255c502a))) else (if page < 22 then (if page < 20 then 0x766d9325f4147573303fb54b86bb0f08e12196523c9210cc133d0ac607414720f8413151cdf2d55b14ec52b556952b93e76759cce4b09ccd44405b94b4128e3c852aa655991875fdbe266661034b0d0314ac9f1c4b1502e7c75ccb4ac534e84655174acc0c17aad8f6681546f54edf00 else (if page < 21 then 0x49dc4533b3466887ad7cc83689a14c4d9cc8dee3a7214146c01f0c9e08755b330f9da47bb0ca14aece0032e92bc4ffd333546d60c895093f52ad04964654713785ef058c9a04743c307272444245bc4507afd211619d7e9517c07920a43046329ef17c29f2b5f3d357022d1585179f24 else 0x4428c7126058ef5d54c992d8e48d896619f89162448820e3a38ee40c88fa24b91d5d0b7d2a09a34962d91a0998a49edf638b184600efcff4769c42057483fe07783e84b28d0d10303c10ed62df0ee87af067937c3fe905f08acda03fc9e38101e24d0ee52cd1148b734b8cec73b4c6bc)) else (if page < 24 then (if page < 23 then 0x5869f18586c3e3738469b0f386b20dfc3bd665199332a0d3a763947908e1c9b75f12c6373c23659219b47610b990ed01fb0f01d3d4074cca51843357af1da57b1450f071630f7b19ec749762378d603b644562349208dbb0f2149c339521b4f6046149395642d64c0674145be2200c8a else 0x51d14635569efe51b5d482dad5dd2da4cf12921f2e2db0ca77bb40ba5f8d7c97c957c851d9eb11849d3e676c3c32e30bba7c50df4479115d336c03b7bb84241a344000ffd8d9563ccee7ac0d615175f39634243372206a9334c6ba76590cd7c895bc7c20cef7ae40cc48257e4367c3e4) else (if page < 25 then 0x52521c545f0bca7175f35464634941399d330c9e151ed17b6757a19e857625a87fa1f8355235e5901e3776d442c3b7549a36dc6137fa86804e70bb97addd4c83c9e0f72141b6834035691de3677e2999f443d39b04b1d6584a21318a0433765b4b8b4195bf657d8ce10fe164776517b0 else 0x26132a9c4187aedead577cb6a332cb0927380bf3360c947c8538c57795cb7c5d5fb4021f167674dba27b54695521535622c0cd4aacb9a49ad5188de56357e3ccdd32ac0591110d0f7becdfe631953311140663469f136a480c915dccf0017805b020a015908d54d738d462)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x33025d835fe5d897615f697625d897625d897625d897625d897617f1589e5d856b25d840f054b97619df0eca16f9760d1c97625d87b419eb515161c48409b12e04bb87bd4c8b322008d7ebe5d80184d75404d8ec10065d80739ee497604854f6ded826b65d875c9a4275e94900005e91 else (if page < 2 then 0x97625d89760ca397601de77ee5d89760d73976048265dd23b83fe5d897625d897625d897625d89760ade9761edc97625d8976136e33312ee97625d897625d897625d89760b9049865d897625d806e65d897625d897625d89760a3d97625d897625d89760d5556f81d128f0a9f086cb66 else 0x97625d897625d897625d897625d8328a5d82d80bc635b0b0397611d997625d897625d897625d897604489760ca455c65d897618e9891a5d897625d897625d897603b497603ce97625d851365d897625d897625d897625d897625d897625d897625d8976041097625d89760b6297625d8)) else (if page < 4 then 0x97625d89761c4097625d897625d87b465d8526a5d897625d897625d89760d6d891dbbe97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d87bc65d89761036976181597625d89761cc697625d8976159097625d897625d8840dbbd9761ae7 else (if page < 5 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d89760c8d97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d89760cbe97625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d856ea5d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8))) else (if page < 9 then (if page < 7 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897612eb97625d897625d8 else (if page < 8 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d89761cc497625d897625d897625d897625d897625d89760b6197625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8)) else (if page < 11 then (if page < 10 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d87b9a5d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8) else (if page < 12 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else (if page < 15 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8)) else (if page < 17 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else (if page < 18 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8))) else (if page < 22 then (if page < 20 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else (if page < 21 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8)) else (if page < 24 then (if page < 23 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8) else (if page < 25 then 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8 else 0x97625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d897625d8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3101680a4023c406202f008c101880bc023c406202f014e202f0148046080c405e029c405e02d008e202f01680a65e12997847e5e11d9784465a11f968447580ec05e02bec05e02b005f602d015802fb01780b40572908fca4223c40d2031014ee02f013801f701780a404f84082021008e101080740230404201d008e101080740330404201f008c1010807c0338404201f00ec1010807c03b0807c03a0118403e01d00cc7c23b1f08cc7c2231d088e102e808403b6c07601f00df601f00d802ed80ec03a01bec03a01b005db00f8074037d807c03a01bf807403600bae03700b801eb80dc03e017dc03e017003d701b806402fb807c032017c402200d004ef02780bc01f3c05e01f007cf00f803c00f3c03e00f005cf017804401f3c03e011007de01f008803e100e804401b3405a01d006cd00e804401b6807402200d9202900c8026480a4022009,0xa4a0a1d09ef09c1099309660938090b08de08c808b2089c08860870085a082c07ff07d207a5078f0779074b071e06f106c3069506670639060b05dd05af058105540527051104fb04e504cf04a104730446041803eb03bd039003640336030802db02ad02800253022501f701c9019b016d013f011200e500b70089005c002e0000) else (if page < 2 then (0xa204f02480478814409e049c205102781268813c09a011c205102781369c06e02f014009e04a023003a9c0ce03701780a004f023003b3c09e047007e7817c09e047d604f026812f4812408a009b205102481174812408e045a204902381173815c09e047ce04f024811eb813c092047c502a811400b8a055026811714092045002e28194092045c502a812408b41097d042534108fd0422340040010407c03c01c00c004182081020808704102041018e08104062021fe03f01b807ff80fc06e02ffc06e02f00fff01f80ec03ff80ec05e01ffc07603700ffe03b01b80bff810407e01ffe04101f80bff810407e0378203f01b807e080fc06e02f8203f01d807e080fc0760379d84be761299d847e7611d9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6e12f9b847e6e11d9b84466c0b601f00e006e032013005a6c0b603b00f8070037019005a6c0b603b00e006e032013005b880c4052011e203101680478810406202d820310168047880c405a029,0xc340c060bd80baa0b7c0b4e0aea0a860a570a2809fa09cc099e09700942091408e608b80889085a082b07fc07cd07b707a1078b0775071106e206b306840656062805fb05cd05a005730546051804ea04bc048e04600432040403ee03d803c203ac0396033202ce026a0254023e0228021201ae014a00e600b8008a005c002e0000) else (0x3e81ec0d603bfe07d03d80eff81f40f606bbc85c6f2141bc84bef212dbc84a6f211fee06702b80dff81dc0ae037fe07703380dfc81dc0ce057fe07903b80dee2161b88506e212fb884a6e211fb88447f81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffe071037813f881bc0ce04fe206f035813fe81c40da02de206d03280b7681ac09a02dfa07103681ae040f2071034f90348124053c40d2049014f903881a4053e40e2069024f10348194053c40d2067024d8429f610a4d842836109bd8425f61096d842536108fd8423b6108cd84223fc0c205f00fc081f40c205dfa05d0268077e81840ba01dc205d0268077e81840ba04dba05b0268077081740b601df206102c8067c81840b2049c205902b8127881840a2011c205102480478814409e011,0x95a092c08fe08d008ba08a4088e08780862084c081e07f007c2079407660750073a0724070e06f806e206b406860658062a05fc05ce05a005720544051604e804ba048b045d042f040103d303a503770361034b0335031f030902f302dd02c702b1029b02850257022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x6082c415e0adc105f82c415f7e0af055823ec415e0ab047f682c415a0a5ed05682ac14b620ad0558236c415a0ab052f582ec15e0abeb05d82b4157d60af05682aeec15e0ad055f482c4152089e90548294113620a90538226a414e0a5044d882a414e0a5e705b82bc14fce0af054829edc15e0a9053f08304142091e10608284133820a104c82470414209f04cd8824411a089b1048823c1132208f04682273c15e091047e7827c12208fcd056824411b920a904c8226040f2061020c081e40e20418103c81c40c30207d0388186040fa079020c081f40f20618103e81e40e30207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0bcdfc2e37f0b0dfc29f7f0a0dfc2777f09bdfc25f7f096dfc2537f08fdfc2237d0b8df42c37d09ddf423f0207d03d81b7e81ec0b603b,0xa2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a80279024a021b01ec01bd01a70191017b0165014f01390123010d00f700e100cb00b5009f00890073005d002e0000) else (if page < 5 then (0xf1076834419bda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062f683341960c5dd066832c18bd20c90628227a41b20c9062e8832418a089d9068832418b920c70628227641920c7062f3833c1920c7e5066831408b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f01700b00500102020c10508107041620a1020c041820b1050c041820b9050c041820bd020e082f414204180830417a0a1c105e82c41430106082fc083820bf0508106020c105f82870417e0b1020e082fc1620a180830417e0b9c105f82f40830106082fc17b820bf05e8286020ff06082fffc1820bf04fff830417e0afc105f82bc13f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bdf02f01760b20550268075f60bb05580efec17e0bb055fb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059025806dec0b805b82c814c09601b7b82dc14e037f106082c4123e20c105882a7c41820b1056e082c415a091c105882b4153e20c105882bf041620af048e082c415e0a9,0xd2c0cfd0cce0c9f0c700c410c120be30bb40b850b560b270af80ac90a9a0a6b0a3c0a0d09b60960090908b208820853082307f307c3079407640735070506d606a606770648061805e905b9058a055a052b04fc04cd049e046f0440041103e203b3035d032e02ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (0x11a00d89004c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060ff83ec1be0bfff07d83bc1bffe0fb07b82fffc1f60f706ffe83ec1ea0ed8083f41f60f5fd07d83ac177fe0fd07d82effc1fa0fb075fc83d41d20d9f907b83a41b30107c83dc1b3f20f707a8367fc1f20f7073f883bc1da0e9ff07883bc15ffa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0ed0758337c41da0eb066fc83c41d20a9e90738324153f20e907382a7e41d20e7064fc83c41d20e78083841b20d18083841be0d9e106f83641a3c20df06e8367841be0cf04fff83841be0cffd070837419bf20d90648267c41a20cd048f0834419a091f1070834419bc20d10678247c41c20d1067e8833c192091d10678334123e20d10678337841a20cf066f703781a00cf065031811dbe0cf047813fbc1be0cf027ef833c18e04fcf065823c09fbe0cf065813f4419e08f027ef834419e04f,0xbc10bac0b970b670b370b070ad70aa70a770a470a1709e709b709880959092a08fb08cc089c086d083e080f07e007b107810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049004600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x2b013c093016007bf813809303f0073f013809303e0073e013809303c00727012607300e78027012607000e70027012606000e66027012604c00e64027012604800e5b027012603600e57027012602e00e56027012602c00e4e024c04601cfe04982400fc010fc04982400f8010f804982400f00109304801cc021e009304801c0021c009304801800219809304801300219009304801200215c09304800b80215809304800b00212609001180427012609000e00433c18a0c10278114083c506271408901040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f281977c0bfba05dd902ce881473409b92049bf01fde80f6c40635e02fad016d580aea40534e027a5012d080867c03f3a01d9900cc9804e440231e00f,0x91208d6089a085e082207f307b7077b073f070306c7068b064f062005e405a8056c053d050104c50489044d041103d503a6036a0321030b02f502df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x1d00a8017a01900ad600d005c50048017a01cb78b1c0ff81f009303f01e3f01f009303e01e3f812607e039f8024c0e6070fc070024c0f8060f8070024c0f0060e004981cc0c1e00e004981c00c1fc0cc04981f8099f80cc04981f0099f00cc04981e0099980930398133c01980930380133801980930300133f819009303f0123f019009303e01232012607302478032012607002470032012606002466032012604c0247f02d812607e01b7e02d812607c01b7c02d812607801b5b024c0e6036f005b024c0e0036e005b024c0c0036cc05b024c098036c805b024c090036fe057024c0fc02ef8057024c0f002eae04981cc05de00ae04981c005dc00ae049818005d980ae049813005d900ae049812005d6c0ae04980d805dfc0ac04981f8059f00ac04981e00595809303980b3c015809303800b38015809303000b32015809302400b2d815809301b00b2b815809301700b3f812607e011f0024c0c0023cc04981300476c09301b008eb812602e011fe027812607c00f7c027812607800f4f024c0e601ef004f024c0e001ee004f024c0c001ecc04f024c09801ec804f024c09001eb604f024c06c01eae04f024c05c01e,0xd910d720d530d330d120cfa0ce20ca60c6a0c3b0c0c0bd00b940b650b290aed0ab10a750a460a0a09ce09920956092708eb08af0873083707fb07bf07900754071806dc06a00664062805f905bd05810545050904cd04910455042603ea03ae0372033602fa02cb029c026d023e020f01d301970168012c00f000b40078003c0000) else (0x3a41ca0c5eb073f583979c1cbe6093db049eb824f54127c80d4066032018a084e406a032018a0840227e830417b820bd056e082f4177f20c105ce082e4133820b905bfa02f01700b20520253d414bea0bdbd052dc82979415a0a5ad0548296cc1273609397049ca824e4c1172608793042fd03c81d7d81cfd81ac057ec0d604bde067013e502280974819408bdc0ae017ee05902bd50228057e80f403be80b403b0407a01d8203d016fd01e80efd01d8077d01d80b6080f4077e4072029e4052019f204101cc101c80a7c80e406fc80dc05304072037ea015ea039e402bd406798057b01b80ced01480973011d6023,0x7760754073f072a0715070006eb06d606c10678062f060d05eb05c905a705850563051a050504f004db04c604a40482046d04580443042e0419040403ef03ce03ba0399037803570336031502f402d302b2029102710250022f020e01ee01ce01ad018c016c014b012a010900e900c800b400a0008d007900660046002600130000))) else (if page < 11 then (if page < 10 then (0x3fc1e20ef072024e000f807083781b80d0064024ff01f00f5072024eb01380930480237901580a8052824ff81f00e00498204083f00e004982040fa071fe07803bc1d40e60677141ca0cdf90768394178093fe07c03c01c0093040ff03e01c009304081c78a0e5064f141fc0cc064024c0fdc507e033019009303e7502b81580ab049f082e013209304467027812008f045021bf81f80e00498204083fc0fc07c024c102041fc07c0380126081020d4024c0517c0af04f8264126091f1077839019e093ff06f030413e099049ff838418209f049ef028013e0930476282b01500a5049e402a0126090044d54049e082dc082037e605702a014e093b002000c205c027813404001fbe050027c12608ed805c0280132093f507402c01520a6e28334193e80c105d82dc148094b802000e2068027812406002fb801e40e206e03401840a0030b002000c205e02e01400417e03f81e80ec071037018407d0007f03d01d80c205e02c014007c020b001840bc05c02c01400417004001c40d806802800c37817c0a004f826812dc20c105f02f01700b002071409a049fd07a8397f41f20f5eb06582afec1d60abfb075832fbc1d60cbfb07783afb41d60abed075832fec1da0ebef07683afdc1ce0a7f7077839f9418a0a5ed0728297a41ca0a5,0xeea0eae0e4a0e0e0dd20d960d4d0d040cbb0c980c5c0c130bca0ba70b5d0b130ad70a9b0a520a0909c009770955090c08d00887084b080f07d30797077f0750071406b00674063805fc05d90590052c04c80471040d0390033902e202990243022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3581a1c19804cb0009004502181080100050018009da8e7e0f207801c80e15f8114086042002800c004d1065d0640123ab83c80e5c506701038a04e020710175c401d71016dc401b76b07f01fbb583f00f9c50ddbac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff3a898730893717086b0d07f3fc0f47781a8df82d5b4811800c9d61000405a808c04400300117e04001fc0fa06e02f00ec06f7e04001fc0f407602780fa000c105682a4140040bf02000fe07d037017807c03b8003fc1c20dc06783341411c02280f004001d00d001680080038810407c03c01c00800237c08e01fc0fa06101d808003a01a8003841820be05e02c0133100388184052020008803801140038818408203e01e00a4041cc0d6064031c10d0006102f01600a003e010007c03400ef1070830417c0bc0580267f01e209303e01039418a0bc05c024fa41ca0bc05c024fb817c0b0057829811df00c805c0264126088e705f02e016e09301b7141f80e504981f2500ae05602a012606801b80c001100070837019e0c906282c0140091027ff03e01e009304081070417c0bc05c0204063e20c105d82c4126041f90708304132093,0xde60db40d410cf50c9c0c6a0c450c220bff0be90bd30bbd0ba70b820b5d0b450b2d0b150afd0ae50acd0ab50a9d0a850a6d0a550a3d0a250a0d09f509dd09c509ae09970980095c093708f90895083e07f40790073906e20671060005a9054504e104a5042803d20396035a031e02d5028c024302060195011700ce0085003c0000)) else (if page < 12 then (0x71417603bff07883841bc0dc06682838a0f00660320126070fe07e838417809303f010404201fe2024c103fe0eb05f02ec15a0939700f806e03001780a805200ee105b82a01400990498243f81f80f0070024c103d58e060e403c81a80d2029ce057027812608fef07582f81780bb049f1415809303280b38a065026f4037681a80cc064f107203501a20cf0628212d30270039c009c04c024c04201f8083841ba0b804c824fb41d60be05802bc14ddc0be05802bc15408eee05f02bc1540a604766027012008d0450213f81c00df06d035819d9e0be05802bc1540a6c9058028012208e0465e02c015a0aa0520233401900b005402801300910460213880c105ffc03681ac0d405701e005de40ea07202dc1520a7b802000e206e03401340617c04001f40e806c02e00f3ab1c0c0d406603275638181c40de064027fe03e01ec0d406603201680457e04001fc0fa06e02f00ec03fd58e2e0e503f81c40dfd58e060e403f81bc0c804fe8210107903040fc07203874038b81bc09e02ffe07903901c40dc06803201780a805001f00ec0600220094c0160088024010006802800c004fc07003741b40d404e70037c1b40d6067027ba81b40ce065822ba81b40cc065822b5819c0c8063821bf81f00f7073035b901a80cc06401100480140060025ec0e406a0330190045e80e9417c0bc01f00f3a41bc82e01640380196a032705200924d11741bc05ec6c5f905b00db1b17e415c02ebf45d105600b32617e82680357e0b4c12c016e046ed07001836c1b0c1ac056e2c6ed0720193811b641b405a,0x120311e0118a114010d010ad106410000faa0f610f080ecc0e830e460e230de40d8e0d690d200cd60c8d0c440bfb0bb20b690b200ad70a8e0a1e09fb09a5095c090508ae086f082307c1075d071106b8065f0620056304f404ab0462042603ea03ae0372030302b9026e022301f201c0018e015c012a00f900c80096006400320000) else (0x2000ff07d03b81bc0be8003fc1f40f606f02fb7814009f04d025811d900a8048022410c084e805c02c01520a60527c03c01d20e406402a3c01d20e60720320151c00d10670330190090ec05e02c015a0aa0467602f01600ad0520233b01780ad0550290119f80f007683a81c80acf007683a81c80cc0566c02e0132093048f0833c13e093048f502e81580ab04576030415a0a90464001fa0fa0760372000ff07c83d01ce0d805c74107e024c0f95f812601d008803400d69c13c09300f741080830412607c03c7802b012609001880a6b813c093048023f58824f8809303cd6024c12007101880bff012607c0380102e8030414209300c0043a01c0f57838012607902d0166e8030414209300f00425c03e01b80c005e02a008801f880fd078830415fc40498107f41ca0bc05c02a4127fe0f006782f812608e038007b880f907282b4127abc12606a0330193880fd07582bc127c407c839c15e093f907883a81d2093f107503a4192093f907003641260600240063a083c0126070f804981e00d406603274107c024c0f1fc09303f01a80cc064f907502f81780b705782b4127c4057028013e0930487f038017c0af050027c127f20e505e02e015a093e203901900c5049f0037419809c049fc82e01380930208084023c407b02bc152093e283941260900084b009a03c01800b4054024e282dc06ffa0e106f03701a00c10505b024006c010fd07d03c41b80cd060c001fa0fa07a033418a0bc,0x10d6108c10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0ce30ca70c6b0c2f0bf20b9b0b690b1d0aeb0a9f0a560a1a0a0209df0996095a090e08f608aa085e07fa07bd079a075106ee06b10672063505f805bc0580052a04f804af047d043403d10387033102e802ab026f021901dc019f0148012500cf00a000570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x2c008003081780b805802858010006102f01700b00209600f006002d01500900192803400e00600290120022f008003c81d00d005801c4400a0020008803801800888014006001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d0050b802000e206e03401400617004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c00888014006002000880380191802c00e004001900a00223803c010007403401400676833418a0b0050024411ddc0c105d82bc15a08e8003dc1e20ec07382c2000f907b03d01920b88003f41e80ec06e02ee000fd07a037019a0ade105f027c1340960476702b812008f045021bf817e0ba05b02b813dfc0f007783a819c0ae8003841bc0dc0680282000fd07a03b01b80bcf005882b81580a80487402e01600a90530223d81dc0e8073831814dd80dc068033419408c8003e41ec0f406c02e2f808003e81e80d805c8003fc1f40f6077037a000ff07d03d81dc0be8003f41f40f407602f2000fd07d03d01b80bcbd01f80f606a02d00eae014009904b02501112803400c00520260045e010007903b01a00b1c00dd06d035019809cfc06e83681a80cc04e5f02c015e0aa053023bb817c0b005782a814d0007883b81d80e80584001e20ee07603a01a1fc0df06d035819c09efe070037c1b40d604f4b00d803001680a8019b00b804c8258128088d0058028012208e0446802c01400910470232000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e2000ff07b03b81bc0be,0x138a133312dc1285122e11d71180112910d2107b10240fcd0f760f1f0ec80e710e1a0dc30d6c0d150cbe0c670c110bc80b7e0b340aea0aa00a570a0e09c5097c093208e8089f0856080d07c4077a073006e6069c0652060805be0575052b04e10498044f040603bd0373032902e00297024d020401bb0172012800de0094004a0000) else (if page < 15 then (0x38a09e049819403dc5072827812601e93048013c03e00f0025a7064024c09169c1e00930385f02dc15e0a904980db841b00c104c824e000c105f02c0140040e20304083fe0fa07b03b81c20c105f7f837c15c0a004f824c12128038819c06e03001480928007d038810407c0290104001f20f407382f816e093e2830416e0b2057829812d2e02780f806002f015009ae0080038813c09a02f016c7009a03c010007403401488012406002000880380197f03d01b80d806b02500aafe07602f01600ae04600b47c0ec05e02c015c08c016b001fc0fa06102780740236003f81c40c20580278082fc07f03e81c409e03b00fdf80fe07d03b017808203bf907883b81d80c1054c001e20ee074034015bf809303e01a80cc064c806282a01200890434001e20ee06682b4123e20cd05e02b4154091e705c02c01520a40447f83f41dc0de06082ee000c105d827c132040c104f826412c0940446082b413a093048fe83e41d00d8060ff03e01ee0d605b7f03dc1cc0d605b5b02b81500a70437302d81500a70435d02b81580ab0457502b81580ab0457502e815c0ab0457302d815c0a70437c03dc1cc0d605b7f03f01f60da05d7f03f01f60ea06d7f03ec1d40da05d7e03ec1d40da05d4001fc0f406e02f010407c03c01c00c0041840bc05c02c012406002901000440190007e83d01b80cd05e02e01500938003e81840bc050010007402800c9d02e80fe05b01f00ec06401db802000e206c034013c0611c02e00f004001d00a002e3807b02d80f004001d00a4001fa0f4078837019a0bca401a00b005002481180117e04001fc0f4076037017a5c06e01f00c005e02600758010006102f01600a0020,0x1342130512c8127f124d121b11d21196114c112910d3107d10260fcf0f780f210eca0e730e1c0dc50d6e0d170cc00c690c120bbb0b640b1b0ad10a880a3f09f509ac0963091a08d00887084b080f07d30797075b071f06e306a7066b062f05f305b7057b053f0503047903fd038c031c02b80261020a01b3015c010500ae00570000) else (0x1c403f81f4041c407c024c120010c680ae05400dc04f8d8ba20ae05400dc04f8d015c0ac01d80aebf02400218d01820b101700b2e008003881b80ce0490180046000fa071037013406002000e8046000f907a03c01c80d806402e0151f20f0050024c0e006000c702357824f58197438a04c0246ae0e281300917004001f40e206e02680c00236008f044017009e04c825010006102780f806002000f8047c017c09303800d805c028e8007202d01580a80120050018009cf8ddb7e04001fc0dc06b02f00ec06f7e04001fc0fa06e02f00ec05fd58e0617e07f02000fe07d032017809e03e01dc700c204d01e008003a01400674037681fc0de064027f101c80d40640314109e20eb06e033c19a08cafc110045021810804f02480c005a02000880122004f02480c0040011003cb809e03e01d80c005e02d0134400a0030010004401c005ed4703f907382dc1640af04b00da3c05e02780f804001f00b0046fc08003f81cc09e03e8003081780b8050018008002200e0065f010007d03a013408a03c006ff83e41e20ee06803241611e02d813c07c03b010007c01d1002780c004001100600223c05e01f00ec04001f00e805b8811104001fc0ec05e010007c01de00c004001d00d005002200e00600235707140cbbb01b40d606a5f8074039c1700b705802b40518d816c0ae01b00bb5703300997e015802cc680b601b63405700bb430320091b641c00da030016bf41e20e106f0370140091be02000fa07a03c8170079c20cd0608274127f20f406082b4152093e2832015c093035019805dc20ce06082c0081d041fc09303f71427407a01f00f007603700d71415c09302a80bb578380126060fe04f024c08201eed05702b015608a,0x13b513851348130912bd127e1259121a11b6114610d5107f105a101b0fe90f850ec60e700dfd0de50d810d1d0c830c1f0bd30b890b400aa60a4f09eb0994097c092608c2087807fb0797074106dd0686062205b10536051104df0479043a041503f003cb03a60381034202ec02950259021001b9017d014b00e700aa0078003c0000))) else (if page < 17 then (0x1820be0568264122040e7e0fe07e01f80f9cfc1fc0f003f01c3880c1056826412374813809000e0042e9027812001e0085d204f027003c01cf106482b4152099aaa0fc05701f005d5541fc0ae03f00bb9f83f01e007c03855506602b809802ed5e09302d01580a9c406082c0132091e203f41c20c104ce482e0140099049fc83941780a9049fe83e81e20e1066eaf078024c0e16c09303280db880e106082c381808e5c0ae03901b80c803e01b80c005e02d00900380097106802b014009104701b00d003c01c00c005a029bf03f810007f03e81b80c805e02a00f806e0220094ec1a00b004e024411c03c01c008003a01a00c805a3807d03900dc04402000f807403401700900300156c05e02c00f806e026010007c03200ee406a03200dc05e0270090028009e40e204f024810407c03c01780838019a0be05c02b8138060020007e800f006002000e806802200e002df810007f03e81ac0bc04f01f4400e2061018008002200e0047e03c01dc0de06a0320158045fc0fa071030817809a03b0105f80fe07903881b80bc03e01bc780bc03e01d808003e01d0074b80e206b01f00ec06002f0074001e40e206e03280ec05e02d9701b806e03001780a403e00e88013c092030014808002200eb802000e206e0280124082029fa07403881840bc04d01e008220050016808002200e0047101fc0e0060827c1260919401e40920300148090011b80d803b01b80bc05a029fe07d03b018407601f00ed7f04e024c0397004001c40dc06c02481140619c06e03481780a004f0248114060020008803bf815c09302080fc03fc50b803f012608003881b809e04901800b78a0c8057024c0e206f027ee02800f806002f013008002200e0045c00e206e03601a009e0490185c01e008003881b80c204902080a7ab9a1c2fc0f206702000fe03ee203e4123e80e206b01f00ec06002d012006ba01bb438808003f81c40c805e01680a6000e206e03601a006e02f0148093880fe07c83c80fa020,0x16b5166c162d15ee15b11572153314f414b81479143a13fb13bc137d1340130312c7128b124f121d11ee11be11a61101105c0fb70f120e6d0df00d810d120ca20c330bcf0b6b0b090aa70a4309df097b091808b4085007ec078a073306dc0685063005db05a9054504ae046503da0383030702a3023201cc01a9013a00ba004a0000) else (if page < 18 then (0x18d016c0ae054009fc0100071037018409204101f00f0052020f707382f81600af0477f02d815c09e02080ff1b02d815c07f02080ffe81c40dc050024810407c0290104001820be05c02b4140091e807302e016c0b005702a41490006082f81700ad05482838a83f81f807c03881bc09ffc09303881bc0c804fe282f81700b705702a0127bb41fc09303881bc0c802f8003fc1f20e706c0324171a20cd062830415a0a990037014007c03b01780b404001d008803a6c12805b01d807c03701800a404c008a082000e206e0248114060020008803bc010007d03881b80d003801680a4011780b803e01e008003e01d00d0038019d58e0617007201f40f20710370140061b80bc03e01800bc04c02000f805801dfc0fa07903b01780b004101f00ec0710007f03e81d809e03b010007c03a00ed804d01f00ec06002f016809802200e9001c00b4052026010007402200e0044001f40e206e02800f807602f016803a480f006002d01500900400110070032000fa07403081780b605001d80838813c07c02f015008002200e0047a01f00ec06002d015007c03a011bc04901f00ec06e02000f80740333804f026810406e01f00e80680330007903a01840bc05c02b80dc041b807c03b01800bc05a02400700325811c01800b405402000e80680197007c03c01b807c03a01a00c803b800fe07a03b01c40c205c02780838812406e02d014808002200cfe07d038813c07601f00e8046f808003f81f40ca04501e00ee5c06e02780f806e02f01480478810007e83e41780b1054824ff41c80e106f033c182099049f101f209303f81f006001c0047903881840bc0490100064011840b805802780f803e01a008f102000fd07c83dc1c80bc049df023808003e816c07602000eff03e81e40bc04902080ec06ffc0fa07403881b009e03b00fd8410007d03d017004001d00d4d816c04101d80dc04c016c681c407e02e00e2031008c700b803b010007c03a00cf9078830417c0bc0578102fc08003f81e80ae03700fc780bc04101b807c03200eb801e40e206c0278104053000710370124052026008df010007d036015403bc401780b403e01d008ca006e02f01680a4011fa0cd06082b4154091,0x192518e6185c181317ca177e170f16b8165515fe15a5155c150514ac1455140c1382130412861209118d110d109110150f980f1c0e9f0e220da60d360cc70c580be90b790b090a9a0a2909ba094a08e80886082207be075a06f70693063105cf056b050704a5044303df0388032f02d80282022b01d4017d012700dd009300490000) else (0xed67410bf03f81f20cd062830412608003f81b80c805e02a00f806e022fe07003381820a004f824c121c20df06082f81780b004c824f3c17c0a004f824f041520990498246000f907883b81c80d006282c0127fa0f907883901a00c506082e8160093fe07d83bc1b40bafd07c83c41c80d1062830412700078839019e0c506082b41278d02000f1072033c18a0c105f02e015009302780da000c105f02b41520408003c41c80cf0628304152093afc093027807c01e004c680ff07c830417009301b6af0bf824c10007f03081780a805001f008003e00ed6065d0e281840a204fd5e09302f815009e01fc681c506082b815009301f807f58197438a055d5e57e0e2847812605e01f00dc04001f00e803a000c105e02e016002100f8076000fd076038419a0bc05802b412340040018408203e01c00c003b0007e83e81d80e1066f101fe0e10608283e01d80dc06002f01680a401c008c8060827c12208f0260107381600a004f02480c005e02900465e2e882e816c0ae05601a007003001780a401d9a0c105d02b815a0a4048822a020f9067030413e0930488107e01c00c50608280132093ff07e830417c0b80580283e01c00c105f02e01600a00498204083c507083041760b8058028013e093e2e0fe04981bc09e02fcb80ba05702b0057c506082ec15409f049e360b8030415c08c04001c40dc06802801071a04001820bc05802b814004101ff1032813c07c03b01780b401d2e01f00ec06002f016809801dab838a0058003e41e80e706382e2000e206e03401600a004902300c0011f80f907803040820300107e03e41e00c10260104060020d5e170079024c10007d03881900a004f02480c3ab1c0c2e008003e81c40c80500278124061fe0f9070030412606001b6702000dc06102f013c092045018008002200ef207783901820b805b02b815a0ab054f6030415a0aa054ff03f01f20f00608104060020fc04981fc0f807103781925806c01e00c005a0290067403041700ad05481b80a003e01800bc0400110074001f40f4071032814008a03c01874037685c010007103701900a004d01800a6fe08003881b80c205e0248114060020fc07c83c81e00e4066830415e0ad054e3405b02b808203feac7030b802000fa0710370140060029,0x19e81900189d183a17fe17c2175116d41698163515d1152a14e0147c143013d7133012e4129812321200116611021091102d0fe30fa60f380ee20e730dd90d760d120cbc0c660be90b780b2c0aed0aa30a1609a3094108dd08b8086e07f1079b0738069e061105bb052404a7046b040803b2035b02b7024701ba013c00bf00800000)))) else (if page < 22 then (if page < 20 then (0x6283041620a5049824758197438a065d6065d0e281c40a204ffe07e030417c09301d71419e0cd05802b4150093048823b1a04781820bf049817807c02000f807403200ed5e17e072024c10007f03e81b80c805402780fb58197438a05102780472e95f838a110049814006002000e804401dc407002b8126090010f0027813809301080464c0fe06f017eae0e283965c07102780dc06002f014807f1a071425c0c105b02b8150093038813c03f2805b02b815809c04981a005201c88014006001d0088038011f40be05e024c075c0c1c808003f81c80e206e03201780a004f01f00bc02200ed6065d0e28017f81f80be05e024c075c507c83d817c0b7049ef82d815c04101fdf010007d03d01e409a04501e6082e816c0ae02080fc0779781740b6057010407f8d816c0ae02080fc0777804001f40f206802c00e38a0f80660320126078ed06803341900c505802a01260910475f82e0126041018f141a00cd05802b4150093048823b8a0cc06402b012602cbc03f81f80f806402d812609000863405702b0082031b6056024c12004101b00c66c0b603f81e407c03b01c00dc04df00ac04982400f0041018f141fc0c805b024c0f20770357f02d812607903b81a80c9f00c805c02a4132093048f703a41ce0b005782b011c08ae283c01ca0930386483141700b00548298149820bf0498104063e00ae0498104062029f0056024c120041018c001e20cf06283041780b8058024f3817e09302080c6b812609002080c40530007883b81a00c906282f01700b0049f883901a00c806282c015a0a8049824411d5c0ac0498240082031ea07202dc1600a9052024c06d0007e83b01d60dc05802b41495809c049810407be00ae0498240082031d5e5d008f027813809302f015009e03e0100012000f907a03c01c00c806282e0150098049f141ca0e00498183e41ca0bc05d824c1037409301d6af0bf039012608003f81e40e406e03201780a803efd07c82b4152093,0x1677162e15fc15b0156714f6145c13c2137612e9129f125612271202119e111110a01049100d0f4c0f1a0ed10e870e4b0de70d910d450cf90ca20c580bdb0b9f0b2e0ae40a730a3409de096d091708b3085d080707a40767071106d5068c064305d20596054d04cf044503fc0399033502f902b00216018b014e010500e3003c0000) else (if page < 21 then (0x6ae0e285c015808003e81c40dc04f01863405b02b81580a803400ec070030017803a8208003e81e409204501c00c00520248003881b00d004d01e00c005a029008fe03c01da0e70566ae0e281840a204fe204001820a08c01840920290100074033c507f03e01900c105f024c090036ed60ec06e03040f80788003e41ec0f407403801ac0c8062eb032e87141980c8c680b605702a010007f03c817809e016ff07582f815e09301d57e049813c02200f00270033015c09c049824010005002780c005c02000fcf01d80dc06002f01680a403e008fe07802b81260700207f02b813c093020007b8a0fd07c83341820bf05802b41260918003e41ec0f407003201700a90528280127c507f03c01900b605702b013809304801c007c030010007e000ce06082f01700a00498104063c009e04e024c082021e004e024c08202100ff802b015009302080c7e016c09302080e7f816c0ae04981bc06dc20c1058024c08203de1060824c09a0418003c41ca0d006282c3e01c20c104981e0090018fe05b024c08203f01df8024c0f206a0348190053fc0f805b024c0ee06a0327e83ac17c0bc04980eae013c09c0498120082021fc07c03141780b8052024ff01e00c10498204083fa0f10678314160093040df02b8140093048023ef017007c03c01d808003e01d0070032d810004101f00f007003701900c004c01f00cf1709703f812604f01f00dc06002f014803b1a030417e03601775638184b80e206401f00ec06e030017803b841920c104c824e4c0fe040017eae0e281572e871412607f02f813fe81820aa04980ea4c12004f017804001e0049b02d80ec03e01b809802d7402200b804981400600110070033901c009303501980c8060fd07c83041700a4049c001e20cf0628304152093e283f81f00c105f02dc127c5070024c0e2051027ff03e01820bb05c02dc126036afc09302780bc01e004d5e0fc078024c0da02dfc07682f015409301d4001f20f10678314160093,0x16971617158a150c148f1453141413e4138d131c12d0125f122011a01157110b10670ff80faf0f660ee80e5d0d9e0d2d0ce40c9b0c520c160bcd0b840b480afe0aa80a5f0a0909b3096a091408be0875081f07d6075a06c3063605f7056a052e04ff04da048e045203fc03a5033202dc0293023c01e5019b013800ec00a000570000) else (0x55507e02b00f802caaa0e004f018003d740130018aaa0fe07001f80c15541fc0cc03f0132e8027803d74013801cf907903c41d40e98003e41e40f107703901a00cd0584001e40f107703901a00cd05802a7fc1e40ef07202bfc81e20ef07202bfc81da0e606682b6e8169c045748b52022ff07903bc1c80cff2077839019e0af8003e41e20e806c03401700b0f207503981c9fc0f807b835817c0b0057823b601820a004c82581290006082ec1700b0050027f4383380fe07d02f011408203b01c00c005e0208003f81fa0f406f83701820baae04001f40e204f01f00ec06002f01680479f83e01e40f003c01c2e008003881b80ca0500187a03041700b205682a41290007e83e41ec0d805c65c09702e815c0ac03700f806000e88013c09a030010007402200edc04d02280f807603701780b4053fa0f507003581a80a004c8258128091b603b01b807c03b01b80c005e02900f803a000c105e02c01320910206e02f00f806e03001780a404001f00c803af00f807002000f806402c0140070022f017007c03b010007c03a0140075f805602a008203180030817809a04502080f806002d01480832e02e816c0ae05600f807803b01800a403400e88018409a030010007402200ebc05c02680f807803b010007c03a0110077f03ec1d40df05d4400a0041016808003a0110074001840bc05c02800f004001d00d00525c06e01f00c005e02900f801e000fe07d03d01e40b004f01f00e006f2c03e81ac05e02d014f1427407d03580f007603701780abe81c40dc06802800c005202600458010006102e016009e02094012406e03001780b4053fe0f1076033c1820918f018409e03e010007c03400eff07883b01a00cf06082c3e813c09a030016808003a01100763405702a0082031c680b605702b015004902280f807603801800bc01dab838a16004001f40c204f010007c03b7809b02d810007d03c819c07c03801b80cb5707142500b602600c005e0290124b00fa06b01e00c005e02d0126ae0e2814409e011,0x171716d816991674163515f615d115ac157014ff148e1452141613da13b513901354131812b41285122211d9118210e810840ffa0fae0f570f010eb70e440de00d710cf40c6a0c130b8a0b0e0a9f0a6009d6093c08d8084f081307af073206ce065106070596052704d00479043003cc0376030702c8022101a1011600a3003f0000))) else (if page < 24 then (if page < 23 then (0xed6741078839018a0c1054024c102061020fe83e41e20e4062830415e093d5e0e4062830415e093040818408374438a0f80670270126061008803a000ff07c03901820be05782ac1520a7049823b8a11007e033815209303081400600118803341900c5060824c0a004f02400c005a020008803b8a0f00700338126071030013c092011fd07003341820a9049818002200dba057e08802e0126050027812406002000e804401dc50a083c01c00ce06682a413209304801c38a14107c038019c0cd04c824c0fe070e284781fc0f8066830417c09c04982400bc04f02400f804001fa084001f00f0072038019a0c806082c015a0a9049824010007101c00c0041c00cd0608274126091ff07e830412603aa083201820b6057024c12208003c816009803801800a40110007d03e01c20cd06282f01700a8049824411b0007c03841a00cd06403141600a80500260126091bf00f107703901c20c5060824c082031e10570278126091026010405c021a082000f205802480e00600290047c03841900c105f027c126091020eaf04981cfe01c00c50608264126091d5e16004982000f207103081780a002000ec001e40c204d02080c004001f00e804401d6c03e01c00dc06002901180580110006102f017009a030010007402200ec506082a014009904982438a0f807802d815c0ac04981e007c03b01800a78a12e06402b812609003c81c40d206602600f807603000fdf02f015c0ac04980eae807c03b01800bc05a029010007403400c8003e41e20c906282e0160099049f883901a20c50498247f41f20f1072038018a0c10568270127c009c049824008202100863405b02b815803b01480300110007e83d01d60cb05e4001fa0fa07c838018a0c105e0270127c508003f41f20e907203801920c105e0270127f80f9078030413c09c0498104061f20f107703b01d00c1057ff83e41d00e706c030758197438a05e02780f8076030016807c03a0110076b032e974438a0b605401b807c03b01800bc05bc405f82bf58197438a0e5ed61c408083c81820780104bc0e206102f01500a004f026812008a03e01800bc05201f008803ae8027813809003081700b004f01f00eefc08003f81e80dc04f020807fab1c0c0de06402780befa08003e81e40e206e036012408a038cba1c508f839019c08003f81b80bc054028013c07c00ecb80ba05702b013c09c04801e808203b01863405b027808203faaa0fe04e01f803955415809e016007a000ff07903901bc0c105f02bc15208eba00900085d2060828403c01c00c55507f02780fc01e,0x1d501cc31c601bed1b7a1ae21a6419b2193418c4181d1792171416481555150c14d01411137912d4125411e41173110310de10880ffb0f710f010e840e2e0d960cd70c8e0c040b930b4a0acd0a770a1109c7094908b1084107eb07a206fb0661063e060c05b304da045a03f603aa032c027801eb01ac016d012e00b0008b003f0000) else (0x3f81d60c105f024c075820be05702b012603afe07e030412607f02080fff41f00ea07083341900c506082c015a0a9049f141f20c105f02dc12603ace06082dc15c09f049824357174038a11c07c830417c0b7049824409e04101d808003e01dfd07c83901820be05c02bc1500930206ae2e807142c011c07f03e41820b804c824c0fc05e02b813c07c03b010007c03bc08d8609302f813c03f3a05d00f807803b011806bfc16e0938e015408a03b010007c03b5f838a11e070024c0c004f01f00ec04001f8003fc1c80e106e033c18a0a0049f0236195f823c09302f013c07c03b010007c009c504f024c0c205f027f141e0093030814409ffe0fd078833c18a0b0049f14126090030814409ffa0fa05f024c075f00e0062830413e099049d7e088824c0b803b01b808003e01d008fc03201700a804c824c121e00e004982040fa079fc07c038019809304001e00bc030010007402200ee041c50b003f018209304001840a004f00f80778a0fc04981840ba04800ec001e20ee076834018a0ad049c001f00c105f02e01600a904981e0082021b802000f2071027812406002ff805f024c08203901b00bbe415c09302080fc03f5c07203701900a003e01b80bc05a020009004401c0080027e03e018a0c105e02c415e0a1049e783141820bf05e02b814209303f81b80c205e02c01500a004f017007c01d0006082f817809302000c405e011ba01c508f032012605e02780ec05e02000f806401d1e02f00dc05e02000f806401d01070030412607e0380183f81980ae0498130081c507f033012605f027807f0413a099049f142c00f8078038016c09304001780a00360105f02f015409301d7483441980c5049f141c80e0066024c0d40660307f03e01ee0e906b4001fa0ec07582f01600ad0467802b81580930188046d815c09301f80ec03fe00e0066024c0a204f008ff833c14009f0498247f815c0ac0498100059fa0f107703901a00c506082c0127fc0f8057024c0f0040f9078839019e0c506082a4127c5070024c0be04f00ffc83241700a904c824fa015f825c093037019009e03e01b80c005e004fe05b024c08203f017f02361824c0c205f027eaf2e807142c00c104982000fa061028013c04197438a0ce049818402200e,0x19ba1971192818d2183b17e4178e16c01643154114f5149e147c142513981327128d124311f911a31159111d10c710470ff10fa80f040e6a0e130daf0d240cc00c6a0c210b630af30a01099008e90885082e07e5078e075f06c7068b064f05eb05af054b050204b90463041a03d10361031802b5026b02220188013f00f300590000)) else (if page < 25 then (0xe285041fc0fc07c03c016c09304001c007803bfa07703b01d60cf06682ab8a17c07e03e015c09304001b00cc03b0176af07e038012605d00ec001f00f107603901b80d006703341900930467f83f41f20e406e0334182093d601c505702700c205d02400ba000fd07c83d01e00e707203601900c1e806ed03881a80d2029e7e0fe07c03c80fc078ac04f027007a03b00f7f833c17c0b005782a81231c02680ec04001f00e8053fc1f20c10277101fe0f90790304121fe0f907903c41c80cd06082c0153dc0e605f02d81600af05502a2000ff07c83c81e20e406803341610007f83f41e80eb05e02b78a0ff07582f81780bb05902b78a0fc07c830417c0bb05b02bc0820300104001fa0f90758370183fe0f907903c41c80e006803381980c506082c014209e0420107fc1f20f10668304123c506e83341900b005402801300919700f806002f011803b1b17442500b605401a006002f01265c05c026412c08801e80eec00f906c833813209004001c40c205e0104780fe04f01f00ec04001f00e8047e41e40e105f02dc14009f04cf8032015806102880b00237e03f81e80f206102f00f806f6003e81840bc0580208077e01c00b80500264127c20b8053829414009904b02438a0ce0588287c81cc0cd05e02c015a0aa048fe03c01c80dc06803341880ac0466801c00c0052024010004401c00c0047101820b00504001c40d806802800f006002d0120033ec1ee0f20778393f41f20f607403078a0f605c02dc1640a604b70307801c3880ae056024c0590007f03d01e40e805e02c00f806fc502680178a0f0070034419c0908003f41e80f207302ec15a0a5c906282e01600ad054829a000fe07c83d01d00e605c02dae807c03c01d80c005a02a010007403400cd5c0ce05d02b815809c04801bb2e04e817407301f00f003e01dcb813a05d01cc07c03c0157682c415c0ab0457e83841820be05c0280081c401f807ef017007c03b010007c03a01900770833819a0c8062830417e0af04c024c122041c1057828013e093048f1412604e,0x176416cc167615eb159f150714a4143e13c01374132812df12891232120311b9114910e61075101e0fba0f2f0ee50e1a0dd10d600d160ca30c4a0bbf0b4e0aeb0a950a3109da0991092e08fe089b082b07af077f070206c6068a0633060e05d10561053e04f40490043a03d6034c02e60280022701eb019501720103006c00230000) else (0x3ab07142fc13607002d812607f03c81780b405401f00dc06401fe283f81f00e004e024c07c0370100073f81c00cc05b027012609002f00ec06c02000f803b8a0fe06783041760af04c824f8a0fe078033c1820af04c024ff41f20e406082ec15e0930205d00e285fc12605e01f00ec04001f00edf90e283f81e00c105f02bc12607f038810007603600fff03141820be05d02bc13809303e01e008001ce283f813009303f010007c03b01b807c033abcafc14e09d04d81740b604981fc0fa06e03201780a805002780f807603700f80138a0fe078030417c0af04981c008003f00fe782bc12601ef9078833c18a0c1058024f58197438a08003f81f40f206e02780ec06ffa0f9072030417c0af054024c081fc0f0070030417c0af0498204081c507c030416e0af049c001820be05e02bc152040eac65d0e2824c100079038819007603701680a78a0fe07c030416e0af049f142000f1072033c16c0af05602a0126091cba1c50b003e01260800308082c00f804982000c205e027813408a02000cdf02bc15a09301d7142fc0fe07c038016c093040018007d7e04001fc0f406b02f013c07da1815209904981e40c2059e807172bf04b812606402780f806e0300178013e41e00ae04981f0082031e046ae0e2858012608003081780a002000ef2c38b87141f20be05b824c1000710370184092030fc04e024c08203d8003f81f20e507003601ac0c8062ff03c01c009304081078a10007c83d01ce0b7059025bf816c09302080fc03f974ba01c508f027012603e010007e3c09304801780a803e01b808003e01000700125c06702780f806002f014803a5011e07c832016c0ae0560278138093026010406c03001480838a0f905f02dc15c0a8049f0027013009302080878a0fe070024c0bfc0cd8617e07f03901c00da06b02000fe07d03701900c005e02780fb2e04b81740b605702b007c03001780a401dd58e066b02fc871425c0b605701c809e03e01800bc05a0120070012200e006402b812609003001040520208003c41d00e4067831415a093f907883a41a80cc0628212bf04b812604f01f00ec06e03001780b4052004fe070024c12008102080436183f812605f027807f5795f822209303701500a004f01f008003e01100700132e95f838a09301f00c004001f00e804401c004f1058827812604f00f003c0090007c83d01e20c904cec20e283532e87142fc0e404982000fe07d01f7f03f01f60f106f033c1900c5049823bf01da0bc05702b012603a,0x1c7e1bb01b321a8e1a2a19c6196318e3182f1798170d15fe1573154414ee146113f11381133712e0124611ef116410fe107310370fb90f550efc0e620e0c0d7f0cd80c9c0c2b0be20b7e0b350ac20a2a09c608fa08a3085a081d074206b505da055c04f804a2040803b2036602b2021801b5016b014600d300560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1661 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9747 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000400000000000000000400000000000000000000100000000004000000008000082000000441000004084000080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9748 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9748 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9748 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9748 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9748 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9748 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9748 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9748 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9748 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9748 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9748 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9748 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9748 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9748 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9748 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9748 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9748 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9748 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9748 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9748 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9748 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9748 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9748 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9748 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9748 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 61, refAt (1600+i.val)<9748 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1661) : refAt i<9748 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9748, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1661) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9748, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1661
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f983c1807e603a201f9830c807e6097a01f9817a807e603f205248060c1934018305610060c1574018305590060c23dc01830a2103d2402c6063e00b18061802c6018200b180588149e0ae6052786708149e0702052780e8825e2038301d100e0c0c340383098500e0c119c0383034b00e0c118c0383051700e0c2eac038304c500e0c2c0403830b0b00e0c0c24038304e900e0c02bc038301c10293c33cc0ae5030984c280c2607960309850480c2604420bf680e0c0eec0383078b00e0c190c038307e900e0c157c0383055b00e0c155c0383031f00e0c02fc0383095b00e0c2ffc03830bfd00e0c0f2c0383020700e0c114c132901af80ea806be061a01af8231806be061201af81a5806be08ee01af8228806be089a01af81a3806be035e01c184c28070608ce01c1828b8070609c201c182b9807060382052786798149e0056052783c58149e0776052782758149e0bde052783218149e093a052785978149e0fd20527816d8149e0abe0527856d8149e0ab6052786598149e0aae052783cf8149e017e04e88270c261409c304670270c090c09c304f50270c32d409c304db0270c2ffc09c30ba70270c2df409c30b3702704070608c601c181a580706130a01c18233807060a2e01c181a38070603aa01c182b980706144201c1867980706005601c181d980706036603b480d7c074c035f01c100d7c149c035f060d00d740706068e01c180e98070603aa01c1823180706180201c181a58070608ea01c182388070608e601c183d480706098a01c183c58070615f201c181b2807060c8601c18007807060fd201c182af807060f5601c184f3807060ab601c182c1807060aae01c182b38070607e601c1827a8070609d601c180e081bae0ae606eb818f81bae017206eb8507825aa0acf078b02b3c190c0acf07e902b3c157c0acf055b02b3c155c0acf09e702b3c30040acf01d302b3c0d940acf000f02b3c10940acf05ff02b3c0d1c0acf047502b3c11cc0acf030b02b3c07540acf069302b3c0c340acf046302b3c0c240acf034b02b3c111c0acf05670375c17bc0dd70cb50375c11ac0dd70b2f0375c15cc0dd709710375c1c740dd7047d0375c125c0dd70c550375c184c0dd702730375c12dc0dd7051f0375c0a3c0dd7064f0375c0c640dd70cd90375c0c7c0dd704e905134159e0bfe056781a38159e0696056782b381bae0ae606eb861b81bae09b6057b84b7825ca0acf05ff02b3c0d2c0acf0a0102b3c283c0acf096d02b3c0c6c0acf020502b3c08f40acf04d502b3c23a40acf0b9b0557406be03a601af80ea806be069601af8293806be192601af83fa806be06b601af8510806be0a9601af80d78159e0366056780d48159e06aa056781b08159e0eee056785be814620a4f00bd0293c17fc0a4f03470293c074c0a4f01d50293c0c340a4f04630293c11c40a4f0c870293c30040a4f0c910293c0c240a4f034b0293c0d240a4f000f0293c31140a4f003d0293c02540a4f00a30293c048c0a4f018f0293c2f9c0a4f01850293c13d40a4f04eb0293c11040a4f05730293c28840a4f0a0f0293c2f440a4f04b70293c33d40a4f0cd10293c0ee40a4f01af01d94061618020185805e80616188a018580c28149e01460527801e8149e001e052782ff8149e068e052782388149e190e052786488149e0696052782048149e0bde0527826d8149e0a32052782b98149e1442052782938159e14020567810280eca081304250204c0c24081304750204c11ac08130b2f0204c0d040813071d0204c026408130c550204c10240acf0329055a413a603aa04e98651813a603a604e980e8813a608c604e985d5813a608e204e98643813a6180204e981a5813a608ea04e98239813a60f5204e983ed813a6098a04e9823b813a6060a04e983c5813a607de04e98580813a615f204e981b2813a60c8604e985ec813a6001e04e983f4813a60abe04e9850f813a6125204e983d5813a613ce04e982ad813a60b0604e982ab813a60aa604e982a7813a6004e04e9801e813a6014604e98091813a6197a04e981a3813a6038204e98636813a609d2056782ff8159e080e056782128159e0052056785f78159e0132056782c28159e0682056782c08159e03020567843e8159e08d60b2e8274c11d409d304710274c11cc09d307a90274c1f6c09d304770274c075409d304c50274c2be409d301d30274c0d9409d301d10274c2c0409d30c010274c003c09d3078b0274c190c09d307e90274c279c09d307ab0274c160c09d3055f0274c156c09d305570274c328c09d30bd90274c0c1409d303ef0274c287c09d309290274c009c09d301230274c32f409d301c10274c31b409d3006d0274c00e409d3039b0274c154c09d3054f0274c2b9409d3054b0274c159c09d309850274c13a40af7057b0375c17bc0dd70cb50375c23ac0dd70cef0375c1e740dd7007d05c4413a6068e04e983c5813a60c8604e983f4813a613ce04e98262813a603a204e98580813a6180204e980e9813a606ca04e98007813a603aa04e9857c813a617b204e985d5813a6069604e98015813a60ae604e98553813a609b604e9859b80eaa005709850015c119c005704630015c0d2c0057096d0015c268400570cf30015c08f4167d002783758009e0dd2002780118009e0042002780158009e004e07dc80e0c0cfc0383055300e0c30040383034b00e0c11140383047100e0c0d1c038301c10274c13a40e2301b70388c13ac0e2305730388c191c0e2304d10388c17840e230b930388c283c0e23096d0388c11ac0e23031b0388c08140e23023d0388c13540e2307a10388c1e740e230b3f0388c10140e2300050388c24dc11750441823b81106130a04418212811060052044182038110601320441822081c460aea0711865181c461802071181a581c460e220cfb80be833ee19f20cfb8310833ee07d20cfb81f8833ee0c860cfb85ec833ee08d60cfb83f4833ee197a0cfb81a3833ee09ea0cfb8275833ee0ae60cfb85c8833ee040a09a0867cc182419f1) (ReplayFast.packedGroup 4 0x57b0333015ec0744057b0979015ec1134057b044b015ec1ce4057b0463015ec2184057b04d3015ec131c057b0201015ec30bc057b0573015ec1864057b0501015ec113c057b04a5015ec25ec057b046b015ec1364057b0a0d015ec24e4057b0985015ec28fc057b04bb015ec0abc057b08ef015ec292c057b0a47015ec3004057b034b015ec0d24057b0327015ec0cac057b04bd015ec0c04057b0bab015ec11d4057b0471015ec11cc057b07a9015ec1f6c057b04c5015ec1764057b02bd0293c0c440a4f09a30293c126c0a4f03650293c2c2c0a4f03d70293c21ec0a4f004d0293c035c0a4f08eb0293c23740a51049b82808126e09b2049b85068126e147e049b85258126e148e049b86008126e0696049b81a48126e08c6049b81838126e08ea049b82388126e08e6049b83d48126e0936052782938159e1482056781f88159e0c42056785e28159e01ae056780be8159e0fa207188293c1f6c0a4f05630293c05940a4f09b70293c234c0a4f01970293c21ac0a4f08ed03784126e147e049b85258126e078e049b81e48126e136608d280fcc112403f3044500fcc11c403f3066100fcc126c03f3049100fcc11ec03f306b70237402d6130a00b58233802d6069600b58231802d60a2e00b5823b802d6063e00b585ff802d613f200b585d3802d615b600b58058802d60a1e00b58060802d619e600b582b9802d6016a))
def a0 : List (Nat × Nat) := [(19,0x74008f01c80bc05401f00dc04001f00e804801c004), (21,0x7142000fe078839019e0c1050826412603a), (88,0x71418209904981fc07e037), (90,0xe283f818209904981fc07e03a), (96,0x16c0ae04981fc07e036), (194,0x38a0fe07c838018209304081fc07602000f8074034011), (215,0x38a0fe0608284132093040807c03a01a), (224,0xe283f81820a104c824c0fc03a), (252,0xdc068032018a0ba05602ac12608c), (350,0x1fc0ed07583341820be057827c132093), (388,0xe283f81820b804981f8074036), (516,0x27410007f03f41f20e0062830417409302f00f807602000f807403400e), (544,0xe285f82c013a09b03f81f00e006082e817009304801fc0a803e01b808003e01d), (589,0x1c508003f81f80f007083201820be05802a413209303f81a80bc05802080ec060026), (624,0x3f81c80e0062830414209c049820408203a), (628,0x7141fc0c1050826412607e01f00dc04001d), (701,0xfd07c83c41c80c506082e8160093), (1660,0x1d5838a17e09b038012607f03c81780b405401f00dc06401f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28383be80a0e08ce028384c280a0e17560283832680a0e14d2028382ab80a0e0aa6028382a780a0e15e60283801480a0e0f3e0283805c80a0e08920283823d80a0e08d20283833080a0e0f420283818e80a0e09c60283822680a0e08960283835380a0e05fa0283804180a0e0ee20283817580a0e05de093e8041c1114010704710041c0d2c0107046f0041c1834010700050041c1df4010700410041c30040107000f0041c279c010707e90041c21540107064d0041c29a4010705570041c154c0107054f0041c2b940107054b0041c0d24010704490041c111c0107034d0041c020c050704dd0141c2a3c050707ad0141c1ecc050705d70141c0f34050703ff0141c10c4050703370141c03fc191d024981018092604020249812382d1203c30be900f0c15ac03c30c0100f0c0d2c03c3046300f0c2eac03c3047700f0c11d403c3045100f0c113403c3044700f0c112c03c3047100f0c13bc03c30aeb00f0c0784049302050124c07fc049302030124c0804049304f90124c132404930bd10124c1d1404930b450124c1404049302eb0124c1a3c049302470124c30dc049305a90124c117c049302cf0124c1a04049306af0124c0a14049302810124c1adc0493048d03344078608ee01e185f4807860ad601e182778078615d601e1860080786069601e1823180786175601e1823a80786089201e1823880786055601e182b980786049201e182eb807860a2601e180f080a0e04b2028383b880a0e05960283823480a0e08ce028380ea80a0e03a60283814080a0e09f2028382d4807e203c30be900f0c15ac03c3034b00f0c118c03c302eb00f0c0bbc03c301e10141c2d3c17a1024985f4809260ad602498155809260ae60249823b8092609de02498575809261802024981a58092608c6024985d58092608ea02498228809260892024982258092608e20249814680926050e0249814180926039202498124812560b9e049581658125605d6049581768125605de0495827d8125617a2049582d48125615920495827c8125603f20495835b8125603de06688165c09640597067f0165c11a4059704670165c12640cc1024985f4809260ad602498155809260ae6024980e48092618020249814180926050e024981468092608ee024982778092615d6024985d58092608ea024982238092608e2024981658092615b6024983968092603c2024984b4809260ee20249833f8092609f2024980ea80926091a024982d481ada03c30be900f0c15ac03c3034b00f0c118c03c3045100f0c112c03c302eb00f0c0bbc03c3093f00f0c144403c304fb00f0c092403c301e1022f40b2e08c602cb80ed80b2e091202cb85e880b2e05d606808155c11dc05570be90155c15ac055704ef0155c2bac055704630155c11d4055702bd0155c1404055702ef0155c137c055707730155c1494055704690155c119c055702cb0155c2f440557029f0155c1164055701cb0155c0aac092b069b024ac317c092b0489024ac11f4092b071b03b640aae17d202ab82b580aae069602ab822480aae0cc202ab80fc80aae093202ab8155819fa08b30449022cc111c08b305d7022cc144c08b30661022cc11f40e5902cb815e80b2e05de02cb828080b2e17d202cb82b580b2e069602cb860080b2e069202cb81a680b2e08ee02cb857580b2e00a202cb823180b2e089202cb822380b2e135e02cb826e80b2e0bae02cb85bb8144a057b0be9015ec15ac057b034b015ec3004057b0349015ec0d34057b0051015ec118c057b0477015ec11d4057b0473015ec1124057b0447015ec169c057b02bd0165c24fc059705110165c2d3c059702550165c131c059704dd058340af608ee02bd857580af617d202bd802880af6089202bd822380af605d602bd833f80af60d0202bd816680af615b602bd824c80af60bae02bd862f80af612ee04dc8028c118c00a30bab0028c11dc00a3044d0028c112c00a307390028c074400a309790028c134c00a308610028c131c00a302010028c30bc00a3034b0028c15cc00a302bd0028c133400a3093d0028c2f5400a302eb0028c23bc00a300510165c13bc05970c610165c268c059709230165c18441669005182b9801460696005182228014608e20051823780146137e00518338801461486005184d58014613120051830680146010a005180288248a057b01d1015ec25e4057b044d015ec112c057b0739015ec118c057b0861015ec134c057b04c7015ec0804057b0c2f015ec15cc057b0c01015ec12ec057b0327015ec113c057b04a5015ec1864057b0501015ec2914057b0939015ec25ec057b0a0d015ec292c057b0985015ec11ac057b0a3f015ec1364057b02bd0165c13bc0597050d0165c271c059703e30165c0efc0597017d055040af608c602bd80e880af610c202bd822680af6089602bd839c80af609a602bd826380af6040202bd861780af6069602bd830c80af6127202bd822780af6094a02bd825d80af6055602bd815680af6055e02bd847780af6175602bd827c80af603f202bd84bd80af608d602bd822c80af612f202bd823b80af608ea02bd822480af6088a02bd823880af608de02bd815e80b2e15b602cb82d280b2e03b602cb835b80b2e0d3602cb833b80b2e05960668815ec1114057b0471015ec0744057b044d015ec112c057b0739015ec118c057b0861015ec134c057b04c7015ec0804057b0c2f015ec0d2c057b046f015ec1864057b0939015ec113c057b04a5015ec12ec057b02ab015ec0ab4057b02af015ec23bc057b0bab015ec13e4057b01f9015ec25e4057b0573015ec1404057b097b015ec11ac057b04d9015ec2834057b0985015ec28fc057b0a4b015ec291c057b0c01015ec0d24057b0327015ec0cac057b04bd015ec0c04057b0475015ec11cc057b07a9015ec1f6c057b04c5015ec0ccc057b02bd024ac1adc092b0c77024ac1254093709a3024dc1a6c09370311024dc126c0a4f03650293c2c2c0a4f03d70293c21ec0a4f004d0293c035c0a4f08eb0293c23740a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x249805c8092604920283814180aae18d202ab84bb80aae0ae602ab826a80aae18be02ab855980aae008602ab816480aae0bf602ab850280aae165602ab83b380aae138e02ab80b08222a05070be90141c19340507056b0141c078405070a690141c155c0507079f0141c0144050704450141c11c40507034b0141c11bc0507077d0141c118c050705170141c119c050709850141c02e405070bab0141c154c0507054f0141c2bcc050704690141c1e840507031d0141c279c05070c010141c18340507000f0141c0104050700050141c0a0c055701d50155c2e3405570c79051640a0e17d2028382b580a0e06960283823180a0e088a0283823880a0e03c20283823780a0e0a2e0283812480a0e00a2) (ReplayFast.packedGroup 2 0x1e185f4807860ad601e1860080786069601e180288078608c601e185d5807860c9a01e1822480786088a01e182388078603c2024985348092608de02498271809260aae0249823c8092608f6024984f3809260efa0249828b809260aa6024983cf8092608d202498233809260a9e024983d080926130a024983308092615e6))))
def a1 : List (Nat × Nat) := [(40,0x1820be057827c132093), (65,0x7141980c806082f81600af055027812609003e810407c03c0168074034008), (240,0x7f83f01900c105f02bc132093), (350,0x3fc1c80e0064030417c0b00578264126041), (357,0x4001fe0ee06f030417c0b805802ac114040), (556,0x1dc0be05d02d81600af05602a012608e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54f0164c181405930ced0164c010c10fd02bd85d580af603c202bd802880af6049202bd80c880af6010202bd84fc80af608c602bd823a80af608e202bd823980af60f5202bd83ed80af608a202bd822680af60eea02bd866880af60ec602bd810a80af609aa02bd828080af6062202bd819e80af60bde02bd816480af6057a02cf843d80b3e103e03e4815ec3004057b034b015ec0d24057b0a0b015e40b2607ae02c9840f80f3a057b00d7015ec23ac057b0889015ec0a0c057b02ab015ec207c057b035b015ec21fc074502ab81b280aae10fe03aa8141c010c050700ab047a4064613f2019186008064606fa019185798064606da019181b78064606f6019181ba806460a9e019183ba80646034e019180a6806460e9e0191807e8064619d60191826a806460342082a8040c0784010309f90040c0144010302490040c300401030bab0040c0204032301910141c0df405070af30141c0db40507036f0141c0dd40507054f0141c1dd4050701a70141c05340507074f0141c03f405070ceb0141c1354050701a10415402061802008181a5802060692008180f08020608ea008182388020608e6008183d4802060fb6008182b18020610d60081832c802060792008182868020607aa008184768020607ee00818321802060eea008186688020601ae0081826a802060a02008182c1802060102028382f780a0e1976058680c8c0144032301e100c8c0924032309f900c8c00a4032305ff00c8c30040323005f00c8c118c0323045100c8c1134032301910141c074c050706650141c25dc050702830155c1dc4055702ab015ec3344057b02d1010a40aae079602ab804c80f0a050704d50141c1014050709f90141c108c050703170141c0d24050704190141c010c050700ab0141c28cc05070a4d0141c244c050700cb0141c283405070a6f0141c29ec078d024983c18092619c2057280c8c108c03230c0100c8c0c640323047500c8c11c40323047300c8c1ea4032307db00c8c0644049303650124c0f5c049303cb0124c21ec049300410124c00140493000f0124c021c049307750124c051c0493075b0124c13540493006504874064600520191818b806460bfe019186008064608920191822380646088a0191805e806460132019183bb8064606ba0191842d8064607a2019183ef806460a960191802080646188a01918494806460ca20191801c81f2a0133017d004cc02f401330423004cc051c0133074f004cc226c01330199004cc102c0131005f80f08017e08c6005f85d58017e08a2005f82268017e088e005f82258017e088a005f818d8017e040a005f80ff8017e0406005f81008017e09aa005f85e88017e0cf2005f83478017e0d4e005f81868017e048e005f80c88017e13f2005f81088017e0696005f86008017e186e005f82648017e19c2005f822f8017e059e005f84ea8017e043a005f802f809260796024981b6809260c0a024981e480926116203c2810ec1314043b03ab010ec0da4043b03a5010ec2bfc043b08b101a94017e03c2005f80c88017e13f2005f82258017e08c6005f82268017e088e005f81018017e088a005f81008017e0cf2005f83538017e1756005f818d8017e040a005f80ff8017e09aa005f85e88017e061a005f81088017e186e005f86708017e0172005f820a8017e080e005f823a8017e08e6005f80288017e0a02005f83498017e04a2005f81298017e19b2005f829c8017e0a92005f82a38017e1946005f82c98017e0a8a005f82a18017e0a82005f81238017e08a2005f81a58017e0992005f822f8017e0676005f82ff8017e1802005f819f8017e09f2005f82118017e080a005f82cc8017e0b2e005f829f8017e0b2a005f802f8087606fa021d86748087606ea021d80a38226a00bf00b9002fc300400bf044b002fc118c00bf044d002fc1a9c00bf030d002fc113c00bf04e9002fc00a400bf058b002fc017c043b0363010ec0d74043b0147044d4017e0a7a005f80148017e0846005f805c8017e0bfe005f86008017e0c9a005f82268017e060a005f80028017e001e005f86228017e0a76005f860a8017e0a6e005f85928017e007a005f80518017e0b12005f82008017e00be021d8000808761822021d842580f52042304750108c11c4042304730108c1ea4042307db0108c1314042304770108c15a4042308010108c0a0c0423086b0108c0d8c04230aff0108c0f5404230005045940646040601918231806460402019185e8806460a02019180f080646040a0191822580646089a0191822380646088a0191833c806460d4e019181298064619b2019181238064604a201918186806460d1e019181938064609aa019180ff806460636019180288064617560191823a8064606860191824e806461422019185f880646061e01918241806460902019182648064608f20191823d806460d5a0191835f806461852019181a580646182e019181a0806460e3a0191819480646067a019182b4806460ada0191810880646043a019181248064619c201918141806461812019180c880aae075602ab81d180aae06a602ab808d80aae188204aa8141c1934050705610141c1574050705590141c1554050705510141c0df4050708770141c0dbc0507000104534064608ea019182388064608e6019183d4806460fb601918014806460322028382af80a0e0ab6028383cd80a0e0aae028382a980a0e0a9e0283858280a0e000a0283845980a0e10f6028381f280a0e0236071680c8c0cb40323047700c8c1fa403230b5100c8c216c0323078500c8c0fd40323064300c8c15d40323080700c8c1e2c0323063100c8c16d4032304ad00c8c06440ed10249822480926088e0249826e8092609e205d480f0c118c03c30be900f0c15ac03c3034b00f0c0784049302490141c0a0c055701ff0155c0804055704c90155c284417a10283823180a0e17d2028382b580a0e0696028380f080a0e08d60283828b80a0e05d20283812c80a0e0a4a02bc8124c118c049302030124c074c1279) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f100c8c2b6c0323071500c8c1324032302bf00c8c09ec173d008186008020600be008180f08020608ea008182388020608e6008183d4802060fb6008182b180206098a0081823b8020608a200818226802060102019180c8807ae10d601eb81e4807ae15fe01eb81ea807ae09c601eb8476807ae0eea01eb8668807ae0f8201eb83b1807ae08d201eb830e807ae09aa01eb8280807ae062201eb80f580af60bde02bd844480af6186a036280c8c2eac032301e100c8c01440323024900c8c0644057b0081015ec27e4057b0471015ec321c057b0c01015ec3244057b064d015ec1584057b055d015ec1564057b02bd0164c0f2c059305910164c0f0c0593039f0164c02f4059308b10164c1d3c0593) (ReplayFast.packedGroup 2 0x7ae175601eb81b6807ae199201eb8212807ae017a01eb8235807ae08c601eb8280807ae130201eb8178807ae078201eb826a807ae19b601eb84aa807ae036608fc80c8c0d2c0323046b00c8c145c0323047700c8c11440323044d00c8c1dd403230cd100c8c1f040323049d00c8c28440323))))
def a2 : List (Nat × Nat) := [(47,0x3201820be05882bc132093), (64,0x38a0fc07803201820be0578264126036), (76,0xba03f81f40e204f01d80b403e01a), (200,0xe283f81fa0cd06082f81700b705802bc126036), (240,0x3fc1900c105f02bc132093), (245,0x1fa0f907803901820be05b02c015e0ad04c824c0fe071037012406c01f), (264,0x1c407f03f01f20f006402b013809304800c0052020), (270,0x3f81f80f0056027012609002780ec05801f), (292,0x38a0fe057827812601e), (321,0xfa071037014009204101d80a403e01d), (341,0xfe06082f813209303f0100058010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34b0018c0d24006304630018c2eac006304750018c11cc006307a90018c1f6c006304c50018c27e4006300b90018c00c40067078b0019c0e6c00670b0b0019c0f5c0067087d0019c190c0067042f0019c00a4006700d70019c0364006707e90019c157c0067055b0019c155c006705530019c153c00670ae50019c152c006700330071c2f8401c704e90071c028c01c704bb0071c1e2401c703270071c05fc01c7061f0071c030c01c701810071c16040b0900c380118030e01c600c380b681d520067030d0019c010c0ee1003184fc800c60172003182ff800c6010a00318304800c608e200318643800c6180200318648800c60696003181a4800c617560031823b800c6089200318223800c6088a00318061800c602d200318213800c602fa003180c3800c615e60031840e800c606ee003181b7800c60a9e003182ba800c601ae0031806a800c601b2003182a9800c60aae003182ad800c6190a003182af800c6032e003180cc800c6033a003183f4800c60f12003182d9800c60062003380198039619ca00e582bc8039610ce00e58072803a601d2016b8010805ae02d6075680c3c05f4030f042700c3c02e4030f060900c3c11c4030f0c8700c3c3004030f0c9100c3c0d24030f047500c3c11cc030f07a900c3c11dc030f002900c3c1e24030f00a100c3c0664030f018700c8c1ef40323053500c8c14cc03230cc500c8c223c032308af00c8c15d4032305b300c8c28ec0323058500c8c14040323058100c8c161c03230045044f405a6017201698600805a60696016981a4805a608ea01698238805a608e6016983d4805a606f60169832c805a607aa01698321805a601ae016983f4805a60fa2016982af805a60ab6016982ab805a60aa6016982a7805a6018a01698676805a6061a0169802181dc2018b06f10062c1f64018b016903a34030e13f200c385d58030e018600c581bd80316005200c580d7803160ee200c5826d803160a0204d88061c0d2c018701ab0061c0694018701a90061c15cc018707710061c0754018705ef0061c280407d10085823880216190e00858600802161922008581a580216069200858231802161756008583268021608ee00858196802160a2e0085812f8021613ce0085858f80216063a008582338021608d6008582728021609c6008583f48021616a2008582ab80216130a008580618021602fa008582ba802160aa6008582a78021615e600858014802160f12008580cc802160faa008581a380216035e008580d581dc2010304710040c321c01030c010040c0784010300510040c092401030c910040c0d2c010303490040c017c010304630040c2eac010304730040c11440103044d0040c0204010b00850062c27e4018b00c500c8c1dd403230cd100c8c08540323050100c8c337c032302f700c8c0cf40323057300c8c136c03230a5100c8c064403d7025f00f5c143403d70cb700f5c262403d70a4300f5c139403d7074d00f5c0c9c03d7032500f5c067c0e010191817b8064608c60191823b80646089a01918223806460896019182228064608e2019182378064615d2019184ba8064605420191813f806460cf2019185948064605a6068e8062c0784018b00850062c27e4018b00810062c11c4018b0c870062c3004018b00510062c0924018b0c910062c0d2c018b03490062c017c018b03190062c2eac018b064d0062c1584018b055d0062c1564018b04770062c0f2c018b03bd0062c1e7c018b08590062c0f14018b03950062c0db4018b05910062c0f24018b017d0062c02f4018b00d50062c0364018b05570062c15d4018b042f0062c153c018b055b0062c2c7c018b0ae50062c157c018b0ae90062c152c018b07e90062c2594018b05b30062c03140323078500c8c1404032301d500c8c0bec032303c700c8c1dc4032301b100c8c010c03230bc100c8c2d640e3100c5805e80316008a00c580d48031601f600c584b0816da010b00810042c0144010b01e10042c0924010b0c010042c0d2c010b005f0042c118c010b04450042c11c4010b046b0042c0bcc010b05170042c146c010b09a10042c11bc010b0b7d0042c2d3c010b01910042c1814010b079f0042c0f04010b000f0042c2e040aad008181a58020600be008180f08020608c6008182228020608e2008180408021608d60085828b8021608de008580c8802160786008582318021603c20085802f802160102008582228021608e2008581a58021608d60085828b8021608de008580c8802160f3e008582ab802160ab6008582af802160fd200858321802161802008581a480216077a0085806c8021600a20085812480216072a00858326802160ac2008582ae802160ab2008582c8802160a9e00858572802160a96008584b2802161756008581b680216078a0085842c802160796008581a180216190e0085864880216060e008580a680216018a008581cf8021603d6008581e3802160ca6008582808021604b20085812e8021612aa008581e080216069a0085865a80216010a02bd848c8191203d70c0100f5c03f403d7014d00f5c0d2403d7034b00f5c036403d7005100f5c078403d7024900f5c2b9403d7054b00f5c259403d700d500f5c118c03d7051700f5c11c403d70c8700f5c324403d70bab00f5c06b403d7013700f5c07ac057b034d015ec32c4057b0043015ec2c44195d01eb8600807ae029a01eb8238807ae190e01eb80f0807ae00a201eb8124807ae192201eb802f807ae08c601eb8183807ae060a01eb82b9807ae04b601eb8679807ae0c8a01eb84c2807ae010e01eb805e816b2018b0c010062c03f4018b014d0062c1e7c018b05570062c156c018b055f0062c1934018b05610062c1574018b05590062c1644018b054f0062c0d2c018b03490062c0354018b0bab0062c0db4018b03950062c0f14018b08590062c118c018b046b0062c145c018b03050062c3324018b00bd0062c07ac018b03c70062c06b4018b01370062c260c018b05ad0062c33b4018b030d0062c031404b5) (ReplayFast.packedGroup 3 0x42b00b4c039402d30bff00b4c277402d30cc900b4c138402d30adb00b4c0d0402d308fb00b4c05a402d709a300b5c032c02d7071900b5c0cdc02d7014d00b5c26b402d70c2905b4405a608ee01698224805a615d201698160805a6135a06988074c003c01d3077b0074c036406ad00e58014803960bfe00e5823880396190e00e5860080396192200e581a580396069200e5841a80396007a00e5804a80396014600e5809180396031e00e585f380396081204408071c300401c704750071c11c401c704730071c1ea401c707e90071c161c01c709290071c29d401c7077b0071c32f401c70123041a400ce061a003385d5800ce098a0033827482c2a006304710018c321c00630c010018c32440063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3490057c0d2c015f0c010057c0144015f01e10057c0924015f04630057c017c015f00810057c00c4015f046b0057c0974015f01d30057c03a4015f02590057c02bc02d3003300b4c112402d3044700b4c0d3402d304dd00b4c104c02d3030d00b4c149402d3044500b4c11c402d3008500b4c11bc02d30c8700b4c324402d30bab00b4c11dc02d3) (ReplayFast.packedGroup 0 0x15f))))
def a3 : List (Nat × Nat) := [(24,0xe284001fc0fc064030417c0b004c824c06e01f), (25,0x1c507f030414209904981f807c037), (64,0xe283201820be0578264126036), (66,0x7141fc0e5064030417c0b004c824c06e01f), (87,0x1c508003201820be057826412601d), (97,0x8f819c0bc05802b813c06e01f), (98,0xbf03f012608003f81f00dc06402f00f8076037), (113,0x38107141c009304802000bc03e01d808003e01d), (114,0x1c508003f81fa0e006082e012609003f80f8076037010007c03a00e), (116,0x640314126090027811403e00f), (195,0x1c507f039018209904982000fe07d01d80dc03e01d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f70040c1dbc010308650040c30bc010308570040c119c0103030d0040c096401030b1d0040c1f0c010307e90040c161c0103055f0040c156c0103079b0040c155c010305530040c153c01030af50040c1914010301030040c0204010b02f10042c18bc010b05110042c2f44010b0c6d0042c0bf4010b03130042c18dc010b060f0042c046c010b0adb0042c0cf4010b0ad90042c2e84010b07a70042c0c04010b07a10042c1ebc104d0081802f8020600620081861780206061a008183258020603c20081823a8020608e200818239802060f52008183ed8020608ee008180408021618da008583ff80fc2010300310040c01440103005f0040c30bc0103030d0040c11dc0103064b0040c118c0103076f0040c15bc010304670040c096401030b1d0040c1f0c010307e90040c157c0103055b0040c155c010305530040c153c01030af50040c3024010303070040c191401030bab0040c2bcc0103079b0040c11d4010304710040c11cc010307a90040c215c010305870040c21940103056d0040c15ac010301e10040c1f6c010302f70040c18b4010308010040c21f40103086b0040c046c010308950040c0204010b0adb0042c17a4010b01ef0042c175c010b069b0042c0c04010b01d90042c20d4010b04d50042c00e4010b00010291402060c660081842f80206042204d48019c1114006704710019c145c0f9d0031802f800c603c200318028800c608c6003185d5800c6089a00318225800c6069600318600800c6049200318040800c6010a00318018800ce068e00338019805a60606016980e9805a60cca016984bb805a60d4e01698057805a6064e0169826a805a605fa016984fc805a6082a016980b4806060a020181817b806060302019181be8064606de019181bd8064606e6019181ba806460276019180a6806460e9e0191846d806460342019181b480646101a087e80c0c27e4030300b900c0c10540303047100c0c321c03030c0100c0c32440303034b00c0c0d240303047500c0c11cc030307a900c0c1f6c0303018100c8c061c032303d500c8c0fac0323086b00c8c035c0323004500c8c1d440323091100c8c067c0189018184fc80606084a0181823a8060608e201818239806060f52018183ed80606098a018181eb8060610fa0181857c8060610f60181806b806060276018180228060611d60181846d8060611fa02aa80b4c0d2c02d300af00b4c27e402d300b900b4c105402d3044b00b4c118c02d3044d00b4c1a9c02d302fd00b4c0d1c02d30c0100b4c0d2402d30bab00b4c11d402d3047100b4c11cc02d307a900b4c1f6c02d30c3b00b4c05ac02d302fb00b4c05a4030303d700c0c21f40303087b00c0c035c0303013b00c0c03f4030308eb00c0c236c030302830155405a6175601698600805a60172016980b5805a608e201698643805a61922016981a5805a606920169823a805a608e6016983d4805a60fb6016980c3805a607aa01698435805a607e20169806b805a6027601698488805a602ca0169841b805a6034606a28019c00c4006700810019c11c400670c870019c3004006701e10019c0144006702490019c32440067034b0019c0d240067005f0019c118c00670bab0019c03a4006701690019c15cc00670cf30019c2614006700b90019c0604006702f50019c0bc4006700af0019c0c340067003300c8c33dc0323083500c8c00f40323009500c8c028c0323012300c8c063c03230be70220406060172018182b980606068e01818042806060696018185d5806060322018181868060603aa0181801980606030201ab866f806ae0a3201ab80c3833da030300b900c0c0d240303034b00c0c3004030300e900c0c11c403030c8700c0c324403030bab00c0c19340303056100c0c15740303055900c0c15540303055100c0c060403570af300d5c0dbc0357037b00d5c0dcc0357087700d5c0dd40357054f00d5c0354035700ff00d5c1d3c0357055300d5c25840357055700d5c157c0ab5019181a380646010a0191823880646190e01918600806461922019181a58064606920191823180646175601918326806460ac2019182ae806460ab2019182aa806460aa201918226806460896019183538064609760191812d8064605fa019181938064608d2019180b780646127e0191817b80646043a019180c08064606fa019181b78064606f6019181b98064610ee019181ba8064613d6019180a6806460e9e019180438241a030300b900c0c11c403030c8700c0c300403030c9100c0c05fc0303004100c0c038c0303064300c0c30940303078b00c0c22c40cb1016f805c805be0692016f81a5805be1802016f8074805be068e016f8304805be08e2016f8643805be1922016f85d5805be08ea016f8239805be0f52016f83ed805be0a02016f817d805be043a016f80b5805be02fe016f8020805be02de018180438060610f6018180c3821aa02ff036300bfc061c06c9016f841a805be0072016f80b7805fe137a017f800281eca02d7037d00b5c0dec02d7037900b5c05f402d704170550405a6006201698222805a608e2016981a5805a603c20169802f805a600a201698124805a6010201698042805a608de01698600805a6069201698231805a6175601698226805a6089201698223805a6069a01698126805a604aa0169826e805a60976016985a2805a6015e016984fc805a60bfe016980b4805ae0a02016b82ed805ae0562016b851a805ae1872016b8229805ae0d3a016b827c807e202d3025500b4c02bc02d30b4500b4c2eac02d3047700b4c24fc02d30a5100b4c0bdc02d3092300b4c2414134500af817a802be05e2093e8018c0204006300510018c0784006302490018c30040063034b0018c0d240063005f0018c118c00630bab0018c1934006305610018c1574006305590018c1554006305510018c00c4015f046b0057c1494015f025d0057c0964015f01d30057c0d34015f00e90057c02bc02d30af300b4c0dcc02d3087700b4c153c02d30b8100b4c155c0aa5) (ReplayFast.packedGroup 3 0x60f0042c0864010b04d50042c0774010b0adb0042c0cb4010b049f0042c2014010b04b50042c11540751005f82cf8017e090e005f82448017a010306430040c1fa40103055f0040c156c010305570040c15b4010304250040c17dc010303190040c11d4010304710040c11cc010307a90040c0c6c010302010040c1fcc010304d50040c0014010308050040c1014010301350040c05141859005f80148017e15b2005f834d8017e0602005f818a8017e03d2005f841a8017e0f42005f801e8017e00ce005f80438017e000a08b88018c0144006304630018c0c1c006304750018c11c4006304730018c1ea4006307db0018c11dc006301e10018c017c006300310040c15ac0103056f0040c192c0103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d3002fc0c3400bf0a23002fc014400bf0bab002fc11d400bf0471002fc11cc00bf07a9002fc1f6c00bf0477002fc114400bf044d002fc112c00bf07fd002fc0e3c00bf0c6d002fc0de400bf03e9002fc188400bf0acd002fc302400bf011b002fc190c00bf0105002fc1fa400bf055f002fc156c00bf0557002fc154c00bf0081002fc017c010b) (ReplayFast.packedGroup 1 0x2fc18bc00bf063b002fc15ac00bf0be9002fc17dc00bf064b002fc15bc00bf056d002fc118c00bf0031002fc218400bf))))
def a4 : List (Nat × Nat) := [(24,0x1900c105f02bc132093), (25,0x3880c806282f0170093), (47,0xe203f41f00c105f02bc132093), (64,0x3a007101820b1057824c0fe07102f014003a011), (87,0x4041fa0c50608280132093), (181,0x7f03f01f009c04982000b004f01f00ec06e01c), (183,0x1c508083f81f80e407083201820ac04c824c12005801d80dc03e008), (191,0x38a0fe07e0390182099049824010003b01b807c03a010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d85ec8043601da010d8257804360e02010d808980436021a010f83d18043e0c8203de8076c292c01db012d0076c067c01db00cb0076c14cc01db09b90076c05941369008d86008023607b2008d81d1802361746008d86638023602a2008d80768023602860758801bc016c006f0c01001bc00c4006f0a23001bc2eac006f0051001bc118c006f0861001bc074c006f04b7001bc040c006f0b8d001bc335c006f0471001bc321c006f034b001bc0d24006f030d001bc0c84006f0477001bc11d4006f0473001bc17fc006f00f9001bc0d0c006f00370046c0f04011b03d90046c0dcc011b03990046c0f9c011b035b0046c0fa4011b00b90046c101c011b05e50046c036c011b00290046c1094011b05750046c003c011b04170046c2aac011b06e90046c043c011b00950046c028c011b018f0046c1e64011b0cf90046c1e24011b009d0046c1614011b043f0046c16e4011b00230046c059c0119003785d5800de006200378190800de144600378231800de10c200378186800de03a60037802d800de096e0037866b800de00a200378081800de01f200378235800de1802003785c6800de09ce003781a5800de06920037801b805a60c0a01698582805a606c2016981ac805a60172016982a7805a6183e0169806d805a60aa6016983bd805a60aae01698656805a60ab601698091805a60abe016980a283332006f005b001bc3004006f0463001bc00c4006f0861001bc074c006f0bd9001bc2eac006f0321001bc288c006f030d001bc12dc006f0cd7001bc0144006f0103001bc03e4006f046b001bc2e34006f04e7001bc0d2c006f000f001bc00dc02d3037100b4c0efc02d307a300b4c0f7c02d3002900b4c02e402d30a9300b4c048c02d3014500b4c147402d304af00b4c04340c81014581a38051616f6014580de8051604b2014581028216a006f0bab001bc0144006f0031001bc288c006f0463001bc2184006f01d3001bc016c006f04b7001bc040c006f0c01001bc003c006f0bd9001bc0c84006f030d001bc335c006f00f9001bc11ac006f0b8d001bc0514006f0af3001bc001c006f0113001bc224c006f003700b4c048402d30aad00b4c1414095d0145802d805160bca014585d58051600a201458018805161446014582318051610c2014580e980516096e0145808180516180201458007805160642014581868051619ae0145807c8051608d6014585c6805160696014581a4805160c9a014582b0805160aba014582ac805160aaa0145823b805160a9e014585bc805160aa6014582c880516069a014582ab805160172014582ad805160abe014583f48051616a201458321805160aea0145831080516026a014580428051605d20145812c8051619aa014581028051603fe0145826a80516184a014582c680516037a0cd2809ac1094026b011305554040e1802010383268040e0ac2010382ae8040e0ab2010382aa8040e0aa20103857a8040e19c20103832a8040e10ea010381c48040e070e010385bc8040e0a960103860f8298a010f00870081c00c40207005b0081c139c0207034b0081c118c020708610081c11dc020709850081c332402070a650081c119c02070adb0081c2eec02070a350081c1324020701c30081c0ae4020701db035d403e6180200f985c6803e6069600f981a4803e60c9a00f982b0803e60aba00f982ac803e60aaa00f982a8803e6020600f98579803e606da00f981bd803e606e200f981b9803e610ee00f981bc803e60a9e00f9806d803e601f201358088804d60886013580db804d60aa601358463804d6117a013582ab804d610ce013582af8156a02070c010081c2e34020704250081c040c026b00b9009ac04d4028b036300a2c0fac028b03e100a2c003c028b0bc90555404d6084a01358600804d6171a0135808b804d6022a01358082804d6036e013581b0804d607be0135800782aaa022f0425008bc0f64022f035b008bc001c022f0117009ac003c145901058212804160052010586008041617b20105808a80416154a010582578041607fe01058091804160ef608348081c300402070b8d0081c0f04020706050081c0efc020703c70081c0f24020701b70081c2f64020701150081c001c020704af0081c048411250087802d8021e19ae008780188021e09ce008782318021e10c2008781868021e1446008780288021e1756008782628021e0492008784fc8021e00be008785858021e07960087805c813a200bf0ca3002fc074c00bf030d002fc2eac00bf00bd002fc021400bf0029002fc017c010f01af0043c1964010f064300714017e1756005f805e8017e010a005f86518017e1802005f80be8017e00be008780d28021e030e008781e08021e17b200808042c33dc06d90081801480206022a0081844c812ba00bf0bab002fc0f1c00bf0379002fc0fa400bf01a900c34016e08c6005b80188016e10c2005b81868016e08ea005b82388016e08e6005b83d48016e0fb6005b823b8016e0ad6005b83258016e17d2005b802f8016e00b600818636802060ffe03f0802dc017c00b7056f002dc119c00b7056b002dc2fa400b7076f002dc15b400b70463002dc00c400b70861002dc074c00b7030d002dc288c00b70051002dc2eac00b70475002dc11c400b70473002dc1ea400b707db002dc11dc00b7044d002dc112c00b70b8b002dc224400b7062d002dc200400b702a3002dc135400b70391002dc21f400b7037b002dc196400b70363002dc0fac00b7086b002dc1a3c00b70089002dc302400b7011b002dc041400b702fd002dc020400b70085002dc2b6c00b70333002dc17a400b701ef002dc31bc00b705d7002dc1a6c00b70301002dc0c4400b70835002dc016c0d490085832c802160ad6008585f48021608ea008582388021608e6008583d4802160fb60085843e802160bee0085826280216065a0085831980216100a0afe802fc1dbc00bf056f002fc00c400bf0463002fc017c010b049d0042c2844010b02f10042c33bc010b02a30042c12040d05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54f0046c2b94011b054b0046c00a4011b008d0081c0f8c020701850081c02f40209008d860080236001e008d85ec8023605d6008d84b1802360d06008d805c8023617a6008d822d80236020a008d828281b72010f07350043c11dc010f09f90043c2994010f0b27056d400de00620037802d800de09ce0037825b800de180200378231800de10c2003780e9800de061a00378511800de00a2003785d5800de08ee00378228800de089e0037866b800de0206003785c6800de006e008784c28021e1992008780438023608ce008d810f8023616c2008d85eb802361472008d818a802360382008d8679802360682008d856d80236016a008d82b980236065e008d8042802360856008d827a80236011a) (ReplayFast.packedGroup 2 0x40e18020103860f8040e0ef60103809a8040e020a03628046c3004011b0bdf0046c1cd4011b04630046c1134011b044b0046c1a3c011b02fd0046c2eac011b064d0046c0e1c011b03710046c0f84011b03590046c0e5c011b07e70046c2f24011b05570046c154c011b))))
def a5 : List (Nat × Nat) := [(27,0x1f00c105f02bc132093), (45,0x3880c105f02bc132093), (47,0x38a0fe07e03e01c80e006082d814209904981fc07601f), (64,0x10007d03d01840bc05001d808003e01d), (66,0x38a0fe07c038016c09c04980f804001c), (67,0xf907403901b00c105f02bc12603a), (70,0x1c507c83a01c00d8066030417c09e04c824c1200610260120076020), (118,0x2c20f805b02b012609004001fc0f404f02080f8078020), (124,0x1c507e03e01c00cc05b027012609002400ec04001f), (129,0x1c507e024c120080030817809a03e01d808003e01d), (130,0xe2824c12008003e81840bc03e01d808003e01d), (139,0xe0066024c12007d030017809e03e01d808003e01d), (154,0xc205e02680f807602000f807402200e), (162,0x357839018a0c105f02f01700af04982040f2061)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8239802360f52008d83ed8023608ee008d86368023607e2008d80d382b32010f00130043c00c4010f0b210043c0d2c010f02290043c118c010f0a0f0043c333c17a1005b80d28016e035a06468028c188400a301a5032c400560026001582388005600620015859080056190e0015860080056045a0015811780056049200158648800560696001581a4800560446001584c28005603fa0015811480056063e00158231800561756001583268005608ee0015857980056103a001581bb8005606f2001581be8005606da001582a7800560aea0015820b8005602ca001582a9800560aae001582ad8005613fa0015858f800560abe001583f4800560b660015800a8014603aa00518511801460ee60051853480146064e005180288016e06f6005b80d2805aa00a3031f0028c11d400a304730028c11ac00a302f50028c095c00a3034d0028c108400a301b10028c269c00a302a50028c1a5400a306f10028c1b0400a3019b0028c0a7c00a300cb0028c01240fe900158009800560062001585908005606960015811480056045e0015818f8005617560015849f80056061a00848009c11c4002700310009c2c8400270c870009c30040027022d0009c08bc002702490009c32440027034b0009c08a4002702230009c0c7c002704630009c2eac0027064d0009c11dc002704750009c11cc0027033f0009c140400270013000ac2bcc002b05df000ac2074002b0377000ac0d9c002b0373000ac0df4002b036d000ac153c002b0575000ac154c002b0557000ac156c002b09d9000ac27f4002b0b1f000ac2564002b095f000ac157c002b07e9000ac190c002b07c3000ac16cc002b00150028c0dec00a306530028c11ac00a3049d0028c2cbc00a30b7d0028c1c7400a307770028c11f400a30c550028c06cc00a307310028c0ca400a306130028c25fc00a306b50028c067c00a30327037f40056130a001580d48005613e6001580cb800560332001580ce83392002705010009c11c4002700310009c2c8400270c870009c30040027022d0009c08bc002702490009c32440027034b0009c088c002709850009c07f40027031f0009c118c002704770009c004c002b0051000ac016c002b0cdf000ac0bdc002b0573000ac136c002b0239000ac0054010f00370043c145c010f0b390043c2ba412e9005b80188016e045a005b85908016e045e005b81248016e0446005b84c28016e0452005b823a8016e08e2005b82398016e0f52005b83ed8016e1356005b84358016e10f6005b81e18016e0bde01868028c004c00a300310028c08b400a30b210028c08bc00a302490028c088c00a309850028c00a400a304250028c140400a304710028c321c00a30c010028c324400a3034b0028c07f400a302290028c0c7c00a304630028c2eac00a3046b0028c0bc400a30b2f0028c255400a305170028c0d0400a30b7d0028c1ddc00a3085b0028c309400a303c30028c152c00a309290028c1e2400a300a305f04004e0062001381168004e1642001381178004e0492001381118004e130a001380148004e084a001382808004e08e2001386438004e1802001386488004e0696001381a48004e03fa001381148004e063e001382318004e17560013823a8004e08e60013819c8004e1416001380288004e08d60013824e8004e1422001381788004e165e001384aa8004e0a2e0013838e8004e08fa0013862a8004e0e620013860b8004e0652001383098004e0d9e0013835a8004e0ce60013852b8004e064e001384bb8004e035e001380098016e01d2005b81ad8016e16de08d88028c00c400a30b210028c300400a30a0b0028c0ce400a304710028c321c00a3022d0028c08bc00a302490028c324400a302230028c261400a3031f0028c118c00a305ef0028c005400a300370028c074c00a306650028c218400a303270009400de008a00378071800de020a0037832c8190a002b0031000ac08b4002b0b21000ac08bc002b0249000ac088c002b0985000ac08a4002b04c5000ac2624002b03eb000ac2be4002b018701e04004e0062001381168004e1642001381178004e0492001381118004e130a001380148004e084a001382388004e190e001386008004e1922001381a58004e06920013818f8004e08c6001382268004e0892001382238004e0896001382228004e008a001383808004e0a3a001380908004e025a001380978004e002a001380748004e002600378295800de03a6003784bb800de0af200378353800de09aa003782a5800de05fa00378290800de0ef2003782b9800de02760037807881c1a006304630018c2eac006304c50018c11340063044b0018c014400630031001bc288c006f0861001bc0c34006f01d3001bc016c006f034b001bc3004006f04b7001bc139c006f00370043c0a8c010f068f0043c09b4010f07350043c021c011b010d0046c0234017b03e5005ec2bf4017b03eb005ec0dcc017b035b005ec22c4017b0b8d005ec045c017b0af9005ec02e41235008d8086802360062008d802d8023609ce008d801b802360546008d81a58023608c6008d8226802360896008d83478023604da008d8043802360e6a008d825b802361802008d84308023603a6008d8186802361446008d81908023600a2008d85d58023617be008d8046802f6017a010385f48040e05d6010383418040e0676010380818043e06f6010f81ba8043e084e08288081c307c02070c010081c2f7c02070bc90081c1094020701030087c20a4021f038b0087c0d74021f03c30087c1dec021f00b905554040e084a010381c88040e0792010381b18040e0ef60103805c82aaa017b0c01005ec2f64017b0bdf005ec11d4017b0471005ec11cc017b07a9005ec1f6c017b0249005ec17bc017b010f005ec2f24017b0029005ec1094017b0103005ec2a94017b00bd00a1c02ac02870ce300a1c104402870829043e4043e06f6010f81be8043e107203748086c00dc021b005b0086c0d2c021b00310086c118c021b02050086c0bdc1675) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf180788040e0792010381ea8040e02ca0103841b8040e026e010380d181a8a01e300310078c08b401e30b210078c08bc01e302490078c088c01e309850078c005401e300290078c300401e302290078c061c01e3009901cf402f608ea00bd8238802f608e600bd83d4802f60fb600bd81eb802f610fa00bd81e5802f6075600bd806b802f601fa00bd809b802f6082e00bd80a3802f611d600bd84e4802f602f206e48046c288c011b01d50046c004c011b00310046c07f4011b022f0046c2c84011b04630046c11d4011b04710046c11cc011b07a90046c1f6c011b03470046c1364011b05730046c095c011b04690046c021c011b008d005ec016c017b087d005ec06d410f5008d823a8023608e2) (ReplayFast.packedGroup 2 0x207031f0081c2554020702570081c292c020709a70081c032c020700d1037c403c6011a00f183b9803c6064e00f18511803c608e200f18018803c6164200f18643803c6180200f18116803c6045e00f18124803c6192200f181a5803c6069200f18114803c6063e00f1805e803c6029a))))
def a6 : List (Nat × Nat) := [(9,0xf906082bc132093), (10,0xc1057826412601c), (24,0xc105f02bc132093), (27,0xe283f01c009304802000c205e01f00ec03e01d), (40,0xe820fc07c024c10207f), (45,0x1f809304081fc0f2040), (67,0x2000f1072033c1900c105782b0132093), (70,0x7e03901c20c10578264126081), (94,0x1fc0fc064031416c0ac04982000fc079038816009e045), (120,0x1f80e4070830415e0ac04c824c0f2071), (129,0x2000f806082fc1780b805b02c014009304001a0078029012007c03a008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143865f8050e03a6014380e08050e064e014380a1805360c4e014d81ad8053616e203e480a1c1bf40287012d00a1c067c0287095100a1c1bbc028709e901b54045e0ad6011781a58045e04e6011781378045e04f2011781948045e096e0117823a8045e08e6011781858045e0d26011781788045e08c60117824e8045e124e011782358045e1756011785978045e0682011785088045e01ca011784c28045e1946011786008045e0692011780098045e060e011782288045e089e0117810f8045e063e011780818045e12ee011784c08045e056e011780748045e0c9e0117839a8045e1852011781938045e067a011782438045e0e96011781478045e0ae6011784cf8045e14a20117852a8045e1416011784098045e021e0117845a8045e0dfa011781eb8045e06ca011781dd8045e02c60117840c812ca021f0c010087c189c021f0b7101ad4040e04f60103813c8040e08d6010382648040e1102010383378040e047a0b448072c15ac01cb0ca30072c300401cb034b0072c11ac01cb00130072c118c01cb0bab0072c11d401cb04730072c17fc01cb005f0072c127401cb0a110072c0bc401cb0b2f0072c0d0401cb071d0072c126401cb047d0072c315401cb07310072c305c01cb03290072c184c01cb06cf0072c1ad401cb03270072c03c401cb00310072c03940207036b0081c0df4020703730081c0dbc02070a210081c055c020700fb0081c294402070b170081c067c095100f18226803c6089600f1839c803c603a200f180f2803c6168a00f184408132201cb04470072c11cc01cb056b0072c17fc01cb04750072c0bc401cb034b0072c11ac01cb0bab0072c2cbc01cb071d0072c11f401cb04630072c127401cb07310072c1b3c01cb051f0072c315401cb06130072c09cc01cb04970072c25c401cb0a110072c004c01cb030b0072c2e6c01cb06c50072c023401cb01d30072c27fc04b9008d823a8023608e6008d8185802360d26008d80148023605e2008d82ff802361946008d8600802360696008d81a48023601d2008d832780236051e008d82b9802360086008782048021e01460834802fc15ac00bf05ff002fc328c00bf0c01002fc0d2c00bf0349002fc004c00bf0463002fc2eac00bf0bd5002fc24fc00bf0b4f002fc0c3400bf0031002fc2e6c00bf0015002fc021400bf00e3002fc20d400bf0643002fc00f400bf0095002fc028c00bf0123002fc063c00bf078b002fc2f9c00bf0441002fc331c00bf079f002fc33340aad003183c18296a002b000f000ac005c06a9001382318004e08e2001380188004e063e001381118004e045a001385908004e045e001381148004e03fa001384c28004e0692001381a58004e1802001386438004e0492001386488004e00260015800a8017e0052005f80438017e127e005f85a78017e061a005f81218017e0482005f811a8017e035e005f80718017e0ae6005f828b8017e0c86005f84d08017e0f16005f802f80236011a00e580078039601d200e583bd80396096e00e5860f80d62011b0c010046c11c4011b0c870046c3244011b00e30046c190c011b06250046c282c011b078b0046c20d4011b00e50046c048c17510087800a8021e0026008782388021e0062008785908021e190e008786008021e045a008781178021e0492008786488021e0696008781a48021e0446008784c28021e03fa008781148021e08c60087823a8021e08e6008782228021e03aa008785118021e010e008d82358023605ea008d828b8023604ae008d823780236069a008d8152802360d2a008d830380236053e008d814e8023601d2008d828380432010f07730043c0c9c010f0a230043c004c010f04710043c00c4010f0b210043c321c010f0c010043c08b4010f022f0043c0924010f0c910043c0d2c010f03490043c088c010f09850043c08a4010f031f0043c118c010f064d0043c021c011b05170046c097c011b0b1f0046c1434011b02390046c1394011b09c70046c155c011b04430046c016c011b017d0046c30840f3d0087800a8021e0026008780188021e045a008785908021e045e008781248021e0446008784c28021e04520087823a8021e08e2008782398021e0f52008783ed8021e08ee008780468021e010e00f181e3803c618da00f180c380fc2010f008d0043c288c010f00150043c00c4010f022d0043c2c84010f022f0043c0924010f02230043c2614010f02290043c11d4010f04710043c11cc010f07a90043c1f6c010f00f10043c040c010f010f0043c08e4010f02370043c15cc010f06470043c021c022f03c3008bc061c10f5010f80818043e01e2010f80468043e0ee6010f81938043e08c6010f826f8043e05fa010f85118043e03aa010f800a8043e0026010f82388043e0062010f85908043e190e010f86008043e045a010f81178043e0492010f86488043e0696010f81a48043e0446010f84c28043e03fa010f81148043e146a010f827b8043e135e010f80748043e021a010f812b8043e05f6010f80b780f0a021b04250086c0c7c021b0a4b0086c010c021b09a70086c20d4021b00cf00654040e01e2010380468040e00260103827d8040e088a010382388040e1446010380188040e1642010381a58040e08de010381118040e130a0103800a8040e084a010381168040e045e010381248040e03fa010381148040e063e010382318040e08a2010382258040e08d2010385648040e09aa010385e88040e083e0103814f8040e1382010380e48040e03f6010382b98040e133e010383a08040e00860103863f8032a01e3008d0078c004c01e304fb0078c111401e304710078c288c01e300310078c2c8401e3034b0078c11bc01e304630078c137c01e302fd0078c075401e302230078c261401e300150078c109401e3022d0078c08bc01e302490078c07f401e302290078c114401e3044b0078c03c4020704690081c2b2402070a350081c135402070bd10081c0c3c020701390081c0a7c020701030086c2704021b02450086c07240ae5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6cd0087c1c54021f06cb0087c1c24021f03350087c09d4021f02710087c25dc021f02b70087c2cfc021f0c710087c193c021f0c290087c0c7c021f04870087c0a3c021f05730087c267c021f0a510087c2954021f0a0b0087c204c021f010f00a1c1b840287016306234045e0ad60117825b8045e06160117823b8045e01ca011784c28045e05e2011781a58045e08d6011785d58045e165e0117816d8045e15b6011781a08045e08c6011785088045e093a011786518045e1802011781a48045e0686011780098045e060e011782248045e06520117808b8050e0436014383948050e03e20143859b8050e0f220143812c8050e04ba014386388050e09aa014381a68050e177e014385288050e0832) (ReplayFast.packedGroup 2 0x21f04750087c11cc021f030b0087c1a4c021f02f10087c118c021f049d0087c11dc021f00e50087c2614021f056b0087c0d2c021f046b0087c2eac021f0b2f0087c0b6c021f0adb0087c249c021f0ca30087c3004021f00130087c0c1c021f04b70087c045c021f))))
def a7 : List (Nat × Nat) := [(9,0x6082bc132093), (10,0x15c093048013c03e00f), (24,0xfe057027812601e), (47,0xfe07c03801820b604c824c10003b), (67,0x10007f03f41f20e0062830417409302f00f807602000f807403400e), (70,0x38a0fe07e83e41dc0e006803281900c606082b812609001f00ec03e01d), (114,0xfe07e83801820b604c824c10003b), (120,0x1fa0e906683141820aa052827c132093), (129,0x3f41ba0cd062830417e0aa0540294132093), (134,0x7c030417e0b604982000bc04101d807c03a00e), (135,0x7f03f41f20e407003341820b604c824c10001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x197813381a3a0323047700c8c2b840323056b00c8c12dc0323034b00c8c11d40323044900c8c111c0323018100c8c1cbc0323018500c8c117403230c5b00c8c1aac03230adb00c8c168c032302e300c8c0b9c0323026100c8c0a3c03230ba5035c4061e04d60187813181ae2030b05cb00c2c19b4030b04910393406060ad6018181a5806060386018182298060618320181839f81c92021f056b0087c0d2c021f093f0087c0c34021f0b4f0087c2f54021f00e50087c2d84021f05ff0087c0ba4021f00130087c118c021f0bab0087c1124021f04450087c11c4021f05110087c11bc021f0bd10087c0bf4021f010f00c0c0c7c0303024300c0c08f40303057300c0c2f6c0303018100c2c0b1c030b091500c2c114c030b065f00c2c1c9c030b027b04c9406060ad601818600806060696018181a4806060c9a018182b0806060aba018182ac806060aaa018182a88060602ce018185ef8060617b2018180c08061607020185832a80616070a018584398061610ea018581bf806160716018580a7806160a960185806c8061614c608e080c0c15ac03030c0100c0c2f640303001500c0c0604030b002900c2c038c030b083500c2c1474030b064300c2c3094030b012300c2c1884030b0b4d00c2c157c1985016782628059e15fa016781d98059e06e6016781e78059e06b6016781f28059e07460167800a8059e029e0167807f82382021f056b0087c0d2c021f0b4f0087c118c021f0bd10087c1114021f04710087c11bc021f093f0087c0c34021f0bd50087c0394021f0b610087c17fc021f02e90087c11ac021f00130087c2eac021f04770087c043c02cf016700c2c0d04030b02d700c2c2b6c030b032f00c2c0614030f057300c3c273c030f0a4b00c3c1084030f099700c3c2c3c030f00cb00c3c156c030f012d00c3c157c030f0ccd03c240616064601858231806160a220185817e806160ad6018581a580616169e018585e880616127e018581868061617aa0185860080616069201858009806161756018581a680616141e0185812c8061602d20185818d80616171a018585cd80616002a018584218061617b2018580c08061601c60185841a806160c86018586128061600da018580ad806160c420185840980616168204b080c0c15ac03030c0100c0c0d2c0303034900c0c19340303056100c0c15740303055900c0c15540303055100c0c0c140303037700c0c0dac0303036d00c0c0dbc0303037500c0c21dc0303036900c0c053c0303092d00c0c03641779016f8144805be05c206b880b3c118c02cf051100b3c0bf402cf056b00b3c0d2c02cf0b4f00b3c2f4402cf093f00b3c0c3402cf0bd500b3c2d8402cf02e900b3c300402cf034900b3c11ac02cf001300b3c2eac02cf064d00b3c158402cf055d00b3c156402cf055500b3c154402cf047500b3c11cc02cf030500b3c050c02cf032b00b3c169c02cf034d00b3c283c02cf025900b3c0c6c02cf016900b3c2e6c02cf001500b3c210c02cf016700b7c2f6402df032900b7c197402df033500b7c05ac02df037700b7c0dac02df036d00b7c0dbc02df037500b7c21dc02df036900b7c053c02df092d00b7c03641779016b8600805ae002a016b8071805ae106a016b8612805ae02b6016b840981b8202d3064f00b4c15ac02d30c0100b4c0d2c02d3034900b4c193402d3056100b4c157402d3055900b4c155402d3055100b4c0e0c02d3038100b4c195402d3038500b4c0e2402d3087300b4c21d402d3063500b4c0dfc02d300b700b4c053c02d3054b00b4c036402d300fb00b4c298c11c1016782b58059e1802016783268059e0ac2016782ae8059e0ab2016782aa8059e0aa2016785cd8059e002a016784218059e17b2016782578059e02460167808e8059e106a0167836e821da0287067d00a1c19fc0287048703914043e0ad6010f85b08043e0bfe010f81748043e1802010f81a58043e0692010f80098043e08c6010f823b8043e08ea010f82398043e0892010f81638043e12d2010f848a8043e122e010f81a68043e0e4e010f824c8043e0b4e067e8072c15ac01cb034b0072c004c01cb04630072c114401cb044b0072c0394021f010f00a1c24fc02870b4f00a1c059c02870bd100a1c050c02d3024100b4c2ff402d30bd700b4c0b741591016785d58059e0ad6016781a58059e127e016781868059e01ca016780e08059e016a016780428059e0026016785ea8059e0062016785a78059e19460167823a8059e08e6016782388059e029a016781218059e1496016782158059e17fa016785eb8059e0682016780b28059e01960167838c8059e0336016784f48059e1492016786638059e187e05c480b2c263c02cb099d00b2c21c409a9015183ce8054606aa015185c08155a029b04b700a6c0c84029b0c0100a6c1934029b056100a6c1574029b055900a6c2884029b0baf00a6c1e74029b058f00a6c0ecc029b0c7300a6c12fc029b055700a6c153c029b012306574050e0026014382b58050e1802014381a58050e021e014385ea8050e0062014385a78050e002a014380728050e127e014380e08050e1946014381a48050e08d6014380a1805360486014d8510805360ae6014d85c8805360f0e014d81d980536075e014d80158053617ba014d806b805360212014d852e8053611d60bb880a1c043c0287056b00a1c0d2c02870b4f00a1c118c02870bd100a1c11140287047100a1c11bc02870bab00a1c24fc0287030d00a1c0394028701c100a1c02d40287008500a1c30040287034900a1c11ac0287001300a1c11dc02870bfd00a1c2e9c0287096900a1c238c0287020700a1c245c0287034d00a1c292c0287042b00a1c2e4c0287098f00a1c032c02870b6505b54043e01ca010f84c28043e0ad6010f81a58043e0026010f82318043e088a010f82388043e1422010f81788043e022e010f82378043e021e014380188050e03a2014381128050e12660143856a8050e03e20bfc808bc0bc4022f046b008bc2eac022f02a3008bc2cb40e69) (ReplayFast.packedGroup 3 0x4b700d5c1a840357034b00d5c0d240357064d00d5c15840357055d00d5c15640357055500d5c15440357044700d5c0cac035702e700d5c1aac0357065d00d5c11740357033500d5c199c0357047d00d5c0ccc0357072500d5c26a4035704d500d5c194403570b4300d5c107c035701a500d5c06ac0363038700d8c21d40363037f00d8c31ac03630a7901c5406ae0ca201ab82b5806ae0bfe01ab8600806ae0c9a01ab82b0806ae0aba01ab800a806ae034e01ab8579806ae128a036a80d3c3004034f00e300d3c20d4034f0c2500d3c056c034f0a0b025340696086e0a3c80ccc11d40333047300ccc11240333028f00ccc168c0333047d00ccc0b5c0333072303584065e089a019782258065e04d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56b00ecc0d2c03b30bd500ecc2d3c03b3064f00ecc043c03b304b700ecc118c03b3019700ecc06c403b3047700ecc2b8403b3019900ecc300403b3034900ecc0d3403b3093f00ecc0c3403b30b6100ecc11ac03b30bab00ecc096403b30bdb00d5406c6089a01b18225806c604c601b1813281a3a0357031f00d5c11c40357047500d5c15ac0357) (ReplayFast.packedGroup 0 0xecc039403b302e900ecc004c03b3))))
def a8 : List (Nat × Nat) := [(114,0xfe07e83901c00c105b0264126080), (135,0x1fa0f807203801900c105b0264126080), (139,0x1c507e83e41c80e00648304132093), (161,0x8003fc1f40f806f035817c0b6), (166,0x1c507f03801920ae04e024c10007f02000f804001f), (168,0xe2833815c093048018405c00e), (178,0x6482b815a0990498240082031), (179,0x1e00e006402b815809e04e024c12006002780f8076020), (180,0x7f83c01c00cf06402f816c0ae056027813809304800ec04001e), (181,0x1c507803801900ae049824010006c02f014007c03b018008003e01d), (183,0xff07d83b81d00e706f833c14c04f), (192,0xc905c02d81600ae05682a4132086), (194,0x5e02e81600ae056829011808a), (195,0x3d81dc0e706c832418a0a6), (200,0x4001fe0fd072037019e0c905f82f01740b805b02c015c0ad04c824c11c08c), (203,0x1a20c906282e0132093), (204,0x10007f83f41f00ee06f034019e0cc06302d812608e), (210,0x3c012607903501a408a029), (211,0xe283c01c009304802000d806802f00f8076030010007c03a00e), (213,0x4001fe0fd07c03c01c80e006f832417e0bc05c02d81600ae05602781380930480200076020), (216,0x1920c706282e0132093), (236,0x7e83e01c80e0067830416c0b00560264126080)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a782318069e08e601a782288069e089a01a782258069e08e201a780e98069e157e01a7855d8069e13fe045e8043c2614010f0ca30043c3004010f00130043c0644010f0bab0043c0594010f08350043c021c034f012300d3c044c097d010985f48042605e2010980578042604820a0c8043c004c010f0baf0043c12dc010f0bab0043c0594010f09850043c00a4010f05730043c328c010f01910043c118c010f00870084c0424034f0b4f00d3c2f44034f0a0f052e40646098a019181d98064614420af880b2c0dac02cb0a2101be4042618020109850580426130a010986518042600520109841a80426010e0109828e804260246010985c8804260212016585a681f92021f0c010087c0054021f0ca30087c1314021f014d0087c12dc021f0b0b0087c2be4021f03650087c04d415ed010385f48040e08d6010380098040e08c60103812c8040e05e2010385068040e0c960b908078c2fa401e3046b0078c004c01e304630078c08f401e302510078c039401e3064b0078c185401e30b910078c0a8c01e308a105634039617d200e580098039608c600e5822880396089a00e58474803960c1200e5850680396042e00e580ef8284201c7046b0071c004c01c704630071c2eac01c7064d0071c158401c7055d0071c156401c704c50071c11dc01c704490071c111401c704710071c15ac01c7034b0071c300401c700e50071c0ba401c70b610071c17fc01c700e30078c127401e30a110078c2cbc01e301170078c0c3c01e302d70078c11bc01e307270078c2b6c01e30c750078c0b3401e3065b0078c0ca401e302790078c09ec01e30c290078c0c9c01e303310078c0adc01e300f10081c1324020701030087c07ac021f08810087c19bc021f0b450087c0c6c021f02530087c0c34021f010f00b2c2c6402cb0a9900b2c153c02cb012500b2c312c0b1d010f842182bf201c7056b0071c039401c70b610071c17fc01c702e90071c0d2c01c7046b0071c004c01c704630071c2eac01c704750071c11cc01c70bd50071c24fc01c70b4f0071c0c3401c7010f0071c07ac01c700e300b2c15cc02cb05a700b2c30dc02cb024300b2c292c02cb042100b2c050c02cb034100b2c05940323099700c8c2c3c032300cb00c8c156c0323012d00c8c157c03230ccd03c2405960ad6016582b9805960842016585258059603d6016582228059608920165825b805960ba6016582388059608ea01658350805960bfe0165860080596088e016580b28064603b2019180c08064601960191819a8064605860191826a80646019e019180b080646032201a785c6805ba0323038f00c8c222c0715016f8600805be0c9a016f82b0805be0aba016f82ac805be0aaa016f82a8805be002a016f841a805be15e6016f81b9805be16f208768071c004c01c700e50071c2d8401c7056b0071c0d2c01c70bd50071c07ac01c704630071c043c01c701b10071c065c01c704450071c2eac01c704490071c2d3c01c704b70071c174c01c704710071c11d401c706a10071c193c01c7093f0071c0c3401c705ff0071c0ba401c70c010071c0d2401c7046b0071c11dc01c7034d0071c2b8401c701990071c0cac01c701910071c005401c701ab0071c05bc01c7096d0071c076401c703350071c07a401c706ab0071c117401c701850071c08f401c702070071c1abc01c704d50071c0cf401c7031b0071c15ac01c70c010071c038c034f036d00d3c0dd4034f014f055e4038e01c601a780d3807be0c8601ef8612807be0272062080f4c0ba403d3046b00f4c114403d3044b00f4c0b9c03d302df00f4c096403d301f7022f407660d7e01d9832e8076608ba01d9816b807660e4e066a80b7c2eac02df001300b7c039402df0b6100b7c15ac02df034b00b7c2d3c02df093f00b7c0c3402df010f00b7c12dc02df0bd500b7c07ac02df02e900b7c193c02df046300b7c065c02df01b100b7c11dc02df0ae100b7c066402df032b00b7c064402df0c0100b7c005402df01ab00b7c11cc02df01d900b7c0c6c02df023d00b7c076c02df016f00f4c283c03d3062900f4c1a5c03d303350094406ae098a01ab81b5806ae076601ab81aa806ae026a08688094c13540253056b0094c3004025300150094c19340253012900d5c23fc0357005300d5c155c0357036d00d5c181403570b2501cf404a60ad601298600804a6002a01298226804a60896012980d5804a617b201298094807a6064e01e98347807a605fa01e980f0807a60dba01e980e1807a6007201e9841a80dc203c3056b00f0c300403c3060500f0c297c06a501c3809a8070e119e036880d5c0d6c035703d900d5c233c074501298600804a617b201298380804a60246012980948078202df047700b7c2b6c02df031b00b7c0cac02df0ae100b7c11c402df047500b7c12dc02df06a100b7c300402df044d00b7c112c02df06bd00b7c199c02df01c300b7c0ae402df065d00b7c1a3c02df016f00d5c0c9c0357031100f44064601ca01918174806460026019182b5806460696019185ea80646169e0191832780646021e0191825b8064608c6019180cb8064603620191823b8064615c2019180cc80646065601918600806460692019181a680646088a019185d5806460892019182e98064608e20191823a806460d420191849f80646061a019185b0806460bfe01918235806460c9a019182b0806460aba019182ac806460aaa019182a880646070e019181c0806460caa019181c48064610e60191843a80646183e01918089806460a960191853180646168e0191818d80646176e019185ed80646032201aa80f5c2e6c03d7038300f5c02dc070101e98327807a6180201e980ee807a617b201e98380807a6024601e980b1807a6025201e980f0807a6070e01e981c0807a60c6a01e983af80dfa03c3001500f0c298403c3083500f0c1f1c06d101dd82628077615fa01dd81d98077606e601dd81ad8077607ca01dd81d180776002a01dd85cc80776029e08e080edc11f403b702d700edc1c8c0d5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x130043c118c010f0bab0043c1934010f05610043c1574010f05590043c1554010f05510043c11d4010f04730043c111c010f04450043c11c4010f00310043c021c011b06390046c205c011b03490046c3004011b01090046c06ac011b034d0046c2614011b05eb0046c03c4011b02430046c269c011b023f0046c2184011b0c3b0046c11bc011b05a10046c1274011b0b2f0046c15ec011b03410046c1c74011b09710046c3154011b0b310046c0afc011b02730046c09ec011b0b9f0046c1a2c011b01670046c2c3c011b00150046c023403bf0b81043b403c608c600f1831c803c6035600f184c2803c6180200f181a4803c6069a00f18084803c6098600f18009803c617d200f18018803c6102e00f18235803c6175600f18326803c60ac200f182ae803c60ab200f182aa803c60aa200f1823b803c608e600f18228803c6089a00f18223803c601ca00f18474803c6141a00f1810b803c60a1e00f1810a803c612ee00f184c0803c6093a00f18597803c6022e00f182bd803c60b8600f1828f803c6185600f1800a803c602ce00f184cb803c6068200f1860e803c6166200f18587803c6011a00f185c0821da010f00e30043c118c010f00870078c171c01e306150078c040c01e300f104304021e17d2008782358021e0026008782318021e1802008780848021e034e0087800a8021e0356008780438077e063e01df8072809620357060900d5c2fa4035705ff00d5c088403570bf705044069e08d6) (ReplayFast.packedGroup 0 0x43c038c010f0be90043c11ac010f))))
def a9 : List (Nat × Nat) := [(67,0x1fa0e4070031418209e04c824c100020), (113,0x7e83901c00c105b0264126080), (114,0xe283f41820be05b82c4132093), (129,0x7e830417c0b70580264126040), (135,0x38a0fe070032415c09c049824010004001f00ec04001f), (148,0x7003301700b605702b015009c04c824c120080036017807c03b01800bc04001f), (178,0x1fc0ae04e024c08001c), (183,0x38a11e07c038019c0ae04e024c12005e01f00ec04001f), (200,0x1fc0e0057024c0c0040), (211,0x10007e838018a0c104c824c122040), (213,0x38a0c105d82e016e093), (225,0x56027012606c030817809a03e01d80c005e026010007c02200e), (236,0x4001fe0fd07603701780ba05702b411808a), (237,0x10007f83f41f00ee075835817c0b6), (238,0x1e00e006602b815809e04e024c12006002780f8076020), (240,0x2d815809304800ec06002f014807c020008), (245,0x16c0ae04f024c07e03b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10381738040e05ae0103812e8040e0b4a010380e781ada01e7008d0079c004c01e700450079c0bd401e701d50079c111401e704710079c218c01e7034b0079c288c01e7046f0079c0a9401e705010079c118c01e700e10079c2f4401e7029f0079c1b0401e709d30079c11ac01e707150079c0cec01e704470079c1cbc01e704d50079c2eac01e709910079c11cc01e70c010079c0d2401e7034d0079c168401e70a530079c292c01e703230079c1dcc01e703270079c137c01e702fd0079c11dc01e704490079c0afc01e702c10079c0b7c01e707810079c2b6c01e706750079c286c01e70b430079c2d7c01e700cb0079c038c01e704cd0079c2d5c01e70a370079c04f401e706f70079c05e401e701710079c12cc01e7050b01e14038e0e6600e3836181ae201c300450070c075401c302f50070c118c01c3046b0070c218c01c3034b0070c300401c303490070c0d3401c30a530070c140401c3008d0070c292c01c304450070c11c401c30a230070c11bc01c302a50070c1dcc01c303270070c004c01c30bab0070c11d401c304730070c112401c304470070c26bc01c304f90070c1b1c01c300e10071c1b0401c7032b0071c274c01c700e30079c1a5401e704bd0079c089401e709850079c2b4401e7033b0079c03c401e700e70079c204c01e70c130079c1fa401e70b510079c190c01e706210079c1e2c01e700f30081c0cd4020700e50081c0ebc020703570081c0e84020708310081c04040207001104ed403ce054a00f384a7803ce0d6e00f3824b82aa201e302c1063b4039e180200e7823a8039e08e200e782398039e0f5200e783ed8039e10b600e783128039e10f600e783d58039e0fa20c128071c023401c700130071c011401c702f50071c075401c704450071c11c401c708630071c0d2c01c70a230071c11bc01c702a50071c140401c704630071c26bc01c700e10071c1b0401c709d30071c2eac01c709910071c111c01c704730071c300401c703490071c0d3401c705a10071c11ac01c70a530071c292c01c707730071c0c9c01c704df0071c0bf401c704770071c133401c70b610071c17fc01c700e30073c180401cf094f0073c0cec01cf03350073c039c01e3085d0078c0ed401e3038b0078c0dd401e3035d0078c0e9401e3005d0078c010c01e300290078c0014182900e782ff8039e180200e781a48039e102600e786098039e0fd200e783218039e0c4200e780728039e075e00e781c28039e06ae00e7851b8039e074200e7800b8039e00ba08c48072c04dc01cb081b0072c05e40ded00e382358038e05ce00e381708038e05ca00e3816b8038e04ba00e3856d8038e03c600e380f381ae201c304470070c011401c308630070c0d2c01c30c010070c0d2401c3034d0070c004c01c304490070c1b1c01c30bab0070c13e401c301d50070c0bd401c304630070c11ac01c30a530070c140401c3008d0070c292c01c304450070c11c401c30a230070c11bc01c302a50070c1dcc01c303270070c193401c305610070c157401c305590070c11dc01c303250070c09d401c3029d0070c0ab401c3094f0070c1afc01c304cb0070c0d0401c3033b0070c038401c70b610071c0b5c01c702d90071c2b6c01c70b0f0071c0cbc01c7055b0071c27f401c705770071c157c01c707e90071c18c401c7085b0071c190c01c701490071c188401c701370071c24c401c70179037b40386132200e1852580386180200e181a580386069200e180188038611f200e180748038601c200e3852a8038e0092035c8070c11c401c30c870070c300401c300310070c324401c303490070c204c01c300e10071c1b8c01c700e30072c2c5c01cb07190072c067401cb0a370072c039c01e500e381dd8038e07ae00e381f98038e0bf208448070c058401c301a10070c032c01c30b1702fc40236008a008d82228023608e2008d8431802360696008d85118023608de008d8152802360ee6008d81938023608c6008d826f8023605fa008d8600802360692008d817a8023603aa008d8280802360026008d85d5802360c9a008d82b08023608ea008d82398023617d2008d80d580236141a008d804680386130a00e1807180386069a00e184d3803860d2a00e1827e80386064a00e1814f8038604ea00e1813b80386053a00e182f880386129e00e1832f80386068200e1838e80386161e00e18199803860ab600e184fe803860aee00e182af803860c6200e1842d80386029600e180998038601c209248071c004c01c70be90071c011401c708630071c0d2c01c7008d0071c00c401c704450071c11c401c70a230071c11bc01c702a50071c1dcc01c703270071c300401c702f50071c118c01c704df0071c075401c705010071c11ac01c705730071c095c01c708a90071c0a4401c7028d0071c0a1401c700e30072c14c401cb020905e84038e063600e382318038e035600e384c28038e175600e380098038e17d200e380b28038e084a00e385c88038e0ae600e382388038e190e00e386008038e192200e385068038e063e00e383048038e064600e381a58038e08e600e382288038e089a00e380438038e135e00e385078038e03c600e3827c8038e14ba00e381098038e0d6e00e384098038e067a00e382cf8038e066a00e381978038e015e00e385a08038e026e00e380ca8038e0de203d68057c1a8c015f017903874021e0026008785ca8021e0636008785c88021e08c60087826a8021e17a20087820f8021e041e008780e78021e14ba0087835b8021e02720087819a8021e10a2070e8022c11ac008b00130022c118c008b04770022c038c008b0be90022c0114010f034b0043c15bc010f064b0043c1dbc010f05c70043c2e44010f01030043c1274010f0a110043c0bc4010f07650043c22ac010f0c1b027b4011601c6004585f4801160026004585d580116011a0045801880116010e004585278011602ca0045802280642011b046b0046c118c011b01d10046c08ac011b08610046c02bc011b025d0046c03940c29) (ReplayFast.packedGroup 4 0x1160026004582318011617560045823b8011608e6004582228011608e20045823580116008a008784318021e0a02008780ea8021e09be008785118021e05ea008781a58021e1802008782378021e054a008780468021e0212008780708021e0ae60087812b8021e1152008781488021e17c6008781468021e0512008781428021e0516008783998021e02ca008785ca8021e085a00878043804de135e013780f1804de03ce0137827c804de0d720137835b804de057e0ada8084c0a94021308630084c0d2c021302f50084c288c021301d50084c1404021302c70084c1b2c0213045d0084c03cc02130b450084c081c0213099305fc403ce058e00f3817a803ce08d600f381048254a01c300450070c075401c302f50070c118c01c3046b0070c218c01c3034b0070c300401c303490070c0d3401c30a530070c140401c3008d0070c292c01c304450070c11c401c30a230070c11bc01c302a50070c1dcc01c303270070c137c01c302fd0070c004c01c304750070c11cc01c300e10079c135401e70bd10079c1c5401e7029f0079c0cec01e706c10079c274c01e700f30084c253c021303410084c040c021306950084c2d4c021302250084c08fc021309850084c1c74021309710084c1a1c021303330084c2d0c021301a50084c26cc021306f70084c068c021301710084c14cc0213050b01e54040e08d60103823a8040e0892))
def a10 : List (Nat × Nat) := [(34,0x1fa0e40608264126080), (87,0x8003c81d80e206c034016009e030), (113,0x7f03e01e00ea074039c1ac0ce06302d815c0a6), (114,0x2000f207403881b80d80580248114070030), (115,0x7141fc0f006702e815c0ac04e024c120070), (120,0x8003f41f00f107203701a00ce066832012608c), (121,0x1fa0e1066830415a091), (129,0x8003fc1fa0fb076037c1b80d006703341820b8050024c122089), (132,0x3f41c20cd06082b4132093)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df81a58077e176201df81f28077e141e01df84b68077e09aa01df847f8077e074601df820a8077e000208cc80d0c300403430bd900d0c1e1403430a8101ad405ee02c6017b80ae805ee17d2017b82b5805ee0696017b81a2805ee02f601a180ce80686079e01a185d880686078201a181f280686141e01a184b68068609aa01a181d18068600e20a9680cec2fa4033b056b00cec0d2c033b046300cec2eac033b044d00cec111c033b044b00cec1114033b013300cec1c04033b04af00cec0c9c033b011500cec1a3c033b037500cec19e4033b02ed04b3405ee0316017b8231805ee1756017b8228805ee0896017b80a4805ee00f2017b8324805ee00fa017b826a805ee1592017b81a7805ee06b6017b819d805ee085e017b808a816fa0293015900a4c2fa40293056b00a4c300402930bab00a4c052402f7037300bdc1e1402f7039900bdc0f3c02f7035b00bdc157c02f7001100bdc1f2402f7055b00bdc1b6c02f7055700bdc195c02f7055300bdc152c02f7054f05724052602c6014980ac8052617d2014982b5805261802014981a58052606920149823180526175601498183805260c9a014982b0805260aba014982ac805260aaa014982a880526089a014982258052602660149838080526095e0149819380526022a0149856b805260d1e014985818052610ee0149817e8052601d2083c8099c2fa40267056b0099c30040267032b0099c133c17bd00e1823880386190e00e186008038606f600e1832c8038607d600e183238038606c600e1832180386170a00e185ec80386102600e1803e80386009e00e183f4803860dc200e180b1832f2017b008d005ec0114017b0013005ec11d4017b0471005ec11cc017b07a9005ec1f6c017b04c5005ec11dc017b00bd0070c0384026708090099c27b4026708010099c21bc02670a21043e40386002600e180a580386017a00e185d58038602ca00e1804680386032200e1819a80386008a00e1823180386098a00e182228038608e200e181a580386180200e186518038608de00e18070804ce17ba0133852e804ce10260133809b804ce12ee013380a4804ce02c6013380c4804ce0dc201338372804ce0266017b80b0805ee10da017b8437805ee0f1e017b808a805ee02f606b280b0c288402c3007d01b24052e075e014b851080f5a02930c0100a4c2eac0293001300a4c05940293044d00a4c112c0293003500a4c0c9c02930ad700a4c0c34029301d100a4c12bc02930a5b00a4c045402930bcb00a4c15940f8501378226804de08960137826a804de00ae013780b1804de006a01378193804de0cca0137826381a3a006b0701001ac00d40dfd005783708015e00ae06e48070c0d2c01c3027d0070c328c01c305730070c2eac01c300130070c059401c301910070c11d401c304710070c011401c305a90070c118c01c304490070c337c01c30b8f0070c1f3401c30c0d0070c083c01c3071f0070c2d1401c30a1b0070c074401c3023d0070c296c01c308e90070c07ac006d00bd8046802f6008a00bd8009802f608c600bd823a802f608e600bd8228802f6089200bd8225802f6088a00bd8238802f6187600bd827d802f6172200bd80e8802f603a600bd8325802f60d2600bd8327802f617a200bd81a5802f60ae600bd8564802f608de00bd813a802f604e200bd83c0802f6017a00e1850780386190600e1812080386143600e185068017a017b0473005ec111c017b0669005ec29dc017b048b005ec147c051d008d800980236088a008d8238802360a02008d80ea80236011a00bd8237802f6069600bd8325802f6129a0b908046c1dcc011b03270046c0114011b05010046c13ec011b01d50046c0cd4011b00130046c118c011b04c50046c11dc011b04510046c112c011b008d005ec1354017b0bd1005ec02f401c304690070c21e401c30ae70070c0b1401c302090070c117c01c303490070c300401c3032f0070c095c01c301f50070c0bbc01c30a030070c2e4401c30a5d0070c107c01c308130070c0384026f0a21009bc0ebc026f086f009bc2c4c18f500e1820f8038608ea00e182388038608e600e183d4803860fb600e1843e80386077600e181eb80386088600e1803c80392017b0501005ec118c017b008d005ec2f44017b029f005ec1354017b04df005ec0bf4017b0045005ec13ec017b01d5005ec004c017b0bab005ec1144017b044b005ec13dc017b045f005ec119c017b056f005ec0d2c017b0c01005ec15cc017b0279005ec09f4017b0663005ec0384017b00bd009bc0bbc0a5900bd84c2802f602ca00bd85c8802f6172a00bd852d802f6005200bc8070c083c01c302fb0070c1a2c01c3028d0360402f6083e00bd82b7802f6180200bd84c2802f608ea00bd8238802f608e600bd83d4802f60fb600bd852e802f6027200bd8409802f6010e00bd846d821f2011b07730046c0c9c011b00450046c1404011b04fb0046c0754011b00130046c118c011b0bab0046c1934011b04c50046c11cc011b04510046c1124011b04470046c112c011b04450046c11c4011b09af0046c2b24011b04f90046c1e04011b008d005ec0bbc017b02fb005ec176c017b02b1005ec0abc017b0b91005ec2974017b0669005ec29dc017b0c33005ec192c017b048f005ec1234017b048b005ec147c017b046d005ec3004017b0573005ec286c017b028f005ec204c017b064f005ec28bc017b022b005ec02f401c30a210070c0eb401c3079d0070c21bc01c30cdd02ab402360026008d82248023608c6008d8225802360a02008d827d8023608a2008d8564802360f02008d84d78023609be008d817e8023603aa008d85d58023614e6008d81a4802360696008d8600802360ae6008d813a8023604f2008d85f180236141e008d83608023602ca008d85ca8023614ba008d8334802360552008d82468023614b6008d850d8023601d2008d82ff802360052008d8043802360776008d81b2802360176008d802e80236008208c48043c1314010f0a210043c026410dd) (ReplayFast.packedGroup 3 0x1f581f6807d6071601f58443807d6017e002680f8c2eac03e3007300f8c01dc03e304d500f8c07a403e301ef00f8c0dd403e3042f00f8c04540b7d01ef85f4807be0ad601ef81a5807be05da096680f4c0c6c03d3001300f4c118c03d3047700f4c114403d3044b00f4c0cec03d3044300f4c2b2403d303a900f4c2e7403d302eb062e4079e180201e784098079e00fa06e080f1c15ac03c701a100f1c300403c7001300f1c2eac03c7047500f1c11c403c7047300f1c1ea403c7047700f1c161c03c7037300f1c1e1403c703e700f1c0f3c03c7035b00f1c1eac03c7057500f1c004403c70b1500f1c077c03c7007d03704077e0f0a01df82af8077e0ab601df82ab8077e06b601df81e08077e0ad6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56b00cec0d2c033b046f00cec3004033b001300cec118c033b0bab00cec1134033b044b00cec0044033b01e700cec067403e3012300f8c047403e3018900f8c07c403eb06dd00fac1f1403eb02fd00fac1ce403eb051100fac0bac03eb01f500fbc25b403ef096700fbc135403ef000100fbc2dcc074101f58182807d606ea01f581e1807d60c4a) (ReplayFast.packedGroup 0 0x33b013300cec1114033b047100cec2fa4033b))))
def a11 : List (Nat × Nat) := [(26,0x58010006102f01600a001d), (43,0x5c010007103701b00a0029), (67,0x7e02e815c09303f81c409e04001d80b403e01a), (70,0xed07203841900c104c824c100040), (94,0xfe07683901900c104c824c100040), (112,0x1c507e03801900ae04e024c12008003e01b008002f), (153,0x1fe0c104c824c0c205f), (155,0xc805c02a013209304001c40dc06c03081780a001d), (164,0x5c41fe0e0064030413209304802000fa07102800c005e020), (165,0x1fc0c8057024c090040), (176,0x3f8126090038810006202f), (189,0xb883fc1c80e00678320182099049824010007d036014005e020), (206,0x2e00ff072034019e0c8060826412609004001f40d806102800bc040011), (208,0x1c5070024c120051), (239,0x3901c00cf06082d815c09304801f80e0060024808003a00e), (241,0xb803901c00cf064030416c099049824010007e036018005e020), (244,0xff072034019a0c1054826412607d03a80c4058011), (247,0x3fc1e20e40678304152093)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d82388023608e6008d83d4802360fb6008d820f80236027a008d8046802f6080a00bd8411802f602ba00bd80b8802f6096600bd84e4821aa011b041f0046c0384011b056b0046c3004011b04c50046c2bfc011b0b090046c0e94011b039f0046c2724011b017504f24009608c6002581758009605de0c3a800dc2fa40037056b000dc15cc00370c01000dc006400370045000dc004c00370463000dc13140037044d000dc112c003703af000dc21bc003703ad000dc006c004b01d30012c25dc004b0a950012c1a9c004b04d50012c0ed4004b02fd0012c1054004b013b0012c204c004b08db0012c0e74004b087f0012c08cc0115001b80098006e0726001b83268006e0ac2001b82ae8006e0ab2001b82c78006e0a9e001b85728006e0a96001b85f48006e0ad6001b81a48006e0696001b81d78006e01b2001b81d68006e1756001b81b58006e08ee001b82b98006e15c2001b82228006e08e2001b82378006e1802001b800c8006e06aa001b85318006e003600258176800960526002584b68009612ce00258548800960d2e002581ce8009609aa002585a28009606360025819880096080a002580028009600020025820a80096061a0c30800dc004c00370393000dc193400370561000dc157400370559000dc163c0037054f000dc2b940037054b000dc2fa40037056b000dc0d240037034b000dc0ebc003700d9000dc300400370355000dc298c003700ff000dc1e7400370557000dc156c0037055f000dc1fa4003700d7000dc11dc003703b7000dc15d4003704c5000dc01140037086f000dc2eac0037036b000dc10bc00370019000dc118c00370451000dc112c003703b5000dc204c0037001b0012c0094011b0b9d0046c2b24011b065f0046c13ec011b02ff0046c1404011b02eb0046c0ecc011b0c790046c14c4011b09690046c04cc011b004f0046c0744011b031f0046c089c011b03810046c28b413090025807f80096123a002580ac8002e16da000b8005828520037055b000dc157c003707e9000dc0d2c003704d5000dc2d1400370089000dc24040037030d000dc056413dd001980228006600260019823180066175600198326800660ac2001982ae800660ab2001982628006608ee001982228006608e20019819a80066011a0019805e8006617d2001982b5800660692001981a5800661802001982378006604ea0019800c8006e06d6001b81c98006e0f3a001b83c38006e0b1e001b81d98006e075e001b84378006e085e001b808a8006e0aae001b82a78006e0266001b806c8006e01f6001b82ad8006e15ca001b82af8006e0a96001b80128006e06aa001b80278006e14c6001b82578006e0242001b808e8006e025e001b80c48006e16da001b82df8006e0d66001b818d8006e0822001b82218006e0e16001b83898006e0772001b84338006e000a001b800d8037e05d600df862e8037e020e00df806f803d603d200f581da803d60e0e00f5809d81352004b00130012c0ecc004b0be90012c15ac004b0c010012c0ebc004b00fb0012c04cc004b0bab0012c0dac004b034b0012c118c004b09770012c2d3c004b0c510012c0ed4004b0813009b4006608ee0019805e8006617d2001982b5800660ae60019857080066088a00198238800660696001982378006618020019804680066008a001980098006608c6001985d580066060e0019822480066004a001980e98006612ee001985a780066172e001981758006618a200198045800660f020019833480066091a0019850d80066003200f585ee803d6141607ea8045c11a401170209055d4006603d6001982b5800660bfe0019822580066089a001983538006605fa0019826a800660cca0019819380066088a00198238800660696001982378006604e20019813a80066066a0019823980066088e001983348006614ee00198199800660a3e001980708006601ea0019800c8022e0116012b818080a3a01eb056b007ac300401eb03d1007ac0ef401eb03a1007ac204c104100e1803c8038600e203a4800cc0d240033034b000cc035c0033044b000cc1134003306a7000cc0bf4003304d5000cc199400330327000cc111400330471000cc11bc00330c01000cc0cd40033064d000cc15840033055d000cc156400330555000cc154400330475000cc11cc003307a9000cc0cac0033028d000cc1b540033031b000cc251c0033008b000cc178c00330a13000cc005c003300190070c189401c3013704394022e1802008b81a58022e0692008b823a8022e08e2008b82398022e0f52008b806b8022e128e008b82f18022e0c62008b83128022e0abe008b84098022e0dc2008b82ad8022e02be0ac48012c1114004b04710012c02f4004b0be90012c15ac004b034b0012c11bc004b02750012c15cc004b008d0012c0cd4004b00450012c004c004b04630012c2eac004b04490012c0384004b01a10012c00940117030d0045c30ec01170b450045c0bac011701ef0045c14c4011707810045c19a40117048d0045c286c011700550045c27ac0117076b0267401560ad600558600801560696005581a48015606ae005583028015606ba005581a98015601b20055805b8015610260055850c8232a004b0be90012c15ac004b01a10012c3004004b034b0012c0d24004b03450012c2eac004b064d0012c1584004b055d0012c1564004b05550012c1544004b04770012c1124004b04470012c1114004b017b0012c078c004b01330012c0674004b034f0012c2c14004b035f0012c0d44004b03570012c1814004b042f0012c0454004b054f0012c15d4004b0ae30012c035c004b00d50012c0364004b04af0012c154c004b054d0012c2864004b01210012c04ac004b01310012c0624004b05570012c16fc004b06b30012c156c004b040f0012c1044004b040b0012c157c004b070b0012c1c34004b07e90012c219c004b057d0012c2c54004b00df0012c009400ab00550045c03d40117008b00b6c023c02db043d00b6c05b403cf00b700f3c166c0d51) (ReplayFast.packedGroup 3 0x8d005ec02f401bf0501006fc037c01df04050077c2bfc01df03a30077c0e9401df039f0077c03ec01df08130077c04ec01df0053054d4037e01c200df85f48037e002600df85d58037e01de00df809d8037a01df0be90077c15ac01df0c010077c2eac01df03e50077c216c01df03750077c04cc01df00fb0077c00d401df012505424037e0ad600df86008037e102600df807e8037e096600df84928037e02ba00df80b18037e01de00df85428037e13c200df801a81e12017b056b005ec3004017b0475005ec11c4017b0473005ec1ea4017b07db005ec11dc017b03f1005ec2b34017b03a9005ec0f1c017b0813005ec04ec017b0147005ec10141005008d8070802360ad6008d86008023608ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd82b5802f60ae600bd8600802f608c600bd8226802f6089600bd80e9802f60cca00bd84bb802f6152a00bd8353802f6172e00bd8193802f609aa00bd817e802f6004a00bd8045802f601c200bd805e8037e07a200df81de8037e074200df81c28037e110600df803782792017b00e1005ec2fa4017b056b005ec3004017b0013005ec1314017b) (ReplayFast.packedGroup 0 0x2f617d2))))
def a12 : List (Nat × Nat) := [(5,0x2e815f82200b8049814009e049018007402200e), (12,0x7683901900c104c824c100040), (13,0xff0720320182099049820008002e), (18,0x2020ff0608280132093), (42,0xf006402d815c0ac049824010007d02800ec05e010), (69,0x2000c10568264122040), (70,0xfc07802d815809e04982000f205802480bc052008), (94,0x7f83f01d80c80608264126091040013008002f), (112,0x1e00ac04980c405e029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf005ec3004017b0011005ec03bc017b00ff005ec002c017b00eb005ec02f4024b011d0092c0644024b0ca3065e403be08ea00ef8238803be08e600ef83d4803be0fb600ef8510803be10fa00ef806f803be0ae600ef81a5803be06ca00ef8009803be08c600ef8228803be089600ef818d803be02c200ef8039803be00ee00ef852e803be172a00ef826a803be19be00ef827d82b22017b001b005ec0114017b0475005ec11c4017b0473005ec1ea4017b07db005ec2884017b087d005ec037c017b0573005ec3004017b034b005ec0d94017b0013005ec052c017b0bab005ec0594017b0463005ec1144017b044b005ec1404017b04fb005ec2f44017b0ac9005ec2e54017b0073005ec02f401df0a5d0077c0bec12cd00eb823a803ae08e200eb8239803ae0f5200eb83ed803ae144200eb843e803ae01be00eb8600803ae0f1600eb8321803ae0fd200eb83d5803ae0b0600eb849b803ae06ca00eb8008803ae125200eb82b9803ae069600eb81cd803ae0abe00eb82ad803ae0aae00eb82a9803ae0a9e00eb8572803ae0a9600eb81f7803ae175600eb8009803ae02ca00eb8231803ae08a200eb8225803ae061a00eb8027803ae008200eb85a2803ae0b0e00eb8018803ae0a0200eb84bc803ae045600eb827d803ae079600eb8564803ae172a00eb8039803ae020e00eb80348002a01bf0013006fc11dc01bf064b006fc2e4401bf0501006fc27b4100100bd81cd802f60f1600bd8321802f60fd200bd82af802f60ab600bd82ab802f60aa600bd82a7802f615ca00bd82a5802f6002200bd80a7802f6001600bd80ac802f60dc200bd8565802f60fe200bd80a08187a00370019000dc011400370bab000dc193400370561000dc157400370559000dc155400370551000dc111400370471000dc2fa40037056b000dc0d240037034b000dc30040037046f000dc0c8c0037001b005ec02f401bf00df0075c035401d700d90075c03bc01d700fd0075c04bc01d7030d0075c074401d701d50075c03ac024b034f0092c0d8c024b06050092c2864024b08750092c0d6c024b01150092c02fc024b0b8d0092c12bc024b01230656403ae025e00eb80ea803ae03a200eb8186803ae17d200eb82b5803ae180200eb807e803ae002600eb8409803ae08c600eb8008803ae00fa00eb807580496024a0137826a804de105a0137809d804de02b204b28092c11a4024b0be90092c15ac024b0c010092c0044024b034b0092c114c024b065f0092c2454024b0a350092c0bfc024b03150092c0bac024b06db0092c25a4024b00690092c0c7c0dbd00eb803e803ae17d200eb82b5803ae180200eb8008803ae01fa00eb8009803ae102600eb81a4803ae175600eb8095803ae03d600eb8098803ae024a00eb80a4803ae01d604b28098c13140263037b0098c238415fd012f85f4804be0ad6012f8600804be01fa012f8009804be1026012f819c804be0696012f8231804be1756012f8262804be089a012f8225804be0d4e012f85a2804be004a012f817e804be0a62012f8324804be0256012f802a804be0022012f8092804be06f6012f857f804be13be012f80ac8205200ab005501b1404ae130a012b811382ff2024b056b0092c3004024b00fd0092c0d24024b034b0092c0364024b00d70092c004c024b0bab0092c11dc024b00110092c03d4024b0b510092c247c024b01590092c057c024b09df0092c0da4024b036d0083c0c14020f08530083c0c7c020f00b705fe403d60abe00f5853f803d60ab600f580ac803d60aae00f584ef803d60aa600f582a782bca01df04750077c11c401df04730077c1ea401df0be90077c15ac01df03490077c0d2c01df00df0077c035c01df05830077c036401df00d50077c011401df00190077c111401df046f0077c0c8c01df001b0077c02f401df05730077c300401df00130077c118c01df0bab0077c113401df044b0077c191c01df00ef007ac1a9c01eb0b45007ac009401eb02fd007ac07bc01eb0531007ac0d7401eb0625007ac1ddc01eb0375007ac0f0c01eb0b9d007ac03fc01eb0011007ac16bc01eb054b007ac277c01eb0069007ac2e2401eb031f007ac02dc17f900ef8238803be17d200ef82b5803be190e00ef8600803be008a00ef85d5803be08ea00ef8182803be061a00ef80e8803be03aa00ef82d4803be01de00f581ae803d610b600f58612803d60c4a00f581ba803d6078600f581f6803d6071600f581f2803d6002200f58544803d6170a00f5805f803d6024600268077c11dc01df0ae10077c111401df04710077c2fa401df056b0077c0d2c01df046f0077c118c01df0bab0077c0bb401df02930077c25b401df09670077c1a5c01df04f90077c2f4401df07cd05784037e008a00df800c8037e088a00df82388037e17d200df82b58037e069600df82378037e064600df800d8037e017a00df823b8037e0ae600df85708037e180200df81a28037e002600df83268037e0ac200df82bb8037e07a600df81ea8037e06ae00df83f28037e077a00df82ab8037e002200df83f48037e0c8600df806f803be10b600ef82d8803be052600ef84b6803be12ce00ef8548803be0d2e00ef826a803be168a00ef818d803be047a00ef8123803be066200ef820a803be14fa0b3e806fc1fa401bf0be9006fc15ac01bf0c01006fc0d5c01bf0011006fc11dc01bf03d3006fc15d401bf03bd006fc2eac01bf036f006fc004c01bf0463006fc113401bf044b006fc204c01bf007d006fc040401bf00df0077c03bc01eb06a7007ac009401eb02fd007ac14c401eb09df007ac0e8401eb0159007ac051c0dc100ef8326803be0ac200ef82bb803be0aae00ef82a9803be0a9e00ef83bc803be0a9600ef85d5803be06de00ef8600803be061a00ef80e8803be03aa00ef81c2803be079e00ef85c6803be017e00ef85c1803be02460956806fc004c01bf0be9006fc15ac01bf0c01006fc204c01bf034b006fc118c01bf04d5006fc2f4401bf0b45006fc240401bf0501006fc0c340291) (ReplayFast.packedGroup 3 0x125814381ada01df0a210077c1e2c01df06430077c1fa401df00450077c11d401df04710077c11cc01df07a90077c1f6c01df087d0077c004c01df05010077c2e4401df064b0077c107c01df013d0077c0d2c01df05730077c1eac01df09c90077c187c01df01790077c05cc01df0a9f0077c2f0c01df0b950077c297401df02fb04b6403ae0cca00eb8193803ae032200eb861d803ae006a00eb865182022017b001b005ec2884017b039b005ec1e2c017b0643005ec1fa4017b055f005ec156c017b0557005ec154c017b054f005ec2b94017b054b005ec0114017b0475005ec11c4017b0473005ec1ea4017b07db005ec21f4017b0013005ec052c017b0bab005ec0594017b0463005ec0d94017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef83c5803be0c8600ef83f4803be008a00ef823a803be08e200ef8239803be0f5200ef83ed803be10fa00ef8009803be029600ef85d5803be02ca00ef800c803be128e00ef8077804960b520125861d8049601d60125840480496024e012582b98049609ca012583d580496052a0125830f80496153e012585ca804960412012580e28049613ee) (ReplayFast.packedGroup 1 0x3be089600ef8231803be089a00ef805e803be03a600ef8353803be05fa00ef84bb803be09aa00ef8332803be064e00ef800d803be1442))))
def a13 : List (Nat × Nat) := [(13,0x7f83901900c104c824c100040), (42,0xfc078032016c0ae056024c12008002800ec05e010), (94,0xe40640304132093048020008002f), (111,0xe203f818209904982400fa040), (117,0x16007f03801700ae0500264126091040014008001d), (119,0x3901900c104c824c100050027810006002f), (122,0xd5c1c5056027010007d03881b80a004f018004401c008), (131,0x25c0c105702b0126072037019006e03001780b401c004), (149,0x1fe0c105702b012603a), (152,0x1f80ac04e024c12007c037014007c03b017808002200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc128068c083401a302f70068c0aec01a300130068c205c01a306390068c328c01a301a10068c0d2c01a304630068c2eac01a3064d0068c158401a3055d0068c156401a305550068c154401a3044d0068c112c01a307010068c0c9c01a30ad70068c1a3c01a30add0068c1a0c01a302430068c092c01a302fd0068c09d401a304b90068c275c01a3074b0068c0c4401a300370068c0cdc01a30811043b402c6089600b18066802c6019e00b18096802c6033600b18058803460fc200d1825780346069e00d1808a80d8a016304750058c11c4016304730058c1ea4016304c50058c0fac016303cf0058c2be4016305870058c035c016301570650401d60c72007580d0801d6089a00758225801d606260075820c801d6133a00758263801d6019600758347801d6019a00758096801d6064e007583808326a00370019000dc111400370471000dc002c00370639000dc0d2c0037046f000dc0c8c00370c01000dc0d240037034d000dc2eac00370045000dc32e400370013000dc118c00370477000dc11440037044d000dc074c00370665000dc25dc003704d5000dc106400370075000dc006c016300310058c17ac016308170058c005c016300b10068c30ec01a30a510068c2cac01a300cb0068c2ce401a3020f0068c0bdc01a309990068c033c01a300d10075c034c01d706d50075c2bbc01d706890075c0cdc01d702b30075c0b4c01d7082f0075c130401d70c270654402c6008a00b18005802c608c600b18332802c6064e00b184bb802c609aa00b1800c802c600ea00b18222802c608e200b1831c802c6069600b18237802c6003600b18009802c6006200b1840b802c6016200eb8643803ae180200eb8648803ae083200eb8225803ae089a00eb80e9803ae0d4e00eb817e803ae064600eb81a4803ae069a00eb85d5803ae197200eb8183803ae08ee00eb8280803ae01d600ef83cd803be07ae00ef81ea803be0fca00ef851b803be148200ef8405803be107e00ef83f4803be019600ef8221803be0bda00ef80bb81bda01d706390075c300401d700170075c004c01d708170075c11c401d70c870075c324401d700750075c106401d7034b0075c0d2401d70bab0075c011401d70cb90075c11d401d704730075c1ea401d707db0075c11dc01d700d70075c035401d705830075c24dc01d700eb0077c010c01df00cb0077c034c01df0b550077c32ac01df0c6d0077c0fc401df083f0311403ae08c600eb85d5803ae0c9a00eb82b0803ae0aba00eb82ac803ae060a00eb8579803ae06ce00eb81be803ae06f600eb82a7803ae109e00eb83eb803ae0b2200eb850482612016304190058c2eac01630cb90058c118c0163019b0058c068c016300cb0058c293c016300430058c14040163037b0058c0de4016309c90058c04f4146d001b84bb8006e03a6001b81918006e0c72001b81a58006e1802001b81a48006e069a001b82318006e08ea001b82398006e089a001b82278006e1292001b825e8006e0cf6001b81228006e047e001b811c8006e044a001b82e88006e0e42001b82808006e053e001b85ae81a2a0033000b000cc18e400330c01000cc0d2c00330349000cc011400330013000cc118c00330bab000cc131400330475000cc11cc00330471000cc21b40033036b000cc1e74003303af000cc21bc00330bfb000cc155c003300d9000cc321400330a1d000cc063c0033018d000cc067c003301a3000cc006400370665000dc25dc00370327000dc135400370c3d000dc1064003703b3000dc1404003705c5000dc04f413910019800980066072600198326800660ac2001982ae800660ab2001982c7800660a9e00198572800660a96001983ce800660aae001982ad800660abe0019831c8006618020019850e800660f0e001985d58006606d6001981a5800660692001981a680066089a0019822480066088e001982278006606aa0019836380066009a001984f88006614c6001983a98006613de001984c6800660766001984d381b22001700450005c004c001704630005c2eac0017064d0005c15840017055d0005c1564001704c50005c11dc001704510005c11340017001b0005c05940017014b0005c00640017086d0005c0edc001703930005c1e740017058f0005c21bc001705750005c155c0017054f0005c156c00170ae50005c157c0017054b0005c1fa4001700bd0005c0d2c00170c010005c15cc001709d90005c27f400170a1d0005c16cc001700eb0005c0d54001709f10005c298c0017000b0058c32140163031f0058c02c401df00b50077c1e9401df017d0077c085401df033d03824002e0026000b81aa8002e0726000b83268002e0ac2000b82ae8002e0ab2000b82c78002e0a9e000b85728002e0a96000b82628002e10de000b82318002e08a2000b82258002e031a000b80cf8002e001600ef83a9803be076600ef8280803be09f600ef85e8803be159200ef85ce803be05f609668075c004c01d704c50075c011401d7086f0075c02f401d70c010075c1e7401d705570075c21b401d70bab0075c059401d704630075c074c01d706650075c25dc01d703270075c135401d700df0075c321401d7019f0075c068c01d700eb0077c140401df0b910077c110c01df041f0077c04f40ded00eb81d9803ae01f600ea806fc004c01bf0463006fc193401bf0561006fc157401bf0559006fc0c7c01bf00b1006fc23a40f4900bd8009802f60c9600bd806f802f610120b90800cc006c00330013000cc02f4003300190077c15c401df064b0077c202417210019800d80066017a00198092800661442001983c5800660c86001980098006602960019800c803be08ea00ef8238803be08e600ef83d4803be01de012781928049e01fa0127807d8049e14ba012782c38049e041e012783c68049e05f60127826881a1a024b09770092c1354024b01d30092c004c024b04630092c0c6c024b00710092c01e4024b08650092c2e54024b0a5d0092c0d2c024b05730092c022c024b0cdf0092c0bec1875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b8018801ee102e007b8058801ee134e007b803d8034613f200d181a780346006e035a8058c118c016300130058c002c01630bab0058c011401630cb90058c006c016306390058c328c01630a510058c00c4016308170058c01d4016304d50058c0d240163034b0058c3004016300e90058c0684016300190058c1114016304710058c11bc0163034d0058c321c01630b2b0058c0aec016300b10068c032c01a304130068c03ac01a300d10077c047401df0b750077c0d3c01df06050077c00dc01df01ab04c2403ae0c7200eb80d0803ae069600eb8600803ae069200eb81a6803ae002600eb8231803ae175600eb8262803ae15f200eb81ad803ae0f0a00eb81e0803ae02ae00eb8486803ae0356) (ReplayFast.packedGroup 2 0x1ee0036007b8005801ee0c72007b81a5801ee1802007b81a4801ee069a007b8022801ee0026007b8231801ee08a2007b8225801ee0162007b803d80346187600d1827d8034617a200d1812180346159200d185fe80346141a005e8058c074412f9007b8005801ee0c72007b8651801ee0036007b800c801ee008a007b8009801ee1756))))
def a14 : List (Nat × Nat) := [(5,0x3901900c104c824c100040), (12,0x7f03901900c104c824c10002e), (13,0x7f03901900c104c824c122080), (58,0x1c00c805c02b813209304802000bc04101f00f0052020), (61,0x7f03901c00c80608264126080), (94,0x7101fc0c104c824c0fa040), (111,0xe2830415009904981fc07e02e), (146,0x7f0304132093048810006202f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d80098023612ee008d826a80236134a008d831c802360696008d85a78023603a6008d803a802360832008d82258023608c6008d8226802360d4e008d817e802360cca008d81938023617d2008d85d5802361972008d8326802360ac2008d82ae802360ab2008d8095802361396008d85a18023616be008d806580236146e008d804682d5a015b09770056c1354015b00130056c2eac015b0c510056c2694165500758118801d6129204bc8024c006400930be90024c1114009304710024c002c009306390024c0d2c0093046f0024c2eac009300450024c32e4009300130024c118c009304770024c012400eb0355003ac181400eb00ad003ac02c400eb0501003ac0d6c00eb0b35003ac04cc00eb007b003ac01d4019b004d026a402c6009200b18582802c60a9e00b182a9802c60aae00b182ad802c60abe00b183f4802c6001600b1831c802c6180200b18009802c606aa00b181a4802c6069600b181ab802c601b200b1850c802c6003200b185f4802c60c0a00b18056802c6082600b1806b802c608ee00b181af802c60aea00b18022802c606c600b185d5802c6197200b18231802c60c9a00b18228802c6089600b18182802c609f600b185e8802c606c200b18564802c6025600b184cb802c606a600b18203802c6193a00b1802e802c6012e00b18053802c602ea00b18543802c6153a05bc8024c0064009304450024c11c40093000b0024c18e40093034b0024c11bc009300450024c004c009304630024c11440093044b0024c0124016305ff0058c04ac016300b10066c13ec019b0ac905e8402c6044e00b18009802c60c7200b182ff802c6025600b182fa802c608c600b185d5802c605d600b18308802c600f600b1827f802c60a0600b18162802c60c5606988024c006400930be90024c1114009304710024c002c009306390024c0d2c0093046f0024c300400930bab0024c011400930cb90024c004c009304630024c1934009305610024c1574009304770024c2734009300490058c1404016306110058c01ec0163004d0058c135401630b450058c01d4016301d10058c2f7c01630b8d01c4401ee131e09228026c083418c100498009801260c9a004982b0801260aba00498005801260032004985f480126139a004982228012608e20049831c80126069600498237801261802004985d580126008a0049865c8012608c6004982288012608960049827d801260a22004985e8801261496004985648012605fa004984cb80126009a00498024801ee0202007b80d0801ee01fe007b802180f42009b06390026c3004009b036b0026c0e74009b004d003dc001400f700cb003dc03340f6500498231801260a220049817e8012608960049822880126008a0049827d8012615920049800c8012617d20049800580126149600498009801260c9a004982b0801260aba004984e680126130a004982228012608e20049831c80126069600498237801261802004981a480126069a004985d580126197200498008801260036004985798012606d2004985bc8012606e6004980218012606f60049856780dd2008702ef0021c11dc008704ff0021c08340087029d05764006e009a001b84ef8006e019a00ca800cc002c00330639000cc0d2c00330c01000cc0d240033034d000cc2eac00330045000cc32e400330013000cc118c00330475000cc11c400330473000cc1ea400330451000cc113400330449000cc111c0033044b000cc113c00330019000dc006c008706c70021c01ec008705010021c0754008707730021c13ec00870bd10021c0c9c00870ac90021c265c008700430024c2fd4009304bd0024c19ec00930a4b0024c2e1c009302390024c08940093032b0024c28d4009309850024c02c40093030f0024c012401a300d70068c160c01a309370068c304c01a307e90068c190c01a3078b0068c196401a306210068c14bc01a3089d0068c234c01a309b10068c064c01a30a8301cf401260c72004981a48012606de004983cd8012607ae004981ea80126009a0ad28021c004c0087000b0021c006c008704630021c112c0087007b0021c140400870bd10021c1144008700450021c13ec00870ac90021c265c008704df0021c0bf4008700190021c11c4008706390021c321c00870c010021c0d2c008703490021c2eac00870cb90021c00c400870c910021c205c008700e90021c010c009309850024c27e4009304670024c0884009302450024c08fc00930a350024c320400930a4b0024c0794009300b10024c012401a300cb0068c033401a306dd0068c0c9401a301010068c03fc01a3068901e8402c6060a00b181b1802c606a200b181b2802c606ae00b184de802c60c0a00b180ab802c601ae00b1806a802c60346084e8021c006c0087000b0021c18e4008703490021c0d2c00870c010021c004c008700310021c03a4008704630021c112c0087007b0021c140400870bd10021c1144008700450021c13ec00870ac90021c137c008702fd0021c07540087034d0021c2eac00870cb90021c11cc0087044d0021c17fc008700b10021c09140087023f0021c08e4008706c50021c28d400870c390021c079400870c270021c0cf40087059f0021c121c008700d10021c0d3c008703630021c0d94008700430468403460c7200d182ff80346102e00d1823880346190e00d1860080346192200d184cb80346009200d18068803ae0dba00eb8066803ae007200eb8065803ae106a00eb820d80de201a30c010068c0c9401a301010068c1a1401cd00b1800d802c6001600b1831c802c6069200b181a5802c6180200b18074802c6002600b1840b802c608e200b18643802c6192200b18231802c6089600b1803d802c60a0200b185e8802c608a200b18022802c609f600b18564802c6132e00b1826f802c605fa00b18222802c608de00b185d5802c6197200b18506802c6149600b1805880346009200d1806580346019a00d18067803460dba00d1807f82d9a016300450058c2eac0163034f0058c05fc0c09) (ReplayFast.packedGroup 3 0x1d30024c2fa40093056b0024c0d2c009301970024c0954009302530024c092c009300190024c263c00930bab0024c011400930cb90024c288c009301a10024c3004009303490024c07440093030d0024c1314009301330024c00940093037b0024c21bc009303630024c0e440093001105a5400960222002584e880096031204ae800cc2fa40033056b000cc0d2c003304ff04cd4002e008a000b80098002e088a000b82388002e00160019831c800660692001981a5800661802001981a68006608de00198191800660032002580248009603a6002584bb80096004a008d803a802360bd6008d805680236169e008d814f802360162008d80468033609fe00cd810780336138a06868058c08241381))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc010024c0c3400930a230024c011400930bab0024c11d4009304710024c11cc009307a90024c11dc009305e50024c0124015b03eb0056c0dcc015b035b0056c161c015b03e70056c0f94015b05750056c16ec0fdd008d8600802360772008d81b08023606f2008d81c7802360022008d85c682f32009300130024c118c0093000b0024c21840093) (ReplayFast.packedGroup 1 0x9300130024c118c0093000b0024c2184009301d30024c2fa40093056b0024c0d2c009301970024c0954009302530024c092c009300190024c263c0093))))
def a15 : List (Nat × Nat) := [(5,0x1c80c80608264126080), (12,0x2000ff07883901a00c905e02e0160093), (13,0x2000a004101f00f007003000e804401c008), (18,0x2000fa07a03c81840bc0500268114078020), (33,0x7f83c41c80e10668304152093), (36,0x1fe0e4060826412608003d01e409a041), (38,0x7f83e41e40f107203341820a9), (58,0xff064030414009f0498244098041), (61,0xfc07c83c01820ae0498240082020), (70,0x38a0fc07c03801980ae04f027012609004001e0060020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4770056c2184015b01d30056c318c015b034b0056c09b4015b06830056c116c015b08e50056c2b6c015b00130056c02b4016b031f005ac02ec016b0ba7005ac2614016b01ed0095402b6009200ad802f802b618ca00ad8005802b6144600ad823b802b608c600ad8430802b603a600ad8631802b6171a00ad8009802b6002a00ad8022802b603a200ad85c5802b609aa00ad85f4802b6001a00ad82b9802b615c200ad8226802b6089600ad8151802b60d1e00ad81a5802b604da00ad80cb802b6096e00ad8175802b605fa00ad8186802b6175600ad8056802d60f6e00b5834b802d6193200b5818d802d6066a00b58094804aa015b0b8d0056c0684015b034b0056c0d24015b00530056c036c015b00ad005ac0dcc016b035b005ac0f94016b0077005ac053c0fdd005381ac8014e077e005381ed8014e00ee00538029802d6029e08108056c307c015b01110056c12bc015b01230056c0474015b00890056c32b40c090089803b81b72001b01a10006c12dc001b034b0006c0d24001b03210006c191c001b05190006c0d8c001b03c90006c0e44001b03eb0006c0f84001b00890006c2794001b000d0056c02fc015b0b8d0056c036c1635005f80248017e08c6005f80058017e10c2005f81868017e008a005f823a8017e08e2005f82398017e0f52005f83ed8017e08ee005f802f802b6015a00b583b7802d6100200b58510821f2015b005f0056c004c015b04630056c002c015b08610056c0744015b00310056c0124015b01d30056c0c34015b0a230056c0114015b0bab0056c0d2c015b00ad005ac02ec016b010f005ac0954016b0253005ac2cec00f5005f80098017e08c6005f80058017e10c2005f80e88017e0062005f80248017e1716005f80e98017e061a005f85118017e008a005f83268017e098a005f84368017e0f3a005f84378017e0766005f82ab8017e0ffe005f808d8017e0ab6005f84ec8017e12b2005f86008017e0342005f806f8017e0abe005f83bd8017e12c20c848024c118c0093000b0024c2184009301d30024c07440093030d0024c288c009303210024c0114009300130024c2eac0093064d0024c131400930049002fc00c400bf00cd002fc0d2400bf034b002fc300400bf005f005ac0054016b086d005ac0dac016b086f005ac0d54016b03b3005ac31cc016b0151005ac1d4c016b034d005ac0484016b014d005ac02d401ab04b7006ac0ec401ab00070449403360c9600cd83b782e4200bf0013002fc118c00bf000b002fc218400bf01d1002fc012400bf0031002fc074c00bf030d002fc288c00bf0045002fc2eac00bf00ad002fc017c019b00bb0066c2834019b02430087402b613f200ad80e0802b604860a208024c118c0093000b0024c2184009301d30024c07440093030d0024c288c009303210024c0114009300130024c2eac0093064d0024c15840093055d0024c1564009305550024c154400930be90024c15ac0093034b0024c3004009304b70024c0124015b05730056c02b4019b02ed0066c1464019b01ef0066c25b4019b04d50066c04ac019b00f90066c0e04019b08730066c21d4019b037f0066c0e1c019b00110066c01dc151d00ad8005802b617d200ad82b5802b6096e00ad8231802b610c200ad80e9802b603a200ad8186802b6144600ad8022802b6002600ad85d5802b608ea00ad8238802b608e600ad83d4802b60fb600ad823b802b6015a00cd806680356077200d581b080356159a00d5803e80232019b0be90066c118c019b000b0066c2184019b01d30066c0744019b0a230066c0114019b00130066c2eac019b04470066c033401ab031b006ac034401ab00d50075c0ed401d7035d0075c01dc01d70b9d0075c060409a900d582b580356180200d5843080356061a00d58326803560ac200d582ae803560ab200d582aa803560aa200d580448035606c600d5843a8035606b600d585c6802c20113031b0044c111c01130b9d0044c022401ab0181026a403460c9a00d182b0803460aba00d182ac803460aaa00d182a88034606d600d1843b8034600fa03748066c002c019b0a230066c118c019b08610066c074c019b0be90066c15ac019b01a10066c3004019b030d0066c0114019b00130066c2eac019b064d0066c1584019b055d0066c1564019b05550066c1544019b00cd0068c0dac01a308770068c0dec01a303730068c0dd401a3014f0068c044401a301330068c1f8c01a3016302574033617d200cd82b580336180200cd823180336001600cd84308033603a600cd818680336144600cd802280336002600cd806680346076600d181f58034606b600d181f280346029e07ee8066c002c019b0a230066c118c019b08610066c074c019b0be90066c15ac019b01a10066c3004019b03490066c0c34019b03210066c0114019b00130066c04cc019b0bc90066c12bc019b011d0066c0624019b00cd0068c10bc01a304430068c02c401a307b90068c0ed401a3035d0068c00440f7500cd82628033610de00cd81b18033600220aac8058c10bc016304430414402b6001600ad8511802b608c600ad8430802b603a600ad85f4802b60ad600ad80d0802b6096e00ad8600802b6061a00ad8022802b6002600ad85d5802b6098a00ad823b802b606e200ad81ec802b607be00ad81ac802b607c200ad81ee802b60f4600ad8434802b607b600ad8099802b60aea00ad83f4802b600fa00ad80a7802b611ae00ad80b182d32009304630024c002c00930be90024c15ac0093034b0024c065c00930a230024c2184009301d30024c0684009304b70024c3004009303490024c07440093030d0024c0c84009300450024c004c00930bab0024c11dc009304750024c11cc00930cb90024c090c009302550024c094c0093024b0024c0d34009305a70024c050c009303410024c00640093098f0024c0234009300490056c0dc4015b03d90056c0f84015b03dd0056c1e8c015b03db0056c2f24015b090b0056c15d4015b07e90056c16ec015b08d70056c062c0f29) (ReplayFast.packedGroup 3 0xad802f802b608ee00ad8631802b6096e00ad81a5802b6032e00ad806a802b6015a00b4806ac11dc01ab0c63006ac0d2c01ab0349006ac319401ab030d006ac111401ab0253006ac0d3401ab0c53003d402d6001600b58511802d608c600b58430802d603a600b5823b802d6009200b5802f802d618c600b580d0802d6096e00b58632802d6171600b5826a802d603a200b58186802d6064200b58022802d6175600b58326802d60ac200b582ae802d60ab200b582aa802d60aa200b58262802d610e600b5843a802d6070e00b5857e802d6179200b58003802d600ee00b58008802d6026607ba8056c0124015b005f0056c0bac015b000b0056c0a8c015b04630056c1134015b044b0056c1a3c015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d10003c074c000f00490003c0a8c000f068f0003c0bf4000f005f0003c3194000f0c630003c12dc000f01a10003c0114000f036b0003c0d54000f03b30003c0e04000f0c730003c0ec4000f00070007c003c015b01330056c12bc015b011d037a40116002600458022802b6001600ad8511802b608c600ad8430802b603a200ad80e9802b60092) (ReplayFast.packedGroup 1 0xf00130003c118c000f0bab0003c1934000f04770003c1134000f044b0003c002c000f03210003c288c000f08610003c0c34000f))))
def a16 : List (Nat × Nat) := [(3,0xe40608264126080), (6,0xe283f01c00c905c02d815c09e04c824c12007c027810005e029), (41,0x1e00cc05b024c120050027813007c02f014808001c008), (68,0x88014005e029010004401c008), (88,0x3e81e40e206102f013404001d), (102,0x3880fe07c030415c093), (104,0x3c015c09c049824006201c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd70024c0c3c009301910024c2eac009301650024c15cc0093000f0024c3004009303470024c118c009304c90024c2e5400930a0f0024c10b400930a5d0024c06cc009308130024c0fbc009303bb0024c0d94009300110024c05840093004f0024c00140093075b0024c2324009300690024c017400930107018440116000e004582fb801160696004581a38011608c6004585d580116088a004582388011609ea0045826d80116196a0045823580116093a004585088011619120045828b8011608de0045859b8011612de004581608011609920045815d80116041a06888007c001c001f05f70007c0d2c001f03470007c118c001f01d30007c25dc001f000f0022c23cc008b04c90022c0124008b0c3b0022c011400bf0a11026d40126001e00498003801260a02004980248017e09b2005f82838017e08d6005f81078146a009305010024c003c009301d30024c001c009303470024c004c009304630024c11d4009304710024c11cc009307a90024c1f6c00930b910024c1dc400930c0b0024c083c0093005b0024c2974009301b5043e4003e0026000f8007801260062004982258012608c6004982268012603a6004983538012605fa004984bb8012609aa0049843080126000e004982fb801261802004981a5801260692004981a38012608ea004982388012608e6004983d480126063e004980248017e0a02005f802f801fe1722007f80a5801fe0116007f8250801fe01ae007f8264801fe172a007f85d7801fe080a007f8277801fe0b06007f803f802b600b600ad851a802b60f1600ad81dd802b608ce00ad82d7802b6024a00ad800b802b6130a00ad8411802b600ba00ad803781b7a00ff0007003fc17dc00ff0013003fc017c00ff0463003fc074c00ff0861003fc052c00ff04a1003fc2ebc00ff04ef003fc25dc00ff04d5003fc0d1c00ff008b003fc2e5400ff0405003fc012400ff0501003fc2e4400ff013d003fc15cc00ff029b003fc112c00ff044d003fc1a9c00ff02fd003fc300400ff046b003fc0a9400ff08a9003fc095c00ff0285003fc0c6c00ff020f003fc073c00ff0823003fc297400ff06b7003fc057400ff0813003fc0cd4101d005f80248017e0a02005f80078017e08c6005f80e98017e10c2005f80038017e0bee005f86008017e0696005f81a48017e08ea005f82398017e088a005f82388017e09b2005f81a68017e0472005f82838017e0d2a005f828b8017e0f2e005f8152811ba009309770024c074c009300070024c17dc0093034b0024c118c00930bab0024c30ec009300450024c136c009302390024c32d400930a110024c145c00930b37027b4011603a60045823180116187600458003801160bee004581a580116068e004582b980116034e004582f780116041e0cde8007c118c001f01d30007c2184001f00070007c17dc001f034b0007c0d1c001f000b0007c0894001f000f0022c30ec008b00450024c15cc009301a70024c17bc0093020f066f40116000e004582fb801160696004582318011609b60045811c80116196a0045811f801160a2e057a8007c001c001f05f70007c074c001f04630007c2184001f000b0007c0894001f034b0007c11d4001f04450007c11c4001f05010007c198c001f05730007c1364001f02390007c141c001f023f0007c145c001f0b390007c2e4c001f046f0007c25c4001f02a503014002e08ea000b82398002e089a000b82278002e094a000b84bc8002e097a000b82e88002e0ae6000b852282522000f00130003c11dc000f000f0003c0114000f00310003c0744000f00070005c15ac001705c70005c03340017061b0005c310c1049000782318001e0026000780078001e008a000780188001e03a2000784308001e000e000b80058012608ea0049823980126089a0049822480126088e00498227801260692004981a580126180200498277801260a2e00498272801261442004981a68012604720049825280126097a004982e8801260d8e0049852282522008b000f0022c001c008b000b0022c0cb4008b00130022c118c008b064d0022c11dc008b0be90022c15ac008b03490022c0d2c008b0c010022c139c008b09e70022c2c7c008b077d0022c145c008b07e90022c2d44008b05570022c0744008b02310022c133c008b04690022c15d4008b05530022c1e7c008b09790022c2ff4008b076b0022c1e84008b0b150022c15cc008b00b70022c25dc008b00750022c2b0409a9000f80038003e0016000f81968003e08f2000f80098003e08c6000f85d58003e0c9a000f823b8003e001e004585f4801160ad6004581a5801161802004584f380116163e0045828b80116090a0045823f80116002e004583f48011616a2004582ab80116063a004582348011608ce004582ba801160aa6004583cf8011602560045849a80116162a004582a780116017e004582038011615e60045801480116013a00458053801160dce00458562801160ff60045818d823c2001f00070007c002c001f00130007c118c001f064d0007c11c4001f000f0022c0d2c008b0c010022c321c008b04e70022c13bc008b0b1f0022c145c008b0c910022c005c008b04e50022c155c008b04690022c119c008b046b0022c2884008b01570022c02cc008b09bb0022c2614008b050d0022c14bc008b019505624003e0016000f80098003e1756000f83b78003e019a000f80b28003e1442000f84048003e0c66000f81b28003e110a0c228005c004c001704630005c2eac0017064d0005c13140017036b0005c1e74001705570005c156c00170b1f0005c157c0017056b0005c15bc0017064b0005c1dbc001707e90005c2fa4001704670005c0ee4001700bd0005c190c001707c30005c21b4001705150005c13b4001705010005c2024001706330005c217c0017086f0005c194c00170a6d0005c1cd4001703b30005c27b4001703550005c308c001704d50005c1cec001703290005c0c9c001702a30005c01fc001700050005c0e04001703af0005c046c0e2d) (ReplayFast.packedGroup 3 0x130015c0114005701650015c001c005705f70015c15cc0057034b0015c0d1c005704630015c11ac005705170015c012400570c3b0015c2f54005704eb0015c00c40057002b0027c00a4035d0049823180126000e004982fb80126069600498235801260a2e0049800980126008a004980c8801261756004980b280126001e0049860080126068e004982228012608e20049824e8012614220049808b8012608de004980248013e166e004f84c08013e0d96004f852e8013e168a004f83f68013e0652004f80d98013e03a2004f80e08013e064e004f81dd8013e06ca004f80188013e0052004f805d8228a009300070024c17dc009303490024c0d2c009300130024c01140093014b0024c03640093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a90022c1f6c008b04d90022c15cc008b0b910022c283c008b005b0022c2974008b01b5043e400ae001e002b8003800ae0bee002b81a5800ae068e002b8009800ae1756002b8022800ae0ae6002b80b2800ae0322002b8015801260bde0049828c80126141e004980d480126168a004980e08012603a20049801880126005201ae8015c2eac0057) (ReplayFast.packedGroup 1 0x22c001c008b05f70022c0d2c008b000f0022c00ac008b01d50022c2d14008b05010022c0d1c008b00130022c11d4008b04710022c11cc008b))))
def a17 : List (Nat × Nat) := [(3,0x608264126080), (5,0x1c507f03201820be050027c126091), (7,0xfe0608264126091), (21,0xfe0700304132093), (34,0xfe07e0304132093)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29002ec153c00bb0575002ec2b8c00bb0553002ec153400bb0557002ec156c00bb09d9002ec27f400bb0959002ec157c00bb095d002ec1fa400bb0a25002ec01b400bb00a7002ec1bb400bb009d002ec008400bb006102be4008e000e002382fb8008e1802002385d58008e001e002385f48008e16c2002382318008e0696002382358008e0a2e002380048008e0636002380098008e03d6002380158008e00be0023803f8008e029e0023800a8008e02020023805a8008e0176002380598008e0046005d801c8017600da005d83e2801760dbe005d802e802b2016700070059c17dc01670bab0059c157c016709290059c156c016700b3005ec155c017b0af3005ec154c0a9d00bb8003802ee0bee00bb81a5802ee069200bb85d5802ee0c9a00bb84ac802ee01ba00bb82ab802ee016600bb82a9802ee0a9e0af2805ac118c016b0007005ac17dc016b034b005ac11ac016b0517005ac003c016b0bab005ac0324016b09eb005ac15cc016b02a704544008e12ba002383da8008e0f7e002380118219a016700070059c17dc01670c010059c04040167014f0059c004c016700150059c0c6c016704630059c00a4016700410059c2384016700ad0059c01b4016700690059c1ba4016709df0059c2e34016702fd026f402b6180200ad80a7802b6063600ad8182802b613ca00ad8419802b60dbe00ad8381802b609aa00ad8030802b6040e00ad82f3802b6074e0846803fc11c400ff0c87003fc300400ff0475003fc11cc00ff07a9003fc0d7400ff03c3003fc0dd400ff0777003fc216c00ff0c25003fc189400ff0041003fc152c00ff0929003fc1eac00ff0bed003fc2f8400ff0583003fc01b41981005f80158017e0026005f80078017e16c2005f85f48017e03d6005f818d8017e0012005f82318017e000e005f82fb8017e0696005f82358017e0a2e005f86008017e068e005f82268017e0896005f82228017e08e2005f80e98017e12ee005f84ff8017e0412005f83538017e10c2005f826a8017e1422005f817e8017e08de005f85a18017e169e005f81528017e0a5a005f82b98017e037e005f81da8017e0786005f81d28017e002e094a8015c004c0057000f0015c2d8400570be90015c07ac0057031b0015c0024005700070015c17dc00570c010015c118c00570bab0015c1934005705610015c1574005705590015c1554005705510015c11dc005703810015c1dfc00570af50015c19540057038d0015c21cc005703830015c0e2c0057054f0015c152c005705750015c053c005705530015c155c0057055b0015c2764005709fb0015c157c00570a070015c1fa400570a250015c01a40057002b002fc1fd400bf0977002fc082400bf0b2301bf400ae089a002b8225800ae13de002b84ef800ae061a002b817e81a9a001304630004c001c001305f70004c0d2c0013046b0004c145c0013000f0004c2d8400130be90004c3004001303490004c0d1c001300130004c2eac0013064d0004c15840013055d0004c1564001305550004c1544001304730004c1114001304710004c13fc0013002b0004c283c00130a310004c25b4001305e10004c0c6c0013020f0004c132400130b450004c28440013030d0004c0744001301d50004c08f400130bd10004c07ac0013064f0004c0684001301db0004c0c84001304b70004c06c4001306290004c0664001306970004c0cac001303350004c0124001300450004c0bf4001303f90004c002400bf0875002fc2bd400bf037f002fc0e0c00bf0387002fc322c00bf07f904674002609aa000982ff8002618020009800a8002600fe0009802f80026069e000981a98002600520009800482cf200ff05ff003fc193400ff044d003fc1f9c00ff0371003fc312400ff002905574017e0c9a005f82b08017e0aba005f82ac8017e009e005f85798017e06da005f81b98017e0ff201c28027c20d4009f0039056140126098a004981b58012610d2004981d9801260702004981aa80126002a01348022c07ac008b04d50022c3004008b064d0022c1584008b055d0022c1564008b05550022c1544008b00450024c21d400930af50024c0dfc009303830024c0e1c009300110024c1fe4119d004582ff8011618020045832680116002a004580f0801160dba0045801c8011600d20045841a80116193e0045840e8011606da004581b48011613b20c948015c001c005705f70015c003c00570b610015c17fc005704630015c0d2c0057046b0015c145c00570bab0015c00ac008b00450024c28440093057b0024c2cdc0093020d026440116005600458003801160bee004582b980116001e0045823180116069600458235801160a2e0045827f8011617d2004581a38011608ee0045823a8011608e6004582228011608e20045861d8011617aa004581218011604a6004582d38011603b6004583408011617260045856d80116032e004583688011604ea046e8015c118c005700070015c17dc0057034b0015c11ac005705170015c003c005703470015c1114005704710015c0754005704df0015c288c0057046f0015c0a94005700430015c0b040057029d0015c2174005705fd0015c040c1689000f80038003e0bee000f81a58003e068e000f82318003e1756000f82228003e08e2000f8007800ae0056004582808011603aa0045851180116168a004580228012608d60049831b8012608de0049808480126054a0049827c801260092004f814e8013e141e00f08024c2eac0093000f0024c01140093002b0024c1114009304710024c001c009305f70024c0d2c00930a230024c11ac009304630024c075400930b450024c18dc0093046f0024c0424009304f90024c0a94009304df0024c0bf4009305010024c3004009303470024c004c009305070024c2974009305730024c059400930b910024c052c009302570024c06b40093013f0024c03f4009308130024c22a4009302910024c0c6c009303bb0024c0d94009302850024c0044009306b70024c277c009303350024c0564101d) (ReplayFast.packedGroup 3 0x2380048008e08c6002381a58008e08d60023828b8008e1756002383268008e0ac2002382ae8008e0ab20023803f8008e0046005d8302801760f3e005d81b6801760b22005d81ca801760202005d805a801760aae005d8212801760052005d82a7801761082005d86468017615ca054a8011c2eac004700070011c17dc0047000f0011c2fa400470b610011c118c0047034b0011c11ac004705170011c00240047031b0011c004c004701eb0011c00ac0047005f0011c01fc00470c010011c0054004705ff0011c1934004705610011c1574004705590011c1554004705510011c11dc004704490011c111c004704450011c101c00470023002ec0d3c00bb0b05002ec0d7c00bb0351002ec109400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64d0011c15840047055d0011c1564004701eb0011c00ac0047005f0011c0054004700230020c0dac008303930020c1e740083058f0020c0d5400830041002ec155c00bb054f002ec276400bb0c8d002ec2b940a95002380098008e0056002380038008e0bee002386008008e00be0023800a8008e001e002385b08008e17d2002380f58008e0636) (ReplayFast.packedGroup 1 0x11c0c6c0047000f0011c2d8400470be90011c001c004705f70011c3004004700130011c2eac0047))))
def a18 : List (Nat × Nat) := [(4,0xfd0788304132093), (7,0x7f0304132093), (17,0x1fa0c10588278132093), (34,0x38a0cc05b02b81580a804f027012609003601780a003b01800bc040008), (36,0xe006602b813c09c04982400bc04f01f00ec05c020), (39,0x17809e04d01f00ec06002000f807402200e), (63,0x1c5078039016c09c04982400e003e01d80c005e01f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5730053c28cc014f0c5d0053c3144014f025305a240106000e004182fb801060696004180118010604fa0041826a801060bfe004185d58010608ea00418238801060012004182d480106001e004185f4801061802004180098010608c600418226801060896004180208029e014e00ad80e9802b6172e00ad8353802b605fa00ad8056802ce0aae00b382ad802ce0abe00b3801081e12015b05530056c1e74015b079f0056c153c015b07a10056c0384015b0a5f057a4029e09aa00a780038029e0bee00a7825b8029e064600a782ff8029e001200a780078029e17d200a786008029e069600a780098029e175600a785a28029e0ca200a781868029e03a200a780f58029e02ce00a780108029e0abe00a783f28029e0ab600a782ab8029e126a00a782a98029e0f3a00a783cf8029e11fe00a783d08029e152e00a7803781d82008300070020c17dc008304ef0020c0174008300090020c003c0083034b0020c0d1c008304770020c11d4008307cd0020c337c00830c510020c2b6c0083071b0020c2d14008302cd0020c08f40d5d002380098008e088e002380078008e17d2002383978008e09aa002382248008e000e002382fb8008e0bfe002383958008e09de0023802e8008e17560023823a8008e08e2002380048008e0b52002386008008e0696002381a38008e08c60023823b8008e089a002382258008e004600418353801060976004185a28010605fa00418628801061466004182b980106052a004180208029e00c200a781698029e0d6200a781428029e0d6e00a7817f8029e166600a782ab8029e0ab600a782af8029e004207848020c001c008305f70020c15cc008302950020c112c008304630020c1134008306a70020c13bc0083005d0020c12dc008300090020c003c008303470020c11d4008304730020c111c0083071b0020c11f4008304970020c147c008306b70020c073c008301cb0020c1dc4008302e701474008e000e002382fb8008e09de0023827b8008e0026002382238008e001e002385f48008e0e5e0023826a8008e0892002382ff8008e0e560023802e8008e096e002380048008e1802002381a38008e08c60023823b8008e089a002382258008e088a002380e98008e0cf2002383478008e0046004180208029e00c200a782b98029e186e00a7834c828ca00c30c7d0030c2b6c00c302cd0030c1ae400c302890358401760012005d800780176000e005d82fb8017608ee005d827f8017615c2005d8519815ca0083000f0020c001c008305f70020c0d1c008304630020c11dc008304510020c112c008302d30020c0b540083045f0020c092c008302350020c15cc00830ae103574008e1756002380e98008e09f2002380098008e001e002385f48008e03a2002380f58008e061a002380038008e0bee0023825b8008e0bfe0023823a8008e08e2002380048008e0b52002381a38008e08e6002381a08008e0e36002382498008e0046004183e6801060ae60041861b801060b4e00418121801060d320041816981a02004705f70011c17fc00470c010011c1944004701670011c00840047055f0011c156c004705570011c24d4004705530011c153c004707a10011c2bcc00470af50011c230c1609002183f48008610b60021832180086037606588004c003c001300070004c17dc0013034b0004c0d1c001300130004c118c00130bab0004c11dc001304730004c1124001304450004c11c40013046b0004c2d84001305170004c17fc001300230004c0104001301d50004c00240043049d0010c284400430b2f0010c045c004302d70010c11bc00430adb0010c1c9c00430c750010c0b34004302790010c09ec00430a6b0010c19bc004302b70264400260082000980ea80026001200218003800860042005d83f48017610b6005d83c2801760c86005d80de81882004300410010c074c004301d50010c0c34004300130010c003c00430b610010c2fa4004300230010c00ac004301eb0010c001c004305f70010c17fc00430c010010c2eac004304490010c111c004303050010c11140043055f0010c24a4004307ab0010c156c004305570010c154c0043079d0010c1e7c0043054f0010c101c00430af30010c2bd4004304250010c2e34004300150010c00a4004308350010c00f4004300950010c028c00430beb0010c027400430c110010c2b94004303150010c018c004300610010c24d40043054b0010c15e4004308470010c008400bb008f002ec103400bb0415002ec105c00bb0c67002ec135400bb03df002ec0b1c12290041800980106001e004185b08010617d200418011801060056004180f580106001200418003801060bee004182ff8010608c6004181a58010608d60041828b801061802004181a480106068e004185d580106088a004182388010610c20041849e8010604ae00418237801061386004181a6801060082005d802e8029e0a0200a780848029e00be00a786098029e102600a781da8029e00fe038a802fc1fa400bf085b002fc190c00bf01bf0310401760896005d823180176089a005d83538017610c2005d802080176098e005d8007801760046005d849e8017608d6005d8003801760bee005d81a580176068e005d85d5801761876005d824e801761422005d85978017605c60a568020c003c008300230020c00ac008300130020c001c008305f70020c0d2c00830c010020c0d240083046b0020c118c008303470020c095c0083034d0020c17ac008304450020c11c4008305170020c21840083046f0020c24f4008309770020c1b5400830041002ec017400bf0b4f002fc284400bf0a59027b40176088a005d823880176000e005d82fb801760696005d82318017608d6005d828b8017608de005d81a3801760a02005d815280176053e04fc8020c11d4008304730020c169c008302e704a7400ae08c6002b80e8800ae0462093c8011c003c004700130011c11340047044b0011c008c005707390015c0744005702310015c133c005704bd0015c07340ed5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2385f48008e1802002380098008e08c6002385d58008e08ee002381828008e004600ad84bb802b6009a00ad80d0802b6008200ad82af802b6125200ad83d5802b60ab600ad82ab802b60aa600ad83ce802b60f3e00ad82a7802b60f4200ad8579802b6160a00ad8002802b6002200ad8039802b6142a002d82ab800b60f3a002d82a9800b60f42002d8039800b60022002d8216800b6016e002d8203800b6126a002d8034800b6013e002d8626800b6158a002d831e800b6013a002d8607800b602a6002d80aa800b6005a059c8053c1bcc014f0065034840106004207848011c001c004705f70011c13bc004700090011c003c0047034b0011c0d1c004704770011c008c008302750020c0104014f) (ReplayFast.packedGroup 2 0x15b00090056c1964015b00230056c11a4015b00070056c17dc015b04ef0056c003c015b0c010056c0d1c015b04630056c11dc015b02070056c0134015b0a330056c1894015b02590056c14c4015b01bb0056c08c4015b030d0056c2f940711002380038008e0bee002382778008e0bfe002380048008e001e))))
def a19 : List (Nat × Nat) := [(4,0x7e8304132093), (16,0xd5e0fc078024c102061), (17,0x7c838019a0c1056026412603b), (21,0x1fe0fd06082c013e099), (22,0x65c08882e815c0ac032013c07603700e8048022004), (32,0xd5e0fc0780380126081), (46,0xef0720304132093), (47,0xd5e0f8078024c102041), (48,0x2000ff07d03e41e40ee07603a01c80cf06682a814c04f), (83,0x6c02800c005a02a0088038018008), (86,0x3a095f823c0f907003341820a904c824c07c03b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7430008c28cc0115000f80038003e0bee000f86008003e0026000f80068003e0abe000f82ad8003e0aae000f83ce8003e001e0011800080046099a001182a9800460a9e0011857a80046002e001185d58004615e6001185f4800460f3e001182318004609be0011817e800460256001182ff8004603d60011849a800460f420011820380046085a0011801480046013a0011804f80046014a001184418004609aa001184bb80046160a001185408004600e609de8006c0004001b0a230006c1404001b00090006c003c001b00070006c17dc001b034b0006c0d1c001b04630006c2eac001b04750006c11c4001b07e90006c190c001b06590006c1884001b01b50006c06e4001b085b0006c15cc001b0a0f0006c0a64001b02a70006c2f44001b04fd0006c2a54001b0279034f400060012000180078000617d200018003800060bee000181a5800060026000182318000617560001800080036169e000d85ea8003609ae000d8006800460256001180f580046000a001182ad800460abe001183f4800460f0a00118020800460c860011828c80046036e06208002c17dc000b05ff0002c155c000b09350002c154c000b079d0002c1e7c000b054f0002c1e84000b04070002c001415e5000d8003800360bee000d8004800360002000d826b800360ae6000d81a58003617aa000d85a780036001e000d85f4800361802000d81a3800360026000d82318003608ea000d82388003608e6000d83d4800360fb6000d823b8003608d2000d828b80036146a000d84b68003608a6000d80208003609aa000d85e8800360abe000d82ad800360aae000d83ce80036001a0011827980046179e0acc8000c2eac000304750000c11c4000300090000c16a40003000f0000c2fa4000300070000c17dc00030c010000c0d2c000303470000c004c000304630000c11dc000304510000c1124000304470000c1114000300010008c26140023012b0008c119c002309870008c089c00230c590008c017400230ba70008c2b6c002302cd0008c1a04002300110011c28cc004705730011c25a4004702590011c0a24004702850011c0a040047072f0011c3034004701f30011c1ae4004706b70011c0ad408dd00118007800460002001184c280046044e001180038004608ce001184c38004600ba001181a38004608ee00118009800460256001182fb8004608a20011862c8004615b600118166800460d02001181a58004608c60011823a8004608e6001184b6800460416001182d38004603a2025c8000c00240003000f0000c2fa4000300070000c17dc00030c010000c0d2c000303470000c004c000304630000c2eac0003064d0000c11340003044b0000c1114000304710000c0004002300110011c155c0047055b0011c2c7c00470a690011c157c0047057f0011c0174004708610011c2e2c004702a30011c065c004707850011c0104004700f70011c0c34004701d10011c074c0047068f0011c04cc004709750011c325c004706970011c07ac004702fd0011c01240047031b0011c082c004703350022400460012001180078004617d200118003800460bee001186008004600260011823180046175600118226800460896001182a9800460f3a001183cf800460a9e0011820380046016e00118579800460046001183fb800460f42001180028004603a6001184bb800460d4e0011826a8004611fe0011817e8004600e2001183e38004600de08828002c1094000b05f70002c17fc000b0c010002c0d24000b01a10002c2c14000b00110002c01cc000b0005001cc285400730065001cc01a40073009f001cc1bec00730691001cc24ac007306df001cc026c00730439001cc10ec00730153001cc060c0e8d002385d58008e0aa6002382a78008e15e6002380098008e0f3a002380078008e17d2002383cf8008e016e002380008008e000e002382fb8008e1802002381a58008e068e002382318008e060e002382268008e0896002382228008e08e2002382348008e0c2e0023802e8008e08de002384308008e1716002381518008e032e002381868008e03a2002380e98008e0c8a0023826a8008e0d1e0023857a8008e0342002380088008e00ee0023817e8008e04da002385c68008e009e002383a48014a000300090000c003c000300070000c0d1c000300230000c01640003055f0000c156c000305570000c000400730c51001cc28cc011500018003800060bee000180d0800060646000180118000600b2000183f28000608d200018277800060bfe0001800480006001e000185f480006068a000186008000600260001823180006175600018224800060aa6000183ce800060f3e000182a780006016e0001857980006160a000180088000600020039818d800e60a0a00398063800e600ee0039803e800e60462003982b9800e609aa00398323800e615ea003984f5800e608a6003985c6800e603be003980c2800e6106a0039808c800e605fe0039801e8224a000300070000c17dc00030c010000c004c0003079d0000c004400030bab0000c154c0003054f0000c2bcc000303230000c008c000300590000c1f94000304630000c11dc000300390000c277c00030a150000c0bf4000300010031c0bfc00c704d50031c197c00c702070031c114c00c7073f057340166000e005982fb8016609de0059800480166001e005981a580166068e0059823b801660fd2005983c280166008200598321801660f86005980268016612da005985bf815ca00730553001cc153c00730007001cc17dc00730c01001cc004c0073079d001cc00440073000f001cc2fa40073079f001cc02dc00730069001cc313400730ae5001cc152c00730091001cc0164007300390031c101c00c704ef0031c0c8c00c7033f0031c0d1400c704750031c11c400c704730031c1ea400c709290031c1eac00c707e50031c160c00c70cc10031c02b400c704d50031c23fc00c704150031c000400c705f30031c22b400c708df0031c023c00c700630059c10d41075) (ReplayFast.packedGroup 3 0x7801f8001e08d20007826a8001e0f56000786008001e08ea000782388001e08e6000783d48001e000e000d82518003604ae000d818f8003605de000d8678800361722000d852e80036175a000d83ce800360272000d84738003600f2000d800b8003613ea000d80ad80036068e05c08004c12dc001301c50004c0a7c0b91000780eb8001e0412000782348001e13ce000781a58001e00020007817d8001e16720007812b8001e148a000783d18001e096e0b5a8000c11440003044b0000c1114000304710000c118c000300070000c0d1c000305f70000c0d2c000300090000c0004001b05010006c288c001b000d0007c279c001f04fb0007c0174001f046f0007c003c00230ac90008c2f440023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79f0006c0074001b05730006c3004001b03470006c08ec001b02ef0006c0bd4001b09f90006c33c4001b0b910006c2eb4001b01eb0006c299c19cd000782af8001e0ab6000782ab8001e0aa6000782a78001e0e6e000785798001e00020007857d8001e088a000781048001e03ae000780048001e0f46000785228001e0ae6000783318001e15ea) (ReplayFast.packedGroup 0 0x1b05530006c153c001b0af50006c0004001b0afb0006c1184001b))))
def a20 : List (Nat × Nat) := [(0,0x304132093), (2,0x65c07e03801700b605702b0138093048020407c03b), (3,0xd5c1c507c03841820b805682a0126091), (4,0x38a0e106682c015a0a80500260122084), (6,0x6340e284041f00f007083301820b90540278126040)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41d001dc111400770471001dc0c8c0077046f001dc0a5c00770013001dc00ec007f030d001fc1774007f004b001fc1dc4007f0af5001fc08c40321003b82af800ee0ab6003b82ab800ee13ce003b8000800ee0aa6003b82a7800ee15f6003b826a800ee083a003b82b9800ee001a003b81a5800ee001e003b84b6800ee088a003b8238800ee0646003b8237800ee052e003b8009800ee0f3a003b8003800ee0046003b839b800ee15e6003b823a800ee08e6003b83d4800ee0f56003b82c1800ee1802003b81a4800ee0606003b801d800fe15ea003f831f800fe172e003f85c8800fe0322003f8275800fe126e003f852e800fe14ea003f8665800fe00f2003f809c800fe02c604b0801dc1e7400770a21001dc300400770001001dc154c0077054f001dc2bec0077095b001dc005c00770039001dc1e7c00770461001dc2fa400770309001dc0644007701130603400e61802003983ce800e6002e003984ad800e60002003982a9800e60a9e0039857d800e608ea00398238800e608e6003983d4800e60fb60039823b800e60c12003983fd800e6176600398424800e600da003984f1800e607ca0039808582b32002705530009c153c002707370009c2bcc002702090009c000400270afb0009c11dc00270cd70009c338400270adf0009c072400270cf10009c1e7c0027003f0009c0074002706d30009c08bc002709850009c31a4002700b90009c101c002704250009c00a4002703150009c21340139000f82af8003e0ab6000f82ab8003e0aa6000f82a78003e000e000f82b98003e0046000f80068003e0002000f857d8003e0e6e000f85798003e07fa000f81048003e08d2000f84948003e13ce000f81a58003e08ee000f82228003e08e2000f80078004e0646001382378004e052e00138009800e619ae00398670800e615be003980e4800e60f3e0039801f800e6003a00398369800e6130a0039805c800e618ce0039801e81ec2002705530009c153c002705730009c008c00270af30009c000400270afb0009c004c0073030d001cc17740073004b001cc2bd400730b9700c84008e1802002381818008e171a002386518008e15ea0023831f82e5a0027079d0009c2884002703470009c15cc00270c010009c0d24002700010009c154c0027054f0009c2bec002700130011c11840047024f0011c08ec0047079f0011c25e400470af50011c005c00470bb30011c01b4004701230011c278c00470ccb05d84004e0f3a001385108004e068e001382b98004e0002001382a98004e0a9e0013857d8004e07fa0013826a8004e083a001386008004e0692001381818004e00260023812d8008e063e002381198008e1722002380c88008e0736002386658008e0216002385728008e023e002380918008e0a960023836c8008e140e0023817e8008e13ea002383468008e038e00308009c1e74002703470009c3004002703490009c0004002705530009c153c00270afb0009c18fc002702410009c005c002708e90009c1e7c00270bb30009c01b4002701230009c278c00270ccb05d84003e000e000f80008003e0abe000f82ad8003e0aae000f82a98003e0a9e000f857d8003e0e6e000f85798003e07fa000f81048003e09aa000f820e8003e1802000f81818003e088a000f83d18003e0fca000f825b8003e038a000f814a8003e13ee000f80018003e0b92000f81808003e0392000f81868003e049e000f831f8003e0482000f85c68003e12b6000f84748003e156e000f800e81e7a001b05730006c001c001b055f0006c156c001b05570006c154c001b054f0006c1cdc001b0af30006c0824001b04d50006c1eac001b0c010006c0d2c001b00010006c2bec001b04750006c11c4001b04730006c1ea4001b0cdf0006c0034001f03470007c0bac001f0cf10007c2974001f0ca30007c0644001f079d0007c239c001f0a0b0007c01e4001f004b0007c2884001f078b0007c190c001f0cbd0007c047c001f01630007c29c4001f090903f2400360412000d82b9800360696000d866f8003608ca000d8003800360abe000d82ad800360aae000d82a9800360a9e000d839b8003615e6000d82348003609aa000d8600800360002000d857d800360606000d8262800360892000d812b8003604b2000d8186800360c7e000d818f80036171a000d80068003e0646000f825b8003e13ee000f83f28003e1316000f81808003e0392000f822e8003e13ea000f83ce8003e1286000f801d8003e1442000f81138003e14e20af88006c3004001b0b8d0006c0c7c001b04650006c15cc001b04d50006c1eac001b00010006c157c001b055b0006c155c001b05530006c153c001b0afb0006c1e8c001b000d0007c33c4001f000f0009c06440027079d0009c044c00270a210009c005c00270c07018440036063e000d8232800360002000d82a9800360a9e000d857d8003607fa000d826a80036083a000d85f480036045e000d81138003612c6000d847f80036130a000d800e80036080e000d8633800360126008e8003c0824000f04690003c0004000f04450003c075c000f00090003c1e8c000f0a450003c001c001b04650006c0be404ad000781a58001e13ce000782228001e0002000781048001e03ae000780048001e0f46000785228001e0ae6000780088001e08e2000782378001e0f56000782af8001e0ab6000782ab8001e001a00068008c0bec12d9000d8230800360f3e000d82a9800360a9e000d839b8003615e6000d80008003615f6000d82b9800360cc6000d857a80036007e000d8222800360412000d80eb800360012000d826a800361802000d81a58003608ea000d823880036001a00118284800460ee200118194800460d3e0011818f80046001e001181178004616c2001183ce80046084a0011801480046002e08b68007c15cc001f0c010007c0004001f05530007c153c001f0afb0007c11d4001f04710007c11cc001f07a90007c33c4001f0a5d0007c2eb4001f079d0007c239c001f00790007c005c1571) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x41d0007c00e4001f079f0007c2fa4001f0a0d0007c141c001f09f50007c033c0195000d8003800360412000d8000800360abe000d82ad800360aae000d82a9800360a9e000d857d8003609aa000d820e8003613ce000d81a5800360606000d8222800360ae6000d80068003e0046000f8007800ee12da003b801d800fe0f46003f83f2800fe096e003f80e2800fe052a003f8001800fe0b92003f8009800fe061a003f831f800fe0072003f83cf800fe17d2003f85c8800fe0322003f845282972007709e7001dc15cc0077034b001dc003c0077096d001dc003400770007001dc157c0077055b001dc155c00770553001dc153c00770737001dc2bcc00770209001dc000400770afb001dc13540077) (ReplayFast.packedGroup 2 0x8e18020023800b8008e171a002382158008e0002002382a98008e0a9e0023857d8008e083a0023827a8008e126e002380658008e1572002380678008e0f3e002384fa82832001f0c010007c1e74001f00170007c256c001f0b8d0007c2a34001f042b0007c0004001f05530007c153c001f0afb0007c1354001f))))
def a21 : List (Nat × Nat) := [(3,0x35707141c20c105682a0126091), (6,0x35707141820ad054024c122040), (7,0x6340e283e01e00e006082b8150093020808003e01d), (8,0x7883901c20cf062830415a093), (9,0x6340e283e01e00e4068033c1820af056824c122038), (17,0x38b98d038a0fe07c038018209302080f806002f014808003e01d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x475000ec11c4003b0473000ec1ea4003b07ab000ec160c003b000d000ec005c003b0203000ec155c003b030b000ec2c34003b079f000ec0004003b0553000ec153c003b0afb000ec011c003b07a1000ec10a4003b0ab3000ec0d2c003b0c01000ec0d24003b034d000ec1354003b0405000ec1074003b0929000ec11dc003b022f000ec2bac003b003d000ec169c003b0003000ec0074008b088d0022c033c008b00670022c032c008b060b0022c0d1c008b03150022c1a04008b0c5f0022c12240d35001d8239800760616001d823a800760696001d8600800760692001d81a6800760b4e001d8117800760002001d857d80076008e001d826a80076083a001d81808007612ca001d822c800760a26001d82a5800760e7a001d862b800760622001d85728007609ae001d8201828aa000700010001c157c0007055b0001c155c000705530001c153c00070afb0001c1e7c0007001d0001c1074000709290001c3004000707a30001c1f9400070b630001c000c008b0af30022c2d24008b03fd0022c2b94008b0ab70022c152c12c9003d8003800f60abe003d82ad800f613ce003d823a800f608e2003d8239800f60f52003d83d5800f60b06003d8006800f6002e003d823b800f615d6003d8101800f60002003d82ab800f60aa6003d82a7800f615f6003d8023800f61566003d81a5800f603ae003d8522800f605de003d83d1800f6096e003d814f800f6189e003d85ad800f612ea003d863a82482005300070014c157c0053055b0014c279c005304750014c11c4005304730014c1ea4005307ab0014c160c0053000d0014c005c005302030014c321c00530c010014c00040053032b0014c2e3400530c910014c075c00530a450014c0bbc005307a30014c12dc0053029f0014c313c0d81001782af8005e0ab6001782ab8005e0616001785868005e0f3e001780008005e0aa6001782a78005e15f6001780238005e1566001783d08005e09aa0017820e8005e08ea001782388005e08e6001783d48005e13ce001783d58005e0b06001786438005e1802001781a48005e0f3a0017847f8005e002e00298007800a6171a00298648800a6148a00298095800a6151607e48007c005c001f001d0007c2ecc001f08d50007c01b4001f09370007c24ac0255000d8000800360aae000d82a9800360a9e000d857d80036008e000d8185800361566000d81a5800361802000d81a480036069a000d826a800360f42000d8202800360992000d823880036190e000d82308003617d2000d80d5800361922000d84c2800360156000d80068003e0f3a000f849a8003e0bd6000f84748003e002e000f849b8003e0dbe000f81218003e047e000f845d8003e00da000f817f8003e0b9a0bb48006c1184001b034b0006c11dc001b02030006c335c001b0a110006c248c001b02f70006c2ce4001b0ae904ba4001e1252000786008001e0002000782af8001e0ab6000782ab8001e0aa6000782a78001e15f60007839b8001e15e60007800380036001a000f82158003e194a000f8007800a6063200298017800a6171a0029801f800a60052003d82ff800f60156003d801c800f60f3e003d8513800f619ae003d85f9800f6007a0045805080116106a004585f58011612ca004585728152a007f0985001fc088c1991003982af800e60ab6003982ab800e60aa6003982a7800e615e600398054800e6118200398014800e6117e07e48017c0c0c005f0af50017c18fc1805001f86008007e171a088c8007c0004001f00070007c1cdc001f000d0007c3294001f055f0007c156c001f05570007c154c001f054f0007c2bcc001f042b0007c0d2c001f0c010007c0d24001f034d0007c2bec001f03fd0007c0824001f04690007c1354001f041d0007c11d4001f04710007c11cc001f07a90007c279c001f07ab0007c160c001f09290007c321c001f03030007c1124001f079d0007c2a34001f000f000fc2bd4003f063f000fc008c003f0039000fc2fa4003f0231000fc1e7c003f08ff000fc240c003f04bd000fc0c04003f003b000fc1c0c003f006b000fc034c003f0097000fc032c003f093b000fc135c003f0457000fc2d84003f05ff000fc225c003f0943000fc0614003f001f0017c1e8c005f02ff0017c1614005f075d0017c1f4c005f002f03cc400ee0412003b819b800ee029e003b82d7800ee0c4a003b859c800ee05da003b85e381a1a00730001001cc154c0073054f001cc2bec0073041d001cc11d400730473001cc11340073044f001cc1744007304f5001cc132c007304a5001cc0c040073031f001cc08ac007300cb001cc1e7c007300d305144008e0f3a002380008008e0e6e002386528008e0aa6002382a78008e15e6002382158008e0412002382348008e15f60023820e8008e08ea002382398008e08ca002384a08008e11e6002384978008e0462002381158008e0ba2002383cf8008e0996002381808008e1452002380698008e01960023826d8008e166e0cb48007c2a34001f079d0007c0004001f07370007c3294001f05530007c153c001f0af30007c10ac001f0afb0007c0ff4001f03170007c1354001f04750007c11c4001f04730007c1ea4001f05830007c3004001f03030007c0c14001f0b8d0007c256c001f00170007c003c004704650011c008c00730937001cc2ae40073079f001cc06ac00730ca7001cc2614007309f5001cc00a40073003d001cc01b4007300a3001cc1d74007306d7001cc2fac007306df001cc2a8c007303fb02d54008e08ca0023819f8008e0f3a0023800b8008e151a0023826a8008e0002002382a98008e0a9e0023857d8008e068a002385f48008e12c60023847f8008e111a0023800e8008e1572002384248008e00da0023804a8008e02a6002386268008e142e00238219820ea001f095b0007c2a34001f079d0007c0004001f07370007c3294001f05530007c153c001f0af30007c0824001f04d50007c0d2c001f000f0011c2ce400470023001cc0bb4007304ff001cc2f1c0d0d) (ReplayFast.packedGroup 3 0x3800e8000e0d2a000380018011603ae00458522801160f460045825b801160f260045814f80116180a0045862780116007200458303827e20007001d0001c00a40007055f0001c156c000705570001c0c2c000709e70001c11d4000704710001c11cc000707a90001c1eac000705830001c001c0007000d0001c2c340007079f0001c0004000705530001c153c00070afb0001c011c000707a10001c10a400070ab30001c0d2c000704c90001c13540007041d0001c24a400070c010001c0d24000700030022c00f4008b00cb0022c2ac4008b00cf0022c0e64008b001f0022c2b94008b054b04b2400f609ea003d826d800f608ca0a10800ec00a4003b0007000ec157c003b055b000ec279c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x383d58000e0b06000380008000e0abe000382ad8000e0aae000382a98000e0a9e0003857d8000e0616000380238000e001a000383cf8000e002e000381018000e0052) (ReplayFast.packedGroup 0 0x381a48000e069a000380038000e08ea000382388000e08e6000383d48000e13ce))))
def a22 : List (Nat × Nat) := [(1,0xd5c1c50628304150093048813c08201f), (3,0x1ab838a0c105682a0126091), (7,0x38b830415c0ac049817809e03e01b80c005e02d013008003e019), (15,0x1c508f038012604101b807c03200e), (17,0xe2e63407c83901c00ce062830415c0ad050027c1260910278104060029), (23,0xba00c1057824c12201e), (28,0x1ab838a09c02f013c08203b01b808003e019), (29,0x1c5c1fe0e4062830415a09304881bc09e02f), (30,0x3f81c00c1052024c102041), (31,0xc105782b412603a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1662 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1662 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1662 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1662 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1662 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1662 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1662 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1662 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1662 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1662 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1662 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1662 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1662 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1662 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1662 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1662 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1662 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1662 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1662 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1662 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1662 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1662 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1662 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1662 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1662 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1662 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1662 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1662 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1662 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1662 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1662 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1662 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1662 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1662 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1662 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1662 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1662 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1662 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1662 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1662 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1662 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1662 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1662 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1662 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1662 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1662 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1662 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1662 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1662 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1662 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1662 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1662 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1662 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1662 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1662 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1662 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1662 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1662 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1662 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1662 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1662 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1662 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1662 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1662 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1662 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1662 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1662 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1662 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1662 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1662 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1662 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1662 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1662 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1662 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1662 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1662 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1662 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1662 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1662 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1662 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1662 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1662 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1662 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1662 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1662 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1662 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1662 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1662 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1662 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1662 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1662 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1662 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1662 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1662 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1662 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1662 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1662 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1662 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1662 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1662 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1662 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1662 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1662 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1662 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1662 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1662 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1662 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1662 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1662 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1662 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1662 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1662 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1662 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1662 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1662 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1662 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1662 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1662 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1662 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1662 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1662 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1662 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1662 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1662 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1662 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1662 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1662 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1662 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1662 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1662 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1662 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1662 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1662 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1662 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1662 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1662 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1662 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1662 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1662 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1662 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1662 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1662 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1662 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1662 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1662 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1662 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1662 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1662 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1662 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1662 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1662 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 24, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1662 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9688) : outRef i%2≠0 → outRef i/2<1662 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9688 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9688 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9688 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9688 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9688 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9688 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9688 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9688 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9688 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9688 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9688 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9688 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9688 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9688 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9688 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9688 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9688 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9688 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9688 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9688 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9688 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9688 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9688 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9688 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9688 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 62, newAt (1600+i.val)<9688 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1662) : newAt i<9688 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
