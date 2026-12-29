import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3c7c6298b3e2b48a9e29289dd0d3116e2763df02d50b50f860b4c2d13df82d089d41930648e520644e4a063ce48063a2a48a3e274112c7fb27d82c30b089f20b049f027bc2bf2008187200c18506101831fcc18108d444f110443a05982a10d743580d5c2970a482560920242090415a else (if page < 2 then 0x537d4de0668199545d511065950e543411a046411553ae2fe8bda2ec8b862d28ade2aa8a5627a3198c9731a53ea33f11754ab53a44f9cc0f3018c1330310df30610f0302125930390e24d14c12439d23e8ad89cb275a2b51f08e2c20186401880f34187c62f40b0f15183cf1418d10d4 else 0x8a6227e3098c2758ecc3858dcc3a2ca0b1b5710b272c695c02c996ef56fd6df26849ae55909a95b1d5611970654194c65719586591960652556555819555b756da27d10b550810d446e58fd62958843750dd14f40dcd4f153c14ef53b94ed0b7957f0b6d57755d826453a8262539d4e6)) else (if page < 5 then (if page < 4 then 0x8afa29b8a058244d7535f5bd16f75eae3578d363248c362e78b5e2bd8a012655b3926649b92715b417938d323368cc630c8b9a2d68af22ae8a6627f593979059357a8410504d573903f41315cd412d5cc5e98f4c3d5556e3d2956c5e363358cc23228c2e3018be62ef8b962d58aee2ad else 0x7065fb27c69bf97c65f79702df786b89f577d75ed96611eda7b49ece6f99d786ee1de86f21d5c6eb5e246f49d7175c1bb17775ddc6f05db276eda5865b9d2565add1d65a5d196cd5b316b1d7535d417558d7235b8d3e30f8ba62bf4ff53fe50013ff50054038d6a3588d3a3388c3a2e8) else (if page < 6 then 0x782e17a7822178766614d852dda08529c33851a173850dc3485b1b2c5849603597565c59ad6696ba21168452113856a159856214e843da07843610c841a104848e1225415503794d4c453354bf53014ca532de387eedfb581dd31a4c9d31f4c6d216489d21d4861c257ca1c0f7e09f10 else 0x30fcb2a281c9b0205472519944700de426a83ca0f783d20f887f60fa83d61fe83f220188d61f687e21ea822a096878e08982561e282621e588a6240809e02980c61ca80a20308726034873221a86a21a986ae19f7e59fa28619f9f86122247cf5f458555f4485521538851e4b864e18e))) else (if page < 10 then (if page < 8 then 0x364cd762e68b802dc86b52af4a902a0ca5c23248a9226488b142050d141c50214044fe13c44e213444bf12f44bb129c568142c4785222102537584160e5834609582260258045fb17c75edd7ac5e817945df57575c6d7065be16e75b49686573d56f501d3ba46b1124413cf953d58e62 else (if page < 9 then 0x3e64e933a04e803994b752dccb6e2d9cb662d58b552d50b432d08b412ccca5a2964a532944a502900a312844a0e225c8962244890223888d211884521118125fd173a5cd57325cb554d552952f512d447510943f50b9206480d1fd47510bf42e50aa41e90013f40fb93ea0dbe36e8dae else 0x547978c38314fa36c978f36c0a06280d5852814a045bb881254696c62c58b0c4ea8b1440d4b124cd4f3c48f49911e88e101e6079d382d1c01e6d1bb3800d793570d4e353478d0b5c2c40aa02a60a882980a5428f061817005b01670570155042c0fa03a00dd423508642010533ebcf9c)) else (if page < 12 then (if page < 11 then 0x84bdd3287121c273f9c907321cc7731a1c573158bd77ee0ae81cddf47e1e0727641f31760605e763df30806dd887caa01a738deb68189eb1816e00a73e5eb0800dea872f1ca17275c9c6969a466579959653da4f659195263a58015fd4f913e515885ea57a75e94e5d3984e60547ce5f else 0x82e1cc352b17eb860d83f85494ad668d4ae7f394ab3bc0c7e7288c5e73109d74841cca315dc9f7af014585091573361c5d334d3d22d0115b3aed4387421b9d838d55788f9f687d9e2277d9a225888dee17b921337b8e2187b8a215884deb3847e11e885a2068589dcb772a1df74ce1c8) else (if page < 13 then 0x58014004877348b90c24028ef1521174c5b116c52b209075db976d5bb16a956cc4721a517a400c1816604581a5fb57ef8349421583d83860c638f8e3a38d8e2e38a8e263888e1e3868e163838e0803666b01034e55d856c7594170221667259c95717dc8f6e2df7272fdb1e8109313 else 0x5d79788462d3935f8d8186e29ca33775281796c50e7249c8e827137d8191c5e528d82172954315185cb53d5183d7cfd5c98e4d8c52b2890967b9d3a7b0d60e6c9403188edaa67f68cb9328980e44453925918d785e5964744292884405ba62fbe15687021f519e4692008001b0068017)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5be60bd87be0c482ae0a8751613709f02187745dd2859db066639b1b7af9ff18685e1c0d11e7367619a86661e6e7fa9fee7fb20506d860be82fe0c16c29b127a29ef56dc5f70617df6f66d5b8c6e59f656e65a2783c21e660dd916744850c7d2582b2f81b2d733104a8e696db49b5bf3 else (if page < 16 then 0x3344b13307c75f798daf86c1609f049022d4a8170c4e753941020cd63370cd43720ddf0cc8212083d29c4a94351069d3d34f543c10f203de100515d45783c010541ca0ba41e407801b07e260947fc204666e1f916c1de0e7455e7086801e76d760a764adb6666f1ec868be05a814e051 else 0x7bdd92388a07537149154a50e413dd47eb3ddc9e91f80f7427987e9277c14a40f13507f79f394371f347e6575c6e4983e4d8d22207b9b0e669481a09e42745ba41426e51b90729a06183a60856e39b9366c20157d45a2480521db76c18ae86c0ca14595c5132b497145448107e00746)) else (if page < 19 then (if page < 18 then 0x3ac1778e6cc68486c57f4f246075d6568f5a6c2e80dc5fe20fac02b06bde6d75417805a6163186b9060418522f430d32d554561b56d100c5bb548648c10c45a4ce7a39ed6e8824968e4e5a0870c4120f60d49d85d20b9e4c3528f85b808055397e17281b8d0a4d212715d209534df98 else 0x711e623cea0b9148d3265d14c192b180a644f9a995d18110306809177cc510487d61753505f758bd7e58111ba15d86394370c7285e1dc8d15ace7c5d282320248e66451576b1720231732d53154c931d6c3038f08385a604d522025e0dc48e601df572c0790c142fd1cb009059282b0) else (if page < 20 then 0x10edb1144d49b818047c6330c6124e6c93926092930f5d2926719bed6fc81893e9d2267f8dca85244e1e5b3090f5f7143b12d852f132c49e21548562885f0975f5092506568b3eee1805f880016e6006071981db0fd104e32b8ca07191b734d0d6a70edc12a0fbc3a515e0cac06783c6 else 0x30892135af03e46e202f6723046f5dfd67d05fc9ad85f98026f70434790c99d735012286f4f9a309458e2bd94e245043af320cc8d531d23258503423228cbd32213fb32e1b01398c10d6cad3eb4fa5b0d53193ec522dc6064d930022ed76625d515f38685f26bf496938ccc9217a4cc2))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x4c59cbd646e2114c70cc486f93f633013f9570d3fa4fc0c8c306e13e4e14cbe322cc8132ad3f2327929d4645817241519c45b17675f80f364624f3546497dd6bcd18846413ac72c518a02c974704f931258ac5cc0e413cc1941cae16340b972a42f9826dcbb4e2949348540815898323 else 0x3cc5196751c18b15c9d3e3328b1d46647587f752894e1dfd746bc6760d3129a524865b31896276034e1f4c41f17607c077463d31438b534672b183c79850f95af964101d07c759000854845cb85df8f3058a9af443e8e544c290db196839f0e6a2126e5544e453063d4c54254048491f) else (if page < 24 then 0x72215fb61ad8a862855f14fbdc7162358ab57d18a97e78e8d2d8daf1705056c214cb2d288090a226c9035d00be62b2c66c0f698bb6289fe561e1fd07f3dec762b189d627987e71e1c837e5219961ecd4b3530b2e881219a7f2587f7f59847880d87762b530265f1f2f5f517fa815039c else 0x2fa5cb772783d225bd3094a55b9140a1b8f6e5db896bc8c2a0161ca702ed0f12c353e34be5820496128b43dc63558f0cc90ed45852bc97f7258c223160d30b4c3a09e77c9fc21811127486621071ed6bd0c2952e44a066a0a6969484d98ba4e69c8932091034a39296332d7da75215a3)) else (if page < 27 then (if page < 26 then 0x3f8c7c21f06134a456c170fe205512a0f661cc91274390d55f99feb55b556881fccd7046c50f10d9b72720175b0eaa00d2874de90d2588b72458b372bd60c264914e4c3217d30b00a82719cbe02b4ad1517c3f502b162472e54604c616234c5cc6772c10ce2fac0af2fb13475d483b1 else 0x31f4f9846053ad6691cab4c44bf42fb518752e1b58730841031ed71a01860a072d98c43124c2b015dcba52a811148521b172b5ca47d3d06f8218b297304c0b4c19c87420a0d85e0ccd2605099838487535845c7d8365eea62e0c8583b5c7e72060496261c240fe17d17f70deb65dc3a7) else (if page < 28 then 0x5ae5b9a0f58d2572cd1766e70b9916f52907325cc0198512347dd1491335cb27da5f50102ce252fc5fd80f4c3d96100caa7cc96843d1db028038c10016cbe16e6dcb43180cdf46197df4c3d3d907249454eb873752653c672a8c8e215d4a031c452001913a807212b352e4b1002f13a3 else 0x23a00b30120)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x317cf7600052332d3122d4aacb3c4d6cc48173850800e0aff12817ea306e02502297e43180c5331a5f8274d8abf434deb94c290d412850e6316d2137e7dc2974e42d27e60c7f0f6839c5e8d7df7e9129f1758edd19186477f00c4716e408c7d45f9a13c85736ead04c4dc935c18d0b00 else (if page < 2 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1c5068a1db378a1c008 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287)) else (if page < 5 then (if page < 4 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287) else (if page < 6 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287))) else (if page < 10 then (if page < 8 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else (if page < 9 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287)) else (if page < 12 then (if page < 11 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287) else (if page < 13 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else (if page < 16 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287)) else (if page < 19 then (if page < 18 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287) else (if page < 20 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287) else (if page < 24 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287)) else (if page < 27 then (if page < 26 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287) else (if page < 28 then 0x8a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e2878a1e287 else 0x22878a1e287)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x8203101780a7101780b40232f094cbc23f2f08ecbc2332f088c101f80c405ff80bc05600f968447101780b4057ac07602b005eb01780ac017ac07602f015f602f015802fb01680ac017ac05e02d015de02d015802e52111ce037013801f380bc04e007ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003c7c23b1f08cc7c223f807c03600fbe01f00d805ed80ec03e01bb601f00d802fb00f806c0176c07601d00ddb00e806c0176c03e01d00df601f00e806fe01d00d802ff01b807c02f5c06e017003d701b807c02f5c03e017003ee01f00b801eb806402e007dc03e01900bfc032017003c401e00d004cf017807c01f3c05e011007cf00f804401f3c02200f003cf008803c0173405a011006cd00e804401b6807402200d9a01d006802e6804401a00b9202900c8026480a4022009920190088026900c804401348064012007,0xa780a4a0a1d0a0709f109db09c509af09810954093e091108e308b50887085a082d07ff07d207bc078e07600732070506d706aa067c064f06390623060d05e005b205840556052904fb04cd049f04720446041903eb03bd038f03620334030702db02af02810253022501f701c9019b016d0140011200e400b60088005a002d0000) else (if page < 2 then (0x59024811c08b44092047022e7027811c00f5c09e047003e702b813c08f9c0ae049023cf024811c00f9c09e049023d7027812408f8a0650228017140aa045002e2812408a005c5032812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0018004101f00f007003001050018008002080f807803801050018008002080f007003001060820408203fc102080fc0438204101f80c70408203f01ce0810407e03d8103f810407ffc07e03700ffe037017807ff80fc07601ffc07603700ffe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7611f9d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a9b847e6c0b601f00e006e032013005a6c0b603b00f8070037019009bf01b809c02fc4082031008f101880a4023c4082031014c101880a4023c406202d008f102080c405bc406202d014e202d0148046080c405a029e203101780478810406202f,0xbf70bc90b9b0b6d0b3f0b110ae30ab50a870a590a2a09fb09cc099d09870971095b0945092f0919090308ed08d70873080f07ab077c074d071e06ef06c0069106630636060805db05ae05800552052404f604c8049a046c043e041003e203cc0368030402ee028a022601f901cb019d016f0141011300e500b7008a005c002e0000) else (0x58423361088df02b813c03f7c0b604f00fff030817c09f840be05700fe102f815c09f840be05b00ffd030817403b840ba04d00efd030817409bf40ba05b00edd02d813403bf40ba05b026e102e816c03bf40c205d02de102e816c09b020790308167c8164092019f206102c8067c81840b2049c205902b8067c81840b2057c205902b8127881840a2011e2051024804708144092011e205102680470814409a011e205102780470814409e011a204f02480478814409e049c205102781268813c09a011e205102781370814409e04da784469c06e02f014009e04a023003a9c0ce03701780a004f025011a9c0ce03701780a004f025003b3c0de04f007e781bc0be04fcf037814409f9e05f028813f6813408a00dba04d02280376817409a045a204d02280376814409a045ba051026811768134096045ba04d025811688134096045b604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812f4812408a009d205902481168812408a009d20510248116c8144092045,0xbdf0bc90bb30b850b570b290afb0acd0a9f0a710a430a1509e709b9098b095d092f090108d208a408760848081a07ec07be079007620734070606d806aa067c064e062005f205c405960568055204ee048a042603f703c80399036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x17d08fdf42337d088c081fc0fa07bf606b02d80eff81ec0b603bfa07b035816ff81f40f605bfe07d03d81aef2171bc8586f2149bc8506f212dbc84a6f211fbc8447b819c0ae037fe077033815fc81dc0ae037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88536e2141b884b6e2129b8847ee211db88466e2111fe06f035813ff81c40de067e206f035813ff81c40de06bfa06d02680b7e81c40da02dfa0710368137681ac09a02dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681afc81a4092029f207103480a7c81c40d2049d206702480a7c81a40ce049f2071034819ec214fb08536c2149b08506c213bb084dec212fb084b6c2129b0847ec211d,0x881086b0855083f081007e207b407860758072a071406fe06e806d206bc06a60690067a064c061e05f005c20594056605380522050c04f604e004ca04b4049e04880472045c042e040003d203a403760348031a02ec02be029002620234020601d801aa017c014e012000f200dc00c600b0009a0084006e00580042002c00160000) else (0x3c41620af048f883041620aff105882bc153620af0548247041620af054f882c415e0adb105782b4123820b105782b7b415a0ab046f682c415a0abeb05d82bc1577e0b7057829f9c16e0a7043f382dc15e0a7e705b82a414fce0af054829f841820a1048f08304142099e10508264123c20c105082778414209d048f0828413a099a104e8264123c20c1050827f0414209f048f0828413e099c1050827c1334209f04c82478414209f04ee0828413e09da104f82741234209f04e826f6c17609f04ddd827c13608bd705b825c10fae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825f3c15e091047e7827c12208fa104e824411b0207d03c8186040fe071030c081fc0fa061bf85f6fe179bf8586fe141bf84b6fe11ffe06f02f80fff81dc0be03ffe07703780fff81ec0be03ffe07b03780fff81ec0ee03fbe85e6fa171be8586fa14fbe8506fa12d,0xa8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c020601f001da01c401ae0198016a013c010e00e000b20084006e00580042002c00160000)) else (if page < 6 then (0x7e83841ba09dfd070837419bfa0dd06d8277f41ba0db066fc8364192099f90708364193f20d906b8327841b20d704cf083641ae0c9f10688324123e20e10688327c41c20d1066f0834419e0c9d10678334123c20d10678337b81bc0d0067832818c08eee06f034019e0ca063013bb81bc0d0067831811c04eef067823c09fbe0cf047813fbc1be0cf027ef834419e04fed066831411bda0dd0668317b41a20cd062ee834419a0c5eb06d8334197d60cf066832f6c19e0cd065fc83a41b20c9e906c832418ba20c90628227a41a20c9062ec83441920c5e9064831c18ba20c906383179c19e0c9063eb833c1920c7d5066831408baa0c90628116000c105f02f01700b00504041820a1020c041820b1020e082c4142041c105c8284083820b905881070417a0b1020ff82fc17609fff05f82ec15f7e0bb05b82bffc1f60bf05ddf02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40bc05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0be05c02dc14c09601b788304162091f106082c4153e20b10568247c41820b1056f882c415a0a9,0xd970d680d390d0a0cdb0cac0c7d0c4e0c1f0bf00bc10b920b630b340b050ad60a800a2a09d409a509760947091808e908ba088b085c082d07fe07cf07a007710742071306e406b506860657062805f905ca05730543051304e404b504860457042803f903ca039b034502ef0299024301ed0197014100eb00bc008d005e002f0000) else (0x9f00fce80766c037320199700bc9804e440231e00f8d006c48026020f10708306020f90788306020fd0708306020fd0788306020fd0788386020fd07c8306020ff0708306020ff0788386020ff07e8306020ff07e8386020ff07e83c7fc1f60ef06fff83ec1ee0dffd07d83b41bbfe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae020ff07c83dfdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7f107683a41a3e20ef0748347c41de0ed068ff83c41de0cff1076833415bfa0f107682b7f41e20ed066f883b41d60adf107683ac19bfa0f107683afc41d20c9054fc83c41d20a9f907883a4193f20e907382a7e41d20e7064f883a41ce0c9f907883a41cffe0df067827ffc1c20df067f0837c1ae0cf,0xac80ab30a9e0a890a740a5f0a4a0a350a200a0b09f609c6099609660936090608d608a608760846081607e607b707880759072a06fb06cc069d066e063f061005e105b205820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x180093020008eb812602e011e0027812604000f5b027812603600f57027812602e00f57027805c01e009fc027012607800e64027012604800e60027012604000e57027012602e00e60026012604000c5b026012603600c57026012602e00c56026012602c00c7c02b81200780170043cc15c0900170042b812007301700433015c09002600b8021900ae048012005c010ba057024007402e0085702b012002e0160042b815009001700a00215c090017008c0217409e04800e803c010ae04f024005c01e00856027812002c00f0042b81380900170070021fc09304801f80215c09304800b80215c090017004c0219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702be881473409b92049bf01fde80f6c40635e02fad016d580aea40534e027,0xa710a420a1309d7099b095f092308e708ab086f083307f707bb077f074306fa06be0682063905f005a7055e051504d90490044703fe03b50379033d030102b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x2d815c0ac01b00b8059740b605400e806c028ba05702a007402e0145b02b815003601700a2b81580a801700b0051740b604f00e806c01ef3057027805c01eae04f01cc05c01eba057027807402e00f5b02b813c036017007ae815809e01d00b003d6c0ac04f00d805801eae056027805c02c00f5d02a013c03a014007ad815009e01b00a003d5c0a804f00b805001eae04f00b804601efc05702700f802e00e7c02b813807801700732015c09c02400b8039740ae04e00e805c01cb6057027006c02e00e5702b013802e0160072b815009c01700a00397409e04e00e803c01cae04f027005c01e00e7e02b813007c0170063e015c09803c00b8031980ae04c013005c018c8057026009002e00c5d02b813003a0170062d815c09801b00b80317409e04c00e803c018b604f026006c01e00c57027813002e00f0063f81f009303f01e3e0126078039fe038012607c0307c038012607803070024c0e6060f0070024c0e0060fe064024c0fc048f8064024c0f0048cc064024c098048fe060024c0fc040fc060024c0f8040f8060024c0f0040c004981cc081c00c00498180081f80b604981f006df00b604981e006de00b604981c006d800b6049810006dfc0ae04981f805df00ae04981e005dc00ae049818005d800ae049810005df00ac04981e0059800ac04981000596c0ac04980d80595c0ac04980b8059fc09303f008fe0126078011f0024c0c0023,0x105210090fc00f770f2e0ee50e9c0e600e240ddb0d920d490d000cb70c6e0c250bdc0ba00b570b0e0ac50a7c0a3309ea09a10958090f08c6087d083407eb07a20759071006c7067e0642061305d7059b056c053004f404b8047c0440040403c80399035d032102e502a9026d023101f501b9017d0141010500c9008d005e002f0000) else (0x1a40ce047de069033e502280974819408bac047ac0cf94047ec0b601bb604b00dfb02d812ef816c037740b601bbe05d02dd902b805ec815c08f7c0b2057fa03d00efa02d00efd02080f6080f403b0407a02df407601d8203d01dc101c80a7c80e406fc80dc033d402bd404b28057d00afa025ea033cc02bd80dc067680a404b9808eb011ce02394047d00c8056580ac0175806c0172c01e00bac01e00bd803c01758034017b006802fc01a00b9c02e0078e00f003ce00f003dc01e0079c012007f004801e2809400b1402a0058a00d002c50048017e01980ae03c013005df00c805701e009002ecc06402b80980480175d02d815c03a01b00bae816c0ac01d00d8059740ae05600e805c02c,0x8590838081707f607d507c107ad0799077807570736071506f406d306b206910670064f062f060e05ed05cc05ac058b056a054905290515050104ee04db04c804b404a104810461044e043b0428041503f603d503b50394037403550335031602f802d802b7029702780258023a021901f801d701b6016d012400db009200490000))) else (if page < 12 then (if page < 11 then (0x37c1ae0c7d906b825fdc1b20d7df06c835f5418a095f206d03581a8092f3049ed824f5c127b60d7d5049f203501980c80628213f417a09dfd06082f7f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e704172099c105c82a7e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129ea0a5f505cdc8296f4173ea0b3b304ad98296ec16e0b3ad0548296cc1273609397049ca824eac13608bab047822e9c11e08797047821e9c11208793045c9821e2c10f26085fa07903afb039eb02580afd81ac057ec0d604bf606f035fb03681af781b40d79c08e027ee067013ef033809f7819c08fa40ce027,0x7ca07a8078607640742072006e406cf06ba06a50690067b0632061005ee05cc05aa0588056605440522050004de04bc049a047804560434041203c903b4039f038a03750360034b0336031402f202dd02c802b3029e027c025a0238021601f401df01ca01b501a0017f016b014a0129010800e700c600a500840063004200210000) else (0x2000ff07b039c1c20cf05f4001f00e106f03701a00c8049ff03e01c00930408107f018009304081fc0e3c50728337f81f00f0060024c103c50728327f01f00f00498204083c20b804c824c111fc0fc07c024c1020418003c41d80e806802bff01f00e004982040835009301450018008002080f8060020fd070827c13a093a0030010004101e00e005e020f1077839019e0939d03fc1f60eb01f00f007603200d5f02e016e0ae054024c06d550127c40dc06c03081780b005002080b4041b00b80500264127ea0e805802a414d46033015809004700371419a0c9b801e40e206e03401840a0030b002000c205e02e0140041e40df06a033c13e092b001840bc05c02c01400417e03f81e80ec06e02f00fb0416209e03800b805001eb802000e206c03401400616803801a40cc06402400a3c018008a04302100e0040de05f028013e09a04b54828013209604a0247841bc0dc06c0340183c50268127f41f20f5fb07582afbc1d60abfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0a7f7077839fa41ce0a7f7074839fbc1d20e7e50628297d41ca0c5ed0728317ac1cfce0e5fb06d832f7c1b609bdd06d826fec1ba0dbdf06b825fdc1be0d7,0xe360ddf0d7b0d320ce90cc60c7d0c5a0c110bd50b8c0b420af90ad70a800a4409e009a4093308dd08c50849080d07d107870764070006a90660060905b2055c050504ae0458040f03c6037d035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600e100cc00aa00880066004400220000)) else (if page < 13 then (0x49c04401200500180091b011004801400600243c04401200500180094103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040e046ed07001836d1ac41ac056db06c306b015ad415fc13801cb5057f04c0063961c0c1c8064e2c6ed0720193811b641b405adb46b106a0153581a1c19804cb005550490240024010afc555049004bab1cb41d406aafc08a043021001400600276907f03e00fc078ed20fc07c01f00f1dac1f0078ed073f07901cbab83c80e5c506703038a04e02071418004eed60fe03f76b07e01f3581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d41606d315feaa02181080060025c027c13a09904b02223804501e008003a01a002df00fe07d03d01e40b803c8003841820be05e02c0133dc0bb05802bc14c08ee606b032018e086f106782f815e0aa048c001f80e106f03681b00d40680333e41e40e106d0364125fa0f207083741ac092ff079037c1a809f0497f83c81be0d4067824b6016e0990498247f01da0e706602b39418a0bc05c024fb817c0b0057829811d0007c83d01ce0e106482e3f81f80be05e02ec12603a,0xd930d490cff0cb50c5e0c2c0bfa0bc80b960b640b320b000ace0a9c0a6a0a380a0609d409a20970092408f208c00867082807e907c40792076d074a0727070406df06ba06a2068a0672065a0642062a061205fa05e205ca05b2059a055b051204bb0464040d03c40388033f02ce0285023c01f301aa016e013200f600ad00560000) else (0xd5e09303501980c9c0c1f009303e81d40cd8d015c09304801040637c04001f40e605c01e741078024c0e1d041f009303c7c832416e0990498247341760a004e824e5804d01e00c005a02a01271416e037fd07083781b80d00608282d81200360087f83c81c20df06a024bc81c20df06a033c1250007e83e81e80cd06282f38a0bb01dff83b81ce0de06b82f8175e40e106f835013e092c004982040f2041fe060024c102079fd070833015809d049f1418009303281038a0e5060024c081fe0eb05f02ec15a093eac70307201e40d4069014fc03c01c00c00498206000f107703b01a00a9e2819409bc08d63e20e406a034419e0c50425a604e0072d30260031c80d40660314152091044c001f00e106e03501a00c80500263b41d60be05802bc14d820bd050813bb817c0b005782a811d5500140060026b1079de02c015a0aa0520233c41d80e807083401820b0b002000c205e02e012408a0208003c81d80e806102f01700b003801076b08083040f8078eac70303881bc0c802fbe02000fa0740360170079d58e06071037819009f2e03700f806002f011f5638183900f207103501a7ab1c0c1c807f037819009fd00e2e06f02780bfe81e80f207603881b00b003c01c75638183900de06402780bf3c17c09f04d026412c091a0030010004101e00dc04001fea06d03381980cbfe07c03dc1cc0d6fc07d83bc1bfc80d406603201680ac054011004af607202d01580a8012b4808802400a003001296022009002800c004a3808802400a003001256022009002800c004,0x11c41185113910ed10a31071103f0ff60fba0f630f400eea0ebb0e720e290dd20daf0d590d100cd40c980c4f0c120bd50b8c0b330aea0aa00a7d0a650a0f09ea09c5096f08fe08b50886083d080b07f307aa075406f00673063405e80591054504fb04a20449040a039b034202ec0288024c021001e10172012800de0094004a0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x2f808003e81e80d805cff07d03d81dc0de05f4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d606a0263e01c00d906b03501914a035016809804b0054a00d00300148098011c00dd06d035019809cfc06e83681a80cc04e7e03801ba0da06a03337817c09f04d025811da00b00488238118088ee05802bc1540a60477702f81600af055029a000f107703b01d00b08003c41dc0ec0740343f81c00df06d035813d2c03600c005a02a0064001c20de06e0360141d00d8068032418c088d805c026412c0940446802c01400910470222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8e0060028413c09c0484001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08ede05f028013e09a0477402e01600a90530293e01d20e60720320151e00e00688338198090fc07683a81c80cc0566602b013808d0450213c01da0ea0720330159b00c104e8264111b00b804c824c123fa0e104e824c123e40ef0748390157c20cf04f824c123d40ba05602ac115fa0fa07c83701830007e83e81d80dced610007d03d81dc0de03f714192085e283fc1ce0be05c02dc164096e2835415c09001700439c19e0be05b82c015e0aae820fc04981f2d3827812601eae04f024c12008fd62093eac70303e81b40cc02de80703d5e0e004981e40b4059bc02000f2074038819c06fe20cf05f02bc14c091,0x1176112c10e31099104f10050fbb0f720f290edf0e950e4c0e030dba0d710d280cdf0c960c4c0c020bb90b6f0b250adc0a930a4a0a0009b6096c092208d8088f084507fb07b10768071f06d6068d064405fb05b20569052d04f104b50479043d040103c50388032f030c02a8025e020801d601a401680150010400ec00a000490000) else (if page < 16 then (0x2c008003081700ae0500105f010007d03a016c07601db001f40c204f026810403f1c03d816c07802000e8052000ed070836019a0c50506803241820a9050024411dfe0cf05f027c1340960474001fa0f4078837019a0bc8700b803c010007802800d4803401600a00490230022f008003c81d80e805801c5f810007f03d01d80dc05ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240045e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d025003220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9701b807c03001780a801d1002800c0040011007002220050018008002200e0064600b003801000640280088c00e004001900b00500111002800c00400110060022000fd07a03ac1760ad8003f41e80f107582ee000f707883b01ce0b08003e41ec0f406482e3601820b704f82641110007e83d01b80cd056f082f813e09a04b023b0017e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e02601210007e83d01d80dc05e6702b813c090047821bc01620ae05602a0121d00b00548298148088f607703a01ce0c60536502a813408e046022e000f907b03d01d00b88003e41ec0f406c02e2000f907b03a01b00b8,0x1496143f13e81391133a12e3128d123711e01189113210db1084102d0fd60f7f0f280ed10e7a0e230dcc0d750d1e0cc70c700c190bc20b6b0b140abd0a660a0f09b80961090a08b3085c080507ae0757070006a90652060805be0574052a04e10497044e040503bc0372032802de0295024b020201b90170012700de0094004a0000) else (0x11803c818408201d00c8022000e106f03401920c104ccb809e03e01800bc054026ff07e83e41ec0ee05f02ee5004901c00c005202601247809e04101b807c034019bc02000f207603a01240717903b01b80d0067023009ae207a03701b00d604a0155e40ec05e02c015c08c016be81e80dc06c03581280557d03d01780b805b025006a3207602f01600ae04600b5840f406e03601ac09402ab081e80bc05c02d81280356103b01780b0057023005a3e07a02f01700b604a00d47c08c02600b0038010007be02000fa074030813405b7e03f81f40ec05e02080ee000f1072833c18a0b08003e41e80d806482a7c01800ac04980c405ff20f107703b01820a98003c41dc0e806802b7f012607c03501980c9f80cc0568274126091fc07c03c0180093040df00fe07d03c8170077e60be05b827c1320368c016008201d00c8023781820b704f826411d8209f04c8258128088c1050818003c01c00c4a80d403a01700ac0151a02d00e803c01b0055e80fc07c03d81a80b52603300d805c0270037e833413a093048d6828013a093048f0833415a09d049c001fa0fa07602e7f41f20e806c0307fc1fa0f906682efe41c209904982478419a09d04982470413a09904b0223f81ee0e606b02dba81740ae05602afa815c0ac055822be01ee0e606b02dbf81f80fb075036b6817409e04e026f5013809804a8213f01f00f50720352000f207603a01840bc05802800e00410007883b81d00d006002b81500900184001e40e106a033c19a0c104c824be81e80e206102f0134078020b002000c205e0278124040019b8033c100071036017c09e030bc02000f207402b80e002ffe0fd07883b81a00b0056c600c205701b8080032014,0x138d133612df1288123211db1184112d10d6107f10280fd10f7a0f230ecc0e750e1e0dc70d700d190cc20c780c2e0be50b9c0b520b090ac00a770a2d09e4099a0951090808bf0875082b07e10797075b071f06e306a6066a062e05f205b6057a053e050204c6048a044e041203d6039a031d029f022e01cc0168010400ad00570000))) else (if page < 19 then (if page < 18 then (0x220050018008002200e002c400a004f01800a4040011003f6a381d0018007f02080f00700300107c839c16e0b2057825806d1e02f013c07c02000f80580237e04001fc0e604f01f4a00d004901800a404c011e060e403901a80cc064d6205a02b01535881fc0c205f02a4001840bc05c02800c00400110070032f808003e81d009a04501e0037fc1f20f107703401920b08f016c09e03e01d808003e00eac036011007802e00a00300122004f018008002200c0047e83841bc0d806802836016e09f04e82675707140cbac41ae05a02a6b106a01fc0be054027eec06d03581a97e416c0ae01b00bb1b02d815c0360175fb05b00dafd82b805d8dc17403acbe0c8024689067013b4483300997e015802cdb60da02d65c06001031a02d806d8d015c02ed620d606a01580a97441580a801600a2fd02b015002c0146d907003680c005aff07e83e41b80bbe046af02d01580a97c04001f40f407902e00f2000fd07a03841b60bb8e00f004001d00d00640198d01ec0b8053024c06dd041fc09303f71427407a01f00f007603700d6af070024c0c1fc09e049810403d760b705782b412603abc02000f207602a81140710007e83841bc0d806783364c12004f00f803c00969c1900930245a7078024c0e1c20c90548264127c20c904c824c1237e0b4c0e1049804401a00bbe05b82bc15209301b4001e40e106f03501a00c905002741257c0b805902b81500a704b021806dc40608107fc1fa0f107703a01a00ad,0x10f6109f103b10230fbf0f690f050ebb0e640e180de60da70d2a0cc60c700c0c0baa0b530b0a0ace0aa90a770a2b09f909ba097b09560931090c08e708c2089d08780853082e080907e407a50766072706e806ac066d061605cc0575052904f704930461042503dc0385032e02e502b302810245020901b0016700e9007900560000) else (0x88014005a02000880380110007083781b00cd0628282f008003e81e40ce037014ff83e41ec0ee070833c17dfc0ae04f024008203f0086d82f81780bb05902a8075f20f207083501a00cd060827c124060fe056824c08203f00fd7f04e024c039abc23c0d404f024c12005402780f807602000f80640097004001c40dc06c0248114061b80c104e82641190007c83c81c20cf06682801240609601b008a03c01800b400bfc0ae049810407e01faa814e08803380dc050027812408a030010004400900070830417c0b80580276e815c09002080fc06e010c680f605f02e016409601b7f83b81cc0de06d83581a00cf066832009dc507c83cc0836004001840bc0580248080023ac40c205f02a013f5883c00e1fa0f907403841920b8dc05e0274134094048eb103501980c9d5cd63ac4047ac4027d58e0607d03881b40cde40e106e835819a092afc0900085f807883b01760aa01600a35883800c15500520110050026aa0538220084037017809e04d02280c004001100263406682ec05c02c01475638185c00fe07d03881900a004901875638181fc0e206f032554088013c09203001000740235500320110050027811abc127ac0cba1c50260123570714098048fa07602ec1600af0568268075bc0bb05b827c134099047554088014009a030010006402200e9400e00600290118022aa044009e04d0180080032011aa804d008803400df20e705f02ec16e09601b58010007f030815c0a002000cf40376808f9f1bb6300380100064026008eac70303e81b40cc04daa804f008803c0090006102f014009a03c010007402800caa8110028013c08a03001000440190006102f01600a0038010006402c014aa8110027813408a0300148080022004e806ed03f81bc0c804f88014009e030016808002200b,0x1494143d13e6138f133912e3128d121011c7119510e1107d10410fd00f790f300e890e320ddc0d830cf90cc90c650c260c010bb80b6f0b3d0b250b0d0af50aa90a600a3b09e209bd097e08d7088b080b07bf0759071a06f506b60684062105cb0558050e04a80469041303af038a0372032802dc029d022001ad013000b000640000)) else (if page < 20 then (0xaa81100278114060020008803fc81a80cf05f028013e09a0477d03a01c40dc06102680f00616104001f40f405c010007403528038812407002901200466c0b602080ec06e02600b5800fe07d030813c09a0209601b009a03c01680a40237c03f81f40e807103580f23809c030816c07601d00cd040f205501e00c8048019bc01e40e807103081240711e02f010406e01f00c803af007d03c81c40b004901c7c83c41600a90520223c419a0bb0568290123e20cf05d82bc14c0918c015c09202000c801eaa82b815809201700b3e41ae0bb05b827c06df20f107703841920b0fd07a03c41c209d049de00fa07903b01600832803c81940600290135e00fe07903401840af1c02e010403a01a00cf3f07f03c00fc070e820f006001c008174813809000e00432f03001200400085d204f024003c010ba4098048006002155413c09800f0062e9027813001e00c5d204f027003c01ccd05d82bc15a0a9f106482b4152099b4e0cc057013005d5541980c0026010357824c0b405602a5a705b02b006c02cfd07d03c41c20cdd5e0f004981c381808f7817c09f04982465c0ae03901b80c803e01b80c005e02d0090038009c507903c41c20dc06c03501a00a004955408802100a004f02280c00400110046002000dc04101f00c005e026010003bab1cb42f80ff07d82ec10007d03a00b6000fa07a03a01840b805802800f00410007903a01a00c205e02c01400700208003e41e40e106f034019a0a00496a033c1820be04f8258124091bf02000fe07603701ac07c03bd620d403f81ec0f207703201525c06e02080f805e02a008803b901a80cc02d01280480140069701b806e03001780a403e00e88013c092030014808002200e80030816009a03c00e8050023f40e8071030817809a03c0104400a002000e804401c00b0044780bc03b010007c02c00e,0x151c14b6145313f1138d133612df1288123111da1183112c10d5107e10270fde0f950f4c0f020eb60e6d0e240ddb0d910d470cfd0cb30c740c350bf60bb70b780b390afa0abb0a7c0a400a0409c509860947090808cc089a0882084607a1072306a3062605a6052904ac043b03d80374030e02aa024801e40180011d00bb00570000) else (0x357824c0be054027807f1a02f815e0a904980db58197438a055d5e57e0e2847812605e01f00dc04001f00e803a000fd07083781920c104902462005002080c00520190088032000fd07c83b01d00d40648304125c5060014401f97c38a065cbe1c503881840a31802c00e004001900a001f5881e40b405900cc001fa0fa076038419bdac2000fa07602ec0f2075f9078830417c0bc05c0280123ac429c0ce03701900bc054028013c09200ed620ff07c83c41c80d4060827fc81d00d006102f0140082019d706482e016e0a004c825357071400bac0cba1c506ae5c05f02e413403a01700b358817c0a804f00fc600b00490208074032011d6216004001840a804f024811404001dcbe0c5026012008bd58e0617004001f40e2064028013c092030ce04001b80c205e027812408a030010004401df80f9078030412407102080c0041a2438a0ce06602000fa07103080c0041f40c105f02ec16e0aa020c001f20f6077839c17c0b805b80dbb81cc0de06b034019e0ca064013a5806c01e00c005a0290065fc10007103701840bc04d02280c00416004001840bc0550228082fe08003881b80c205e0248114060020c680b6057010407fac42c008003f81f40c2054028012408a020e283c81dc0cd05f02dc1600af049023b1a02d815c0a8013ca008a03801800a404c005f707382f81600af0477f02d815c09e02080ff1b02d815c07f02080ff6c1820be05b827c13208edb06082f81780bb05902a8083fc0ba057027808203fbe02000fa074038817009a0418003c81c20d806a033c1920a00496f036c17c0bb05b028013e0980437141f20f206a02f81780bb05b82b815809f0490228075fc0ae04f026008203f00c75638183981c8066032702357858010006102f014009a02000cf5638185c01c807d03c81c40dc0500185e025008003c81d80e203801800a404dac42c007f03e81840a80490100047dc1c00d405f028013e096049023a000f206102f01400920290100066000f207603701a00ce058023009a000f207403081780b805701b8082aa044009e04901800b4040011b001fc0fa061028013c09a020,0x184617fa17ae177c16e2167e161a15a915791554151514be147f143513dc137912ec1286122411ce11a91177111e10df108810080fc90f3c0ea50e350db50d5f0cee0c7e0c270ba90b520ad40a950a08098a094b08f408ab0862081607c0075d071406b0063f05cf051d04c7047b03fb037b02fd028a021a01aa013a00ca00640000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0xfe07e02f817809301d7141f20f605f02dc12797c38a085cbe1c5072fd02f81760aa04d00eb58858010007903881840bc054028013404197c38a0d5df05b02b808203fd6216004001f40c205e02a0140092020bf20fe05b02b808203feac72d0be03fc1f60bb04001f40b804dc6c5f905b02b808203fba05b02b808203fd120f0072038019c08003e81900a804901800831b02d815c04101f807e000ff07e03ec1c20de06c035019e0cc064df010007d03d01e409a04501e6b10b002000f206102a013c092020d6208003c81c40c806102a013c09203001076b07e03c018209203881b80b805002681040600208003e81e80f206102e014009203c0107f02e816c0ae02080fe000fa07903b01840bc05c02480e00417804001f40f206802c00e2fc15e09302080c78a0f80660320126078e2833019009804980631a02b8158041018db02b012609002080d8063fc0b604981e40ee06a0327141e00e504981c3c015c09302080c4053e00ac0498240082031ae0498240082031014df82dc126041018f141a20cf04982440e1e20e4068032018a0b005682a01260910475702b012609002080c7c01980c8057024c082031ac04e024c08203dff07c83c419e0c505802a4127e00ae0498240082031d5e5d008f027813809302f015009e03e01000138a0e5070024c0c17402580930360114078030016809000d7409301d6af04981840be054027e5d0e2858012608003081780a002000e8046fc16982200e1049814006002000c804401dabc2fc0e404982000fe07903901b80c805e02a00fac008003c81840bc0490208047f41f20ad054824e000c205e02680f003a019008d7e097024c0dc04f01f00c005e0260026782f814009f049d7e088024c0a0045018008003e0110064001fa0f4078834419a0c505e4001fa0f107703901a00c5058024fab1c0c2f80e404001fc0fa07403901980c804d01e5f010007d03c81b00b8041fe07c02f81700b704980dabf024c09e01f007801358197438a061028813e3805c010007403400c,0x173816ef16a51680165b161215851560152414a4145813d8138c135012b6126a11df117b1108107b0fd40f570f0e0e910e3a0dfe0db40d6a0d2b0cd50c7f0c420bf90bb00b670b2b0ae10a570a0e09b8097c091908d0083607f907790757070b067e05f1054a04e604aa044703c7038b030b02a70236018f013800e20096004a0000) else (0x5c010007903881b80a0030014df805602a0082031e106e02f013a09a04ccb80dc03e01800bc05201f003c001840bc04901c0064028011f807083781b60d406803341900c104c58010006102e016009e020be02000fa074036013403b8d015c0a802080c6000fa079026810405a02000e8052000f107703b01920c50584001f40f407903b01b00d003c01c5f010007d032817008a03cf907883b01a00c906082c2f013605b02000fa07903380f80700370195f82f008003f81f40f207203701900bc05401f00e00440128003e81e40d806b02d814009a0410065e010007d03c81a00ae038be02000fa079036016c083ab838a0510278046800c002080f807803701800835707140c2051027f6b076037018207c03c5e025008003c81d80ce030014809bfc1d60be057824c075e20ee07583a01a00ad054fc03901c20cf066832018a0c004982040f35f812604f008803c009e00ac054024c082031fd07582f817809301d4d816c07601f00ec0700370135b027812604101f80eff01f00c505e02e0148093fd078833c18a0b00498206000e106f03701920c50504981fc08002fd5c1c502ae5d0e2824c0fe05f027c9824009e02f008003c0093605b01d807c037013005b8a0cf04982440fe05f027d7e049813c05e00f0027f03e01cc0b805b82b815009301b4001f20f10678314160093d6065d0e281972e87142e009304001c40dc04f01800a758197438a071028813f8a0cf06682c015a0a8049824411d8009303f810005fd58e0663407c839015009303200bc04ffa0fa055024c075fa0f9078030012607101880bf58197438a05102780472e95f838a110049814006002000e804401dac0cba1c50b80440100071037014005e02000e804401dab838a0e5fd06e0274126091fd07c03c01800930400103ab1c0c2e00e404001e40e206e0278134061d58e0617007202000f20710370134060011fa05f02f012603a8f8384180093020008003e01d00c802758197438a005d6065d0e2817807c03b01b807c03a019,0x171716b31674162b15c7156414e71490143913fa138a133312c3126c1216118b10cc104f0ff80fa10f620efe0ebf0e730e020db90d630cd90c8d0c440bfb0b970b4e0af80aa20a4b0a1c09f709ab095508fe08a7085b07eb0794076206e20696062505e90569052d04ca047e03f1033d031802dc028601f9016c013000b200800000)) else (if page < 24 then (0x8003fc1f20f207703901bc0d405f024bc81dc0e406f03501a00cf064824811c04ef206f035019e0be05d828013e0920470213c81c80cf06082f815e0a90490213c81a80cf05f02dc14009f0490213c81dc0e406f035019e0c9049024410804ec680b604f010407fc5079033c19a0be05b82c015e092cf06482c015a0a00490244109e40e406782f81760b00578248109e40e406f034019e0cd05f02c015e092042013bc81c80cf06082f81600af0568248109fa0f2076839815b55415c0a804900b805155415809e016007b401920b005682801240910474001f20f2078834019e0ad048dd00480042e8030414209200f0062aa82a013c028011007aaa827813801e00e5d004c0062aa82b813002e00c55507f02600fc018aaa0fe07001f80c174013c01eba009c00e7f03f01f20c0008dd008f02780ae04f01f00880400190074001e40f1074035019e0c50580213f01e40dd06a033c1980be050027c1240848003e41e40f107703901a00cd0586f035c17c0bb050027c11c084ff07903bc1c80aff207883bc1c80afeac72d07b03c81dc0ea074039018c0a6f207203781a00cf065031815e09204279035019e0be050027c13a09204279035019e0c105f027c13a09204267827c12408f0424001fe0e406a033c17c0b70497f83e41dc0e406f03501820be0497903b41cc0cd056f903c41de0e4067e7824812208f0425d02d3808ae916a4045748b4e09e011007bfc1e40f10778393fc1e40ef072033fc81de0e406782bf3c15e0920478212000f907883a01b00d005c02c2481140860427903a81cc0e4de05f02ec16e0a004f8238109c507b03d01c80c105f02ec1700b705782b0128084fe07e036817c0bc05d82c813408b01d7141fc0f806b02f81760b805b827c10f0007c83d01e20d805c02a79f83e01e40f003c01c35881ce000fd07c83d81b00b888013c09a030010007402200e,0x15941516148c1402139213221298125911e811851115107e10010fc50f790f3a0ed70e730e4e0e020db60d770d520d130cd40c950c700c4b0c0f0b8f0b1e0a940a2309c00984094808c8084b07db076b072f06cb065b061f05e305a70582055d051e04e204a6046a042e03ca039b036c0309026401e70169011200c600ae00640000) else (0xe283f81f80f0072030012607102f012008203801800b404001ff9078838419e0c5058024f6019a0a004e82641271e02f00dc05e02000f806401d6007c033012608003081780a00450100066f81780aa04980ea000fa07903881b80ce0570278134071f80cf05782b413a093048f563819ac0cba1c50b80390100071037013c06002dff067827c13a093048ff833c14009f0498246a413a0990498247901c20cf05802a413a093048823b8a0e0049817c09e01fafc09303701780a003e01800bc04c02000f804401c004fd06682b413a093fe060024c10007e037019009e04101f00dc06002f0027f02d812604101f80bef808003e81e809a02d00ef5631a05fc1f20e4067830017c0b8057824c12208003f81b80c805e027812408003feac72d05f02ec15e09a03f81f40f603afc07c03901c20cc064830012608103cf4131a07141fe0fb07b83781800ae04981e408003f01bf4131a07141fe0de06002f815c09f04e026012607d03c81000718d01fe0fb07c83dc1c809301f80bfa087141fe0ee070833c18009301880bc023c08d86093030817c09f97438a16004982000f2061028013c04197438a11004e0260126050018008002200eb0050024810406002d0100074032011fa0790388184092038010007757824c0e75008003c812407003001480800336104001e40b004901c00c0052008c204d02080a404001d00c8046f81780ae056024c0757c0bc05782b412603a8003f41e80eb06582f3e41c20c105f02e016009df907883b81d80e806082be5806b02680f006002d0120046e805001800a104f824408203e01b80c3d817c0b7053025806dac0cba1c5072c001fe0fd07d03c81e20e406a02f816e092cbe1c502ac700b8041010007402800cd006783301600a004c824411c08a042013009140060018408203e01d80e00610107c83c41800119d02e807c03c01d80c801a00bd620f803081680b2054cbe1c50660323c41dc0ec07403901a80cf06282c0109d58e0617c04001f40f407403881980790007f83f41e40ee07203781a80be04976b07e030412407103701840a004d02080c0041d58e0606f032013c05f7d04001f40f207103701b009204501c4001f40f207603881b80d004f02680e358197438a16004001840bc058027808358840418207e0387e838417809d04d02674484001c80cf05801f00e004c,0x1ad81a0c19b6196d1909187e184217c5176f16c8167f163615fa158a1540148c1450139f135612ff11f0117010f3103f0f710efe0e710e250da50d180c9c0c3a0c150ba50b340ad20a890a4009f609a0094a08e60866081d07eb0760073b06e4064d05e905ac054804fc04ca044d03cd034f02b5026901eb016e00ee00af00660000))) else (if page < 27 then (if page < 26 then (0x460070037014808003e019002e002000fe076037017808203e0180082e8955438a0ec05f02ec16e0a804b024812008a044012005c02c00c4b00e204d01e00b4052011bc02000f2076032811407197c38a05a02b4001e40e106e035019e0cd0640280130092fb07b83c81de0e4aaa0fc06001f0081fa0f907b03a0183e40ee07202f816e0b0057824811c084c005b02b8138086042013c080037010007c034019e283d81700b7059029812df00f2078833415a0a904881e4082031017f0307801c3f41e20ee0740340161ac40f206a03481275883581a807902c8127fc1fa0f106e0334177ac42c00f804001840bc05a02800838a04d002eb108003fc1e20e707203581a80c905f02c006c010d6214e06701b80c805e02a014009e04d0077141e00e006883381210007e83d01e40df06b0350178092e0607203501980c910028013406002d010004401d0007f03e41e80e807302e016d7402000c105f02e016009200f00731b04b01e20c105881f409a03c01800b80497442580f106082c40fa04d01e00c005c00ce406a033c18a0b005482801240910427d837c1ac0d404979035019e0be050027c132084ff07883b81c20cf06282c0152093e2824c09dc50a082d80f205702080f807603700cf5638187142e008003f81c40d004d0184001fa0f407582b012603a8003f41f40eb0708337811b0c12605f027807f6197402820fe05d024c09e03e01e00ec04001f00d0012740ba01f00f007602300d7f82dc127abcba011e04e024c0a804f01f008003e0048e015408a03b010007c03b8009d04981035707142200fd070827412604f018008001dc08d8657e08f024c0bc04f01f00ec04001f0027141e0093030814409ffe0fd078833c18a0b0049ff83f41f00e006002c0126040ff07e82f812603ae2824c120061028813ff41f40be04980eb2e871418009304001e40c204101e00e00600208003c41dc0cf06282c0152093b802000f2071027812406002fc004982000c205102080f806002000fed92e804781f009303c01780ba04f01f008003e004ba00f8060024c100071030810407c030010007ff815c09302080fc07774018009d04982440e2061e046c30a0824c100061028013c09a045018008002200e,0x19771913189617bb1764170d16db1650161415d51599151c1478142113971372132912ea129e125511e211bf1118108b10410fd00f910f2d0ec90e560dc90d3c0cbf0c830c200bb00b8d0b0f0a8f0a3809ee09a208ee0897087507e80791076206d5063b05f1059b053804fc04b2047603dc03780314029701f00156010d00b40000) else (0x3f81e00e0060024c0e206002080f8060020e406782f816c0a9049824406c02e0166ae067824c0e2041018fe027012604101efc838413209304470833c17c0af04f824f8a0fd07c82f816e09301d65d2e8071423c09c04980f804001fcba11e04e026012604101f00ec06e02000ff8038419e09f0498240082031f9078833c126041e283fc1f20f1070833c1800af0498243fc1f80f9072038419e0cc062824e5c06702780f806002f014803ba0030012608003f81840bc04101f00c0041c507f038012605feac70335817e438a12e05b02b80e404f01f00c005e02d00900380090007e83e41d60e106682f2000f1074039019e0c5056824fe41e20e906a033018a084c6814109702d815c0900450218108050027811407c03801800a4041b0c1fc09302f813c03f974afc1c504980f806002000f807402200e0027e83c41dc0e4070834018a0b0049ff03e019e0c5058024c102041e285f81fc0f8066024c10005e02780f800b8d01f20e7057824c06db0838a0d4e283d816e0a9053024fe81760aa04e824fe81dc0ec075833c19a0aae285f01f80f8057024c10006c03300ec05dfe0f907b03b81c20cf05deaf07e038012605d00eff83dc1e20ed07203841bc0d0066832018a093d5e6340e284b82500b605702a0126038018007fc419e0be05b02bc12609101d4001fe0fd07903901a80cf05f024b58071415c09c030817409002e8003f41f20f4078039c1c80d806403072f87140d4066b002000f2071030816c0b005001073f07f03e01e407e03c5e010007903b01d00c203800cdfa2e882b01500258e013407602000f8074029fe0f9060813a000ff07e83e41e40e406a033418a0be05e02e0125fe0fd07c83c81de0e40660324183dc0ed075839817c0b605802bc1510007c83c81e20d4067832418a0b00427141f80f906082f81760b605781040600208003f41f20eb06e0306000ff07e83e41e40df06a02f01700928003f41e80f206f83641a80bc0494001fe0f907a037c1ae0b8ff07e83e41e40e807203581a80c906082a01300920424001fe0f907903c419a0b0048cb807c030017808c01dc0c38a10006f03241820be04901f80f00708003c81e20ec072033c1920c505863409402a00d004101b80bc049bc0be050027c134087880140092041014808002200e,0x1a3a19b0193318e718ab186f182617cf175c16cf166c163015b2154214de14511414133912e2127e1228114d110110670ff70f940f090ebd0e980e4e0e120dbc0d310cdb0c8f0bf80b5e0afb0a8a0a2409a60974090308b70853081407bd078e06e906790609058b050004b6043803c7037002bf025b02110184011300ad00640000)) else (if page < 28 then (0x72824c0abca0ae050024c1234107282a412605e01f00bc03e019007498087fc1f80f807883901c20d006482b01279a0a804981c4080031ff07883901c20c8057824c12340093048810003d5c0a004f826412606002080c0038011bc02000f206502c0114071c4049e0824f8a0f00498144023c507f024c0de02fb604981a80cc036b802000e206b0278134061c505b0270130093048017807601f0084001e20ee07083141600a9049f142000fe07e03c41d00d906703241600ae0567f83f41dc0eb06783341552e03700f805e02a014803b5784d816c09303c819007c03b01b80bc056026d5e65d2e807141c809c04982000fe07902f015007c02000ffc83c81e20ee072034019a0c10585d00e2847812605e02a00f807602000f806401dc508f038012604101b807c03200ed5e0fc07803801260818003e81e80f206102f014009a04501e0083fc1f20f2078839019a0c1054f141c00930480147c012607903501a408a0298003fc1fa0f807703781a00cf066031816c0930474001fe0fa07c03781ac0be05b47c0ce05e02c015c09e03700ff4008f01c80bc05401f00dc04001f00e804801c004cf057824c03dc508003c41c80cf05b02bc1580a80498247fc1e20e4070833c18a0af056824f8183f81f00c004982000bc04101f00e006e03001065d0e285801f00930400184041dc0d006782f816e0af054024c11c041018f141dc0e506802c0126070be05782b412603ae285f81fc0f807002d812608003000fb0010005002080f8060020008803801197419e0af054824c08203e01b808003e019bf00be057824c08203da082d812607902080f807603801b808003e01900a6782a4126061020df810007f03d01ac0bc04f01f7141f00bb05b82a413e093a0033c16e0a9049810406c020bf050019e09804981e40bc04101e80800319e0a904981e008340067824c0f004101e00c0041f009303c018008203d00857e0a0824c0dc05e01f00c005e02000f806401c004fd07c038413209303c010407b800800280104078038018008002200e00467824c082039f9067824c083c08d5c0c004982000c205002080f807803800ef4038b95f825c093032013c07c03701800bc009fe0cf049810407e03d,0x1957193518f9187b186617e917a0173d17011684162d1617160215c51588154c14f514771413137b132512ce12341173110310690ff80fac0f220ebf0e820e2c0d870d230cbf0c180be90b5e0aee0a4709e10957090008c4084607c9073c06f0064b060f05ab055404f00465042903c5036f02c8026501db01ac017d00e300490000) else (0x1c0cd5e6340e283941800b6057027812609102f015009e04101f00c005e01fe5057024c12004d00f802f94126005,0x16d007800220000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1795 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9120 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x8000000000000000000008000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000200000000100404000400a000000000000401080024001800080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9121 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9121 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9121 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9121 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9121 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9121 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9121 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9121 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9121 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9121 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9121 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9121 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9121 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9121 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9121 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9121 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9121 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9121 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9121 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9121 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9121 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9121 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9121 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9121 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9121 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9121 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9121 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9121 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 3, refAt (1792+i.val)<9121 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1795) : refAt i<9121 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9121, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1795) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9121, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1795
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8251801360076004d86d5801361182004d825d81f5a00970de90025c37ac009706470025c0efc00970a590025c28b4009709ab0025c0e040e01002986f5800a61bd200298323800a615720029806e800a601b600298005800a60ae6002985cd800a60ad6002986a4800a61972002986aa800a61bf2002985d2800a6112200298259800a6096a0029825c800a608060029813f800a60fb6002984f5800a6074e002986e7800a619c20afe8006c37a4001b0deb0006c191c001b0d870006c1bb4001b0ca90006c18bc001b062b0006c002c001b05730006c2aec001b0a870006c152c001b05e70006c2dbc001b008f0006c0244001b0b9b0006c2f74001b0ab90006c08bc1b5d000b86fc8002e1bd2000b86f58002e0c8e000b865c8002e0e16000b82908002e0a3e000b828d8002e0da6000b85888002e0bee000b86148002e0be6000b86c38002e1b12000b84958002e0c66000b85668002e1352000b83178002e0db6000b83158002e174a000b83138002e1bfe000b87008002e0016000d86dc8003614fe000d8542800360096000d801480036159e000d86d18003601a2000d806d800360f86000d8006801360ca6004d801080136004e004d8565801361176004d82a68013619520a868025c37a400970deb0025c191c0097000b0025c36e40097037f0025c2c440097092b0025c1c1c0097070b0025c30a4009706330025c1b4c00970bf30025c02dc00970ca90451400a61bd60029865c800a6162200298495800a6135200298385800a6185200298319800a60c5e00298315800a6174a00298313800a61c02002986f4800a60c8e00298005800a61b7200298542800a61bfe0029853f800a60da6002982fb800a61b0e002982f9800a6159a0029836d800a60782002982ca800a60b26002986fc800a60a6600298290800a60a3e00298296800a60a36002982f2800a601b600298653800a60f8600298006800a60ca600298010800a60052004b80138012e1596004b84d88012e1176004b82a68012e11c6004b82a38012e0ac20aa48006c37ac001b0b110006c37fc001b0cb90006c37a4001b06470006c002c001b0db90006c29fc001b0df90006c24ac001b09a90006c1c2c001b0c290006c18cc001b062f0006c18ac001b0ba50006c189c001b0e010006c2a14001b07c30006c1f04001b0ca70006c0dfc001b05f30006c17dc001b03c10006c00f4001b003b0006c26c4001b0aa50006c2f1c001b002b0006c1584001b0acb0006c22ec001b054d03034002e1c02000b86f58002e1622000b84958002e1352000b83858002e1852000b83198002e0c5e000b83158002e174a000b83138002e1bd2000b83698002e0bee000b83238002e1b0e000b82f98002e159a000b836d8002e0ae6000b86208002e0c92000b81e08002e0b22000b81d18002e1bf2000b865c8002e0a42000b828f8002e0a36000b845c8002e181a000b85968002e001a000b80598002e0bca000b84cf8002e01c2000b80e48002e0096000b83db8002e0ca6000b81c28002e00ce000b802e8002e00c6000b800580136199a004d855280136191a004d802680c86127a0ac28059c1c2c01670deb0059c30a4016706330059c18bc0167062b0059c37a4016706d30059c191c016706fb0059c2dbc016708570059c367c01670bcd0059c1c8c1551004b83858012e1bd6004b86148012e0c66004b86f48012e0c8e004b83698012e1b0e004b82c68012e0ade004b81c08012e009600b38029802ce0bce00b3845d802ce195200b383478351a001b070b0006c37ac001b0c290006c18cc001b08b90006c2c44001b092b0006c1c1c001b0de90006c1b4c001b0a350006c02d4001b0ca904514002e1bd6000b82f98002e0bee000b82148002e1972000b83858002e1852000b83198002e1172000b85888002e1256000b84d48002e0c5e000b83158002e174a000b83138002e1c02000b85968002e1bd2000b83698002e0c8e000b86c38002e159a000b836d8002e0e0e000b86c48002e1bf2000b80068002e17ba000b837d8002e0276000b8005802ce0f6600b3806a802ce0bca00b382f0802ce016a00b386c08228a001b070b0006c37ac001b0c290006c18cc001b062f0006c18ac001b05f30006c17dc001b04290006c02cc001b0bcd0006c37fc001b0b110006c24ac001b09a90006c2e94001b0de90006c1b4c001b06470006c361c001b0acd0006c1b6c001b0df90006c32e4001b0dfd0006c1c8c001b02430006c0924001b0aa90006c0fc4001b06c10006c2a8c001b01370006c1364001b04b10006c0034121500b386f5802ce197200b38385802ce185200b38319802ce117200b38588802ce125600b384d4802ce0c5e00b38315802ce174a00b38313802ce1c0200b38596802ce074600b382b9802ce188200b38324802ce181a00b386ff802ce1bd200b38369802ce0bee00b38323802ce1b0e00b382f9802ce159a00b3836d802ce0b1a00b386fc802ce0ade00b38299802ce0a5e00b3805980c8614fe0321870180c8606420ab3834782ace10ae0ab382f282ace133e0ab3870282ace1b1e0ab381c082ace19ce0ab382a682b2a10af0dfd042bc37ac10af0b11042bc37fc10af0cb9042bc29fc10af0de9042bc1b4c10af070b042bc30a410af0633042bc22e410af00b3042bc24ac10af09a9042bc18bc10af062b042bc2e9410af0627042bc380410af0b2d042bc17dc10af0647042bc361c10af05f3042bc2b3410af06db042bc362410af0df9042bc0f0410af038b042bc2acc10af0b6f042bc215c1af30d9f06bcc2aa41af3025b06bcc095c1af3036306bcc1b041af30d7906d6c37ec0bc10321838580c861bd60321861480c860c660321845c80c860be6032182fb80c861bd20321836980c860c8e0321865480c861c0a032181c580c8601020321855980c86157203218190836b21c0b0deb0702c2c441c0b0dff0702c32e41c0b0a7f0702c37a41c0b06d30702c1c2c1c0b0c290702c18cc1c0b08b90702c02cc1c0b037f0702c38141255) (ReplayFast.packedGroup 3 0x4b85d28012e1b8a004b82478012e1116004b83138194a005300dd0014c002c00530de90014c37ac005306470014c15cc00530b9b0014c18ac00530cb90014c0f04005305210014c146c0053056b0014c2ae40053022f0014c012c005300290026c2a14009b06270026c2e94009b08910026c12cc009b04b50026c247c009b027f0026c185c009b07db0026c21dc009b036d0026c0e9c009b08930026c1d3c009b07630026c3054009b05cf0026c08ac009b026f0397400a601ba00298025800a601be0029806d800a60ad6002986f5800a61a920029865c800a61aaa00298315800a61bf200298290800a60a3e0029828d800a60f82002983e1800a6004200298014801360c4e004d832980136095a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51f0026c146c009b0a850026c1f04009b07c30026c0084009b06530026c00ec009b00310026c36ac009b0aff0026c2f2c009b0833036b4012e01ba004b806d8012e01aa004b83158012e1bf2004b86f58012e1972004b81df8012e0a42004b828f8012e0a36004b85ee8012e0032004b847a8012e0006004b80108012e123e004b83da8012e11be) (ReplayFast.packedGroup 0 0x26c15ac009b0deb0026c3524009b0cb90026c3554009b0df90026c1484009b))))
def a0 : List (Nat × Nat) := [(5,0x1ca093), (6,0x63405b824c082031), (20,0x5f80a083f81f00be05e02bc12609103800f807803801800a403e019), (37,0x17e0282093048017807c03801800a403e019), (38,0xba057e08f03f81c20be05e02bc12609101f007c032004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2190014c0124005303ef0014c15ac00530d490014c35540053037f0014c0f04005305d90014c146c005307c90014c1714005303bd0014c0edc005301f90014c33bc005305b30014c012c00530bdd0014c08bc005300290026c26cc009b05690026c1bcc009b03eb0026c12c4009b0d250026c2a94009b089b06594012e1bd2004b845e8012e0c6e004b831d8012e1256004b83838012e1bd6004b865c8012e0e16004b85818012e150a004b86518012e07de004b86fc8012e0c8e004b81e08012e1aa6004b81c58012e1652004b84e48012e0126004b80468012e0bce004b854c8102a005305730014c002c00530b930014c37a400530deb0014c191c005305710014c15bc0053051f0014c173c005302c90014c32c4005302e50014c1864005307590170400860ad6002186f5800861a920021865c800861952002186aa800860dda00218317800860c56002186fc800861bd200218323800860ade00218299800860a5e002186c380086001a00218010800a6150e00298025800a601b600298014801361172004d813480136053a004d867380136154a004d81d9801360d1e004d81d280136009a00b3837a802ce080600b38383802ce174a00b38495802ce0c4e00b3852c8327a009b0aa50026c0874009b01e70026c37a4009b0deb0026c191c009b0d890026c361c009b056b0026c3524009b0cb90026c3554009b03bf0026c1b6c009b0cf70026c02cc009b0d4d0026c173c009900b380f3802ce1bd200b3836d802ce1bd600b38323802ce1b1200b381df802ce19ee00b38552802ce09a600b3810e802ce031e00b3806d802ce01aa00b382b5802ce1a9200b3865c802ce1aaa00b386fc802ce195a00b38019802ce007e00b385e5802ce016600d384518034e080a00d383838034e174a00d383138327a0167000b0059c37e401670de90059c37ac016706470059c15ac01670d490059c32e4016705710059c15bc016708d30059c15cc016708f30059c33f4016708590059c1924016701bb0059c04a40167012d0059c240c016707110059c1a74016706ff0059c1f0c0167065f0059c3284016706690059c19b4016704e503f0401361bd6004d865c801360782004d81df8013614b2004d8074801360dfe004d821680136037609928014c0874005300e10014c036c00530de90014c37ac005306470014c361c0053056b0014c352400530cb90014c32a400530d550014c37e4005303c10014c0efc005305210014c147c0053051b0014c007400530de50014c00a4009b0d0b0026c1f8c009b07c10026c1f0c009b07b70026c179c009b0ba50026c0e04009b049f0026c12b4009b0d950026c351c009b06270026c1b6c009b03b30026c194c009b0d4d0026c33f4009b00e90026c173c0859004b86f48012e1bd6004b83238012e1b12004b86c38012e0dda004b86548012e0016004b86fc8012e0782004b828d8012e0ad6004b82f28012e1b32004b80698012e077a004b836d8012e0bea004b86a78012e0bda004b826b8012e09b2004b81f98012e081a004b86308012e1ab6004b813a8012e0ad2004b818482caa0043000d0010c37a400430deb0010c191c00430d890010c361c00430ca90010c18bc0043062b0010c37e4004305430010c152c004305e70010c0084009708b90025c00a4009705e50025c034c009706db0025c17d4009705ed0025c17ec009704d90025c275407e5002986f5800a61bca0029865c800a6003a002986f4800a60c8e002986c3800a60ad6002986a4800a61aaa002986fc800a60782002981df800a60a420029828f800a60a360029806d800a601c20029810e800a60f8200298685800a616f2002986eb800a61aca002985d2800a6095a00298313800a60ca60029852c800a601da00298495800a60dfe00298383800a60a260029837a800a611460029836d836720043054b0010c179c0043062b0010c153400430bd50010c14fc00430de90010c37ac004306470010c362400430d870010c15ac00430d490010c32e400430ca90010c35540043000b0010c37e4004303c10010c0efc004300290010c0a7400430aa50010c134c004300d30010c036c0043021d0010c012c0043004d0010c008401670a590059c03ac016700ed0059c24ac01670c410059c26ac01670dcf0059c1c1c0167027f0059c04b4016706f50059c228c01670d4f054e400861bd6002186f4800860c8e0021855c8008604060021806e8008601b600218552800860016002182b9800861736002182b5800861a920021865c800861aaa002186fc800860ae2002182b78008611a600218296800860a62002186568008600660021801d800861796002184a680086073a002180598008604fe00218010808ae0c4e022b85d2808ae0966022b825a808ae080a022b848a808ae0806022b83ed808ae108e022b81d3808ae19c207108010c37e400430deb0010c32e4004305210010c147c0043051b0010c2a14004306530010c00840f8500b386fc802ce0ad600b386f5802ce1a9200b3865c802ce112200b38671802ce0c4e0c9e8026c37a4009b0deb0026c191c009b0d890026c37e4009b0aa50026c134c009b00d30026c0874009b00dd0026c361c009b056b0026c3524009b0cb90026c3554009b062b0026c002c009b03c10026c146c009b03af0026c02cc009b05f50026c32b4009b0c870026c00cc009b0d7f0026c2f2c009b08250026c095c009b07270026c15a4009b08310026c0e44009b0c7f0460400a61bd2002986f5800a60c8e002986c4800a61b0e002982b5800a61a920029865c800a61aaa00298315800a61bf2002981df800a61b4600298069800a601b60029806e800a6043a00298025800a60052004d81d7801360bea004d8643801361afe004d805980136009a022b8313808ae174a022b8259808ae096a022b827b808ae0806022b86e181f6a01670de90059c0ebc016705f50059c37ac01670cb90059c0f04016703bf0059c1234016700e90059c124c01670d4d0059c1f54016705cf0059c067c0855) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x56b0010c37ac00430d490010c32e400430de90010c1c2c00430ca90010c3554004300210014c22f400530ca30014c109c005306370014c29ec0053063b0014c00a4009304230024c1b641ba500298010800a61bd200298654800a6084e0029859c800a6081e002986f5800a60dda00298317800a60c56002982a7800a60052004981d98012615fa0049813482292005305730014c002c00530deb0014c1bb40053052f0014c14cc00530de90014c32a4005304270014c2ce40053040f0014c23dc00530b930014c1b5400530cb90014c1084005306490014c22f4005306370014c18ec0053092b0014c1a74005306470014c2e6c005303ff0014c2e94005306270014c37e400530ca30014c35c40053) (ReplayFast.packedGroup 2 0x24c15cc0093000b0024c37a400930deb0024c191c00930b9d0024c1b54009308bd0024c18dc0093063b0024c24ac009306630024c1084009306490024c2a940093029f0024c36ac00930c970024c1df40093040b0024c10940093051904ce400a609aa002980fb822820043062f0010c18ac0043000b0010c37e40043))))
def a1 : List (Nat × Nat) := [(16,0x63405b824c07c01f), (20,0x1c509d01ac0b603e01d80dc03a01a), (36,0x2f80ff07b037815e09304001e408003a), (37,0x57e08003f41f209302000f803e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1698457805a61052076a804ec0ef4013b0de9004ec0ffc013b0ba5004ec189c013b0deb004ec191c013b03c1004ec1764013b0521004ec147c013b051b004ec2ce4013b0227004ec0894013b040f004ec16f4013b0cef004ec2ca4013b004b004ec09fc17b9005186f4801460baa0051839481d0a008f0de90023c22f4008f06370023c18ec008f092b0023c1c1c008f0deb0023c32e4008f070b0023c2c0c008f0a850023c0114008f0ca30023c0fbc008f000b0023c37e4008f06470023c0f04008f063d0023c18e4008f05730023c008c008f03eb0023c209c008f0d770023c2714008f036d0023c2c5c008f0d530023c012c008f097f0023c0e2c008f0bc90023c102c008f0b290023c2e74008f0d670023c3134008f09c90023c37d4008f09b902074008e008e002386f48008e1946002381f78008e1bf2002380118014609620051826680146160a07ae8024c37ac00930cb90024c1c2c00930de90024c22f400930b030024c0ffc00930ba50024c189c00930a850024c18dc0093063b0024c24ac00930df90024c328c00930d710024c060c009300a30024c01e400930a7b0024c29fc009305730024c1084009306490024c1b54009303ef0024c0dfc0093000b0024c191c009305210024c147c0093051b0024c108c009300490028c0ef400a306d90028c2e7400a30051004ec13d4013b004d004ec2854013b0aa5004ec027402d3030300b4c034c02d3015d00b4c173c02d302b700b4c315402d30dc100b4c325c02d3034300b4c2c6c02d3029f00b4c0e1402d3040f00b4c1c3402d3069700b4c223402d307bf00b4c0fac02d3005300b4c33a402d300310329405760016015d86f4805761bd6015d8323805760782015d828d805760ad6015d85a5815a201a7000b0069c37a401a70deb0069c191c01a703c10069c146c01a7056b0069c0b8c01a702e702b4402761bd2009d8211802760db2009d86518027607de009d845e802761bf2009d86f5802761972009d8385802760bb2009d820f802760d9a009d80ae802760452009d8541802760b8e009d867780276073a009d80b68027619b609b28028c15cc00a3000b0028c37a400a30deb0028c191c00a304230028c1b6400a30b9d0028c0eec00a303bd0028c133c00a306d50028c22f400a306370028c18ec00a3092b0028c198c00a308fb0028c060c00a300a30028c027400a30cb90028c1c2c00a30a7b0028c29fc00a304210028c192400a30ca30028c0fbc00a30df90028c15bc00a30ccd0028c195400a303a50028c075c00a3081b0028c014401a70aa50069c0d3401a7071b0069c0c0c01a7041f0069c057401a70a830069c171c01a70dbd0069c058c1361005182b780146074a0051840d801460ae600518005801461bd2005186f5801460c8e005185ce801460776005181de8014606fe0051865c801460dc20051825e8014609aa00518019801460bba005185a1801460142005183bc801460e36005181c08014600a200d381c28034e0f3a00d381818034e05b200d382f38034e0d9a00d3813d81d8200930de90024c108c009308bd0024c18dc0093063b0024c24ac00930df90024c37ac00930ca30024c35c4009301ff0024c0784009301830024c028c0093009d0024c32e40093070b0024c29ec00930a7f0024c1b54009303ef0024c10840093000b0024c374c00930db10024c107c009300490069c103c01a700d300b4c1b8402d304bd00b4c135402d3003300b4c013402d300a100b4c333402d3005506ea4034e1bd200d3804e8034e014600d380f08034e03fe00d386f58034e030600d3845e8034e1bf200d386d88034e083e00d380248034e081e00d383238034e084e00d381818034e0ae600d380058034e173a00d382118034e099e00d3836a8034e0c6e00d3831d8034e125600d383318034e11f600d383838034e084200d383248034e0ade00d385528034e01a601698666805a60caa016981d2805a600aa016980eb805a6069a0169840d805a601320169838d805a60982016981ae805a60e0609c88069c2a9401a70de90069c37ac01a706470069c060c01a708bd0069c37e401a70db10069c107c01a703030069c108c01a704cf0069c07fc01a701e10069c18dc01a7063b0069c32e401a7070b0069c29ec01a70a7f0069c15cc01a704210069c192401a70ca30069c0fbc01a704f50069c034c02d301bb00b4c109402d300b300b4c076402d309b100b4c00d402d3011100b4c07cc02d30169042f406ee0ae601bb8005806ee1bd201bb86f5806ee0c8e01bb85ce806ee161a01bb81ab806ee0686077a8069c37a401a708bd0069c18dc01a7063b0069c24ac01a7000b0069c15cc01a704210069c192401a70deb0069c1b5401a704f50069c285401a703a90069c2a9401a706470069c2e7401a704230069c328c01a703ef0069c0f0401a705d90069c14cc01a705210069c146c01a7056b0069c14c401a703b30069c166401a700b30069c33bc01a70b0d0069c158c01a703430069c1b1401a708810069c2074052500b3831b802ce0c7600b38495802ce1bd600b38385802ce0a3200b38439802ce125200b3848782dc200930de90024c109c009304230024c133c00930deb0024c1b540093000b0024c22f4009306370024c18ec0093092b0024c198c009305730024c1084009306490024c328c009303ef0024c1c2c0093056f0024c0124016703b30059c206c0167058f0059c0e94016706550059c013401670aa50059c0a7c01670dab0059c325c0167040b0059c1094016705190059c1c24016708730059c2dc41251004d837080136097a004d826a801360066004d8450801360a2600a08024c37a400930deb0024c191c009304270024c0c0c009305730024c002c00930b9d0024c133c009308bd0024c18dc0093063b0024c24ac009308fb0024c1b5400930ca30024c0fbc009304210024c0124009b06e10026c12f4009b04d50026c00cc009b08a10026c0284009b03b70026c144c009b071b0026c3334009b03590026c2d8c0849) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5181e0801460a36005182b580146083e005186e580146013a0051821380146173a005180b480146154a0051825e8014616020051826a801460066005180268014607d600518050801460caa005182ad80146070a00518028806ee1bb201bb817b815a200f30deb003cc32e400f3070b003cc37a400f308bd003cc2c0c00f303ff003cc2e9400f30627003cc2a1400f30637003cc18ec00f3092b003cc37e400f30ca3003cc35c400f3007900ddc15cc0377042100ddc1924037706d500ddc0fbc0377000b00ddc191c037703c100ddc0dd40377051b00ddc15ac03770b2900ddc1b140377038b00ddc354c03770bdd00ddc2f7c0377027f00ddc102c0377040f00ddc1a5c1349016982b8805a60ad6) (ReplayFast.packedGroup 2 0x146077a0051803c801461bd2005186f5801460daa0051800580146117a0051831b801460c7600518495801460cc6005186fc801461946005186b88014601460051865c801460e160051853d8014614fe005182b9801460842005183248014607de005181bf801460c8e))))
def a2 : List (Nat × Nat) := [(17,0x47c1c209302000dc03e019), (35,0x15f823e10007c838417609302000f806e01f), (36,0x2e803e016c09302000f806e01f), (38,0xe284e80d603e01d80dc03e01d), (40,0x5d007c838012608102000f806e01f), (60,0x5d008003e41e209302000f806e01f), (89,0x3ab19742f817804982000fa07903b019807001d), (105,0x3841a2093), (174,0x1f00e1064024c102079), (180,0x3fc1fa0f907002ec138093)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd0023c1b14008f03bd0023c2a34008f038b0023c3654008f0c650023c3624008f00210023c22ec008f0df90023c011c00a30c1f0028c135c00a30aa50028c325c00a308c10028c0a7c00a302850028c22e400a30a2f0028c2f7400a3069b0631401260046004986f4801261bd6004983238012600a2004986cf801260092007980c78024a00a30deb0028c014400f30a59003cc37a400f30647003cc008c00f30d87003cc008400f308bb003cc18bc00f3062b003cc002c00f30df9003cc15c400f3056b003cc15bc00f308d3003cc15cc00f3066d003cc100400f30ba5003cc189c00f300790041c036c010702190041c1a4c010705e50041c016401070da90041c136c0107038b0041c35ec010706fb0041c2b2401070b9d0041c10d401070ce30041c2ae41005007986f5801e6197200798542801e618ca007986fc801e60ad6007986a4801e60ae2007982b7801e60a420079828f801e60a36007983e0801e60f8600798013801e6005600798329801e60cd20079801e822c200930deb0024c014400930a590024c18bc0093062b0024c0084009308bb0024c008c00930049003cc2f2c00f30cb9003cc319400f30de9003cc191c00f30d87003cc37e400f30d9f003cc2d5400f30093003cc172c00f307e1003cc035400f300db003cc020c00f30157003cc01e4013b015f04934020e1bf2008382b58020e1bd6008386a48020e1972008382b78020e0806008386448020e174a008383348020e0c4e008380158020e150a07c2803cc0e7400f30de9003cc37ac00f30647003cc367c00f305e7003cc32e400f30b55003cc37e400f3056b003cc352400f303bf003cc15c400f3056f003cc055c00f30153003cc249c00f30669003cc048c00f307fb003cc197c00f30707003cc26a400f30711003cc2e9400f30b0f003cc189c00f30bdd003cc023c152100518317801460c560051801080146117600518011801460092005185e5801461bd60051865c8014618ca005186f4801460c8e005186c3801461bf20051849580146113e00518383801461b3e0051837a8014600f2005180498014601b6005180c7801460f82005186e68014600a20083804182f52012700230049c0084012708bb0049c18bc01270df90049c37a4012705e50049c016416dd008386f48020e1bd6008383238020e1b3e008386fc8020e19720083864a8020e1916008381298020e10620b7c803cc18bc00f3062b003cc24ac00f309a9003cc2e9400f30627003cc008c00f30de9003cc37ac00f30647003cc227c00f30d9f003cc179c00f30021003cc22ec00f30049003cc2f2c00f30cb9003cc319400f30d89003cc37e400f303c1003cc0efc00f30521003cc146c00f30371003cc29c400f3001d003cc006400f30a85003cc22e400f30bdd003cc335c00f300e9003cc320c00f30ce3003cc2ae400f3027f003cc016400f300d7003cc063c00f30cff003cc1f8400f30bd5003cc0e6400f30253003cc31ec1841005986fc801661bd200598349801660bca005985678368a00a3089f0028c37e400a305cb0028c1f8400a304e90382401261bd60049865c8012618ca004986f4801260c8e004986c38012606fe004986fc80126077e004981be8012609b2004980238012601b20049806d80126031e00498024801460db6005180288016612560059844f8016613520059851c80166174a00598555801660c4e005983108016614f20059801a8016614e20059838281f8200a30de90028c37ac00a306470028c361c00a30cb90028c319400a304d90028c011c00a300db0028c012400a306db0028c37e400a305210028c147c00a3051b0028c296400a3004b0028c26a400a30ba50028c189c00a30a850028c1f0400a307c30028c00c400a3002703294012e09b2004b86f48012e1bd6004b83238012e1b12004b865c8012e0ae2004b82b58012e0ade004b84698012e0cda004b85aa8361200930df90024c37ac00930cb90024c0dd4009306f50024c10dc009304030024c1c1c00930ba50024c24ac009306270024c2cdc00930a590024c2a141b75004786f48011e1bd6004783238011e1b0e004786fc8011e0782004785ab8011e0d26004781c58011e0d9a0047859e817a2004700210011c22ec0047062f0011c18ac00470df90011c37ac00470cb90011c37a40047070b0011c22f400470ca30011c0fbc004706370011c29ec00470d710011c18ec00470a7f0011c060c004700490011c011c004700230025c107c00970a830025c172c009707e10025c05b4009701630025c24a40097015104d84008e0c5e002383158008e00420023845d8008e0092002386f48008e117a0023831b8008e0c76002384958008e0e0e002386f58008e1972002383858008e1606002381ff8008e174a002383138008e150a002386fc8008e1946002386b88008e0146002380228008e0daa002381f78008e0c8e002381e08008e0c7a0023831c8008e0bb2002382908008e0a3e0023828d8008e0046004b81f58012e104e004b86bb8012e138a004b81b68012e162e004b86a98012e1306004b83e58012e12fe004b81c58012e0ca6004b80088012e18fa004b80138012e1366004b84948012e1392004b80798012e0126004b80418012e10ba004b849a8012e00b2004b85528012e009a06fe8023c37a4008f0deb0023c1b54008f000b0023c22f4008f06370023c18ec008f092b0023c198c008f07070023c32e4008f070b0023c2c0c008f03ff0023c2e94008f06270023c2a14008f0df90023c328c008f0d710023c028c008f00450023c15cc008f04210023c1924008f03ef0023c191c008f03c10023c18f4008f06390023c0ef4008f00790023c2724008f0b230023c0144008f00230023c011c009703eb0025c2a94009708270025c35dc009704bd0025c1354009700330025c22840097004d0025c27140097036d0025c0284009703b70025c3334009706550025c012c013b097f004ec0e14013b03a5004ec2f24013b0d67004ec102c013b0bab004ec2e741a85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4782b98011e0a36004786328011e0092004781de8011e0db6004782fd8011e0d9a004782f48011e0dea004782018011e173a004783628011e151a004783838011e174a004781c58011e1256004783138011e14b20047846c8011e0cc2004780238014601b60051807080146193e005186c180146154a0051864b80146053e08b88023c15c4008f056b0023c15bc008f08d30023c002c008f0deb0023c37a4008f06470023c008c008f0d870023c0124008f06db0023c1bd4008f07070023c24ac008f08d90023c1984008f0cb90023c2964008f062f0023c18ac008f04030023c2e94008f06270023c2a14008f04330023c2d54008f05e90023c15cc008f05fb0023c2e74008f03c10023c146c008f) (ReplayFast.packedGroup 2 0x5186f580146197200518542801461bf200518290801460a3e0051828d801460f82005183e1801460076005180138194a00930aa50024c0a7c192d004786f48011e1bd6004783238011e0046004786c38011e00420047845d8011e0c5e004783158011e0016004786fc8011e0ad6004786a48011e1972004781e08011e0ae2004782b78011e11a6))))
def a3 : List (Nat × Nat) := [(17,0x634049810007c01f), (35,0x634070024c07c01f), (36,0xff07e82bc12603a), (37,0x3811ab81c0093040010407c01d), (40,0x57e08f024c0bc03e01d80dc03e004), (44,0x5f80a002bc12608002080f806e01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c28020c15cc0083000b0020c37a400830deb0020c191c00830b9d0020c0e2c0083062f0020c0f0400830aa50020c010400c30cbb0030c1bdc00c300810030c022c00c308b90030c230400c3029f06d54013e1bd2004f86f58013e0c8e004f8393831c200830aa50020c18bc00830b6f0020c2df40083029f06d5400ee0066003b81c5800ee1bd6003b865c800ee150a003b8101800ee01b6003b8023800ee1bd2003b8323800ee0046003b86c3800ee0042003b845d800ee0c5e003b8315800ee0016003b86fc800ee0ad6003b86a4800ee0782003b82b8800ee0ade003b8290800ee0a3e003b828d800ee0a62003b83e0800ee0f86003b84f3800ee00a2003b803c800ee004e003b8015800ee17aa003b8552800ee0ca6003b8334800ee007a003b8018800ee0cbe003b85e5800ee0e0e003b82b0800ee04aa003b837a800ee0e22003b85bd800ee0de2003b836d800ee09b6003b828c800ee073a003b82b4800ee0d4a003b8455800ee111e003b81d5800ee076e003b85b7800ee124a0b7c8019c37ac00670cb90019c2a14006700db0019c37a4006706470019c008c00670d890019c361c006700210019c22ec00670df90019c15ac00670d490019c15c40067056f0019c14840067051f0019c146c006700410019c00cc00770083001dc3554007705ed001dc1f04007707c3001dc36cc00770027001dc00ac00770653001dc19a40077003d032f400ce0082003386f5800ce197200338542800ce03ce00338071800ce01b60033806a800ce008e003386f4800ce0c8e00338011800ce1b12003386c3800ce00420033845d800ce0c5e00338315800ce0016003386fc800ce0ad6003386a4800ce0a420033828f800ce0a360033825e800ce00a200338093800ce195e00338383800ce0dea00338388800ce0db6003385b1800ce007600338329800ce004e003383dc800ce13ea003380198013e00a6004f824b8013e009e006185e5801861172006183da801860bce006185ee8018604f2006181178319a00770021001dc22ec007704bd001dc008c007704d3001dc37ac007706e1001dc0394007700db001dc035400770047001dc034c0077062f001dc18ac0077000b001dc37e400770de9001dc191c00770cb9001dc0f04007703bf001dc14bc00770521001dc14b40077051b001dc00ec00c30c1b0030c21d400c300a10030c228400c307b30030c2f5400c300610034c018c00d300690049c145c01270bdd0049c2304012708b90049c23bc0127022f0049c096c012705b90049c09cc012706c90049c039c01270b2106104020e0082008386f58020e1972008385428020e0406008380f38020e01b6008380238020e1bd2008383238020e0046008386c38020e00420083845d8020e0c5e008383158020e0016008386fc8020e0ad6008386a48020e0782008381df8020e0ae2008382b78020e0a420083828f8020e0a36008382988020e154a008380418024e0f82009383e18024e13ce009380138024e0056009385ea8024e0ca6009383348024e007a009380188024e0cbe009385e58024e0e0e0093812a8024e0ac2009385bd8024e0dea009383888024e0de2009381ce8024e0db60093826d8024e0a32009382b48024e0d4a009385b38024e0df2009384558024e111e009382868024e11de009384bd8179a010700410041c37ac01070cb90041c2a14010701c90041c0384010700470041c37a4010706470041c008c01070d870041c0084010708bb0041c18bc0107056b0041c3524010705210041c147c0107051b0041c04ac01070caf0041c1c1c010706f50041c1b6c010700830049c194c01270093004dc22e40137005303f14024e0e0e009383888024e154a009386f48024e1bd6009383238024e0606009382b98024e0016009385ce8024e01a6009381e08024e0a36009382b58024e053e009386d58024e169e009384608024e1726009380498026e19c6009b81ae8026e1bee009b83a08026e0ad2009b869d8026e0b32075a8049c37a401270deb0049c191c01270cb90049c06c4100d008380118020e1bd2008386f58020e0c8e008386c38020e0ad6008386a48020e1972008386578020e0e0e0083837a8020e0db6008383888020e0256008380938020e154a008380e48020e01aa008380108020e1176008383178020e0c56008386fc8020e01060093845c8024e053e009386d58024e1182009384808024e17ba0093869b8024e0dee009380d88201a010700e10041c036c01070de90041c37ac010706470041c361c0107062b0041c32e4010703c10041c262c010707b70041c0174010705e70041c12b4010708c10041c21d40107055f0041c14d401070bd50041c155c167d004186f5801061972004185428010601c20041806d80106008e004180118010600420041845d801060c5e00418315801061bd200418323801060ad6004186a4801060a420041828f801060a360041803c801060256004186aa8010600820083845c8020e0fc6008383db8020e00a6008381c28020e0ca6008380318020e154a008381a182c6a00f30deb003cc32e400f30a85003cc37e400f30521003cc147c00f3051b003cc14c400f307c1003cc1f0c00f309e7003cc014400f30027003cc2f5400f30aa5003cc194c00f30563003cc00c400f30c0305e5401060016004186f4801061bd600418323801060ae6004185cd8010607720041865c80106150a004180718010601b60041806a801061b12004186c3801061bf2004182b5801061a9200418290801060a3e0041828d801060776004181818010606b2004180248010609a60041825e8010611c60041802880106024e004186578010602f6004183838010611f60041837a801060db60041803c801060082008380198020e00760083804d8020e1796008383298020e0e4e0083824b8020e0f6a0bdc803cc37ac00f306e1003cc079c00f300e5003cc0efc00f30375003cc027c00f300a1003cc145c00f303b7003cc144c00f3071b003cc20dc00f303b3003cc22640d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcb9001dc00740077087b001dc238c00810033806c800ce008e00338011800ce0c5e00338315800ce0016003386f4800ce1bd600338323800ce0ad6003386a4800ce1972003381e0800ce0ae600338019800ee0716003b801d8013e195e004f86aa8013e02f6004f80bc8013e0e0e004f84d48013e173a004f85d28013e0082004f80308013e009e0069845c801a616de00698040801a619760ce28030c15cc00c3000b0030c37a400c30deb0030c191c00c30b9d0030c0e2c00c303c10030c230400c30b7d0030c022c00c30cbb06714013e0016004f86fc8013e1bd2004f86f58013e0c8e004f81e08013e077e004f86da8013e0dee004f804a8013e1af6004f85ee8013e1362004f802780186194a) (ReplayFast.packedGroup 2 0x1dc15c4007709a9001dc15ac00770deb001dc35240077056f001dc0084007708bb001dc37a400770647001dc008c00770d87001dc100c00770d89001dc038c007704b9001dc12d400770099001dc076400770669001dc197c007704f3001dc13dc00770ac5001dc234c00770915001dc12dc007700e1001dc036c00770047001dc37e40077))))
def a4 : List (Nat × Nat) := [(25,0x18d0afc14104980f803e004), (29,0x18d028209301f00bc04601f), (32,0x3a098d01fe0e10498104074031), (48,0x38197e01fe0e1056024c082031), (60,0x2e815f823c0fd070824c0bc04101f00dc03e004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd50019c008c00670ca90019c3624006703bf0019c14840067051f0019c146c00670da70019c2a7c00670d570019c0db400670bd50019c179c0067055702f74008e1bd60023865c8008e1bd2002383238008e0042002386dc8008e1172002383178008e0c56002385e68008e0e46002385ee8008e00360023837d8008e1bf2002386f28008e00460033836d800ce0bca003384cf800ce01aa00338019800ee1256003b8620800ee007e003b8093800ee11fe003a801fc1c1c007f08a3001fc37a4007f0deb001fc191c007f0021001fc36e4007f08b9001fc3794007f0cb9001fc18bc007f062b001fc2f74007f001b001fc37e4007f06fb001fc1b6c007f05e5001fc0384007f098f001fc267c007f0381001fc0874007f00dd001fc3624007f0d87001fc002c007f03bf001fc14cc007f052f001fc36cc007f07c9001fc1f1c007f08bb001fc0ecc007f01d1001fc144c007f0ce7001fc351c007f08ef001fc1534007f05e7001fc13ec007f04f9001fc2f54007f000303ea400ee0c56003b825a800ee174a003b8313800ee1bf2003b86f4800ee0bca003b806a800ee0a42003b828f800ee0a36003b86d3800ee0f66003b824b800ee111606528019c18ac006704b50019c2e94006706270019c37e400670de90019c1794006700d50019c37ac00670cb90019c14840067051f0019c146c00670a590019c2d6400670da70019c1ecc006704970019c222c0ca5002386f58008e1972002386f48008e0c8e002380108008e1b720023845c8008e0c5e002383158008e179a002383918008e17ba0023800d8008e0df6002386c38008e1bf2002382908008e0a3e0023828d8008e1b2a0023837a8008e0806002382f38008e0e0e002385d28008e1256002383138008e14b2002385ac8008e00460033806a800ce11fa003383d9800ce111606528011c37a400470deb0011c191c004700210011c36e40047062f0011c18ac00470bcd0011c1c8c004706fb0011c361c00470df90011c179400470d930011c17b4004704d90011c178c179500218317800860c56002186fc800861bd2002186f5800860c8e002182b5800861a920021865c800860782002180108008e117600238011800ce1b0e003386c4800ce008e003381d0800ce0066003b801f800ee0db6003b8326800ee0076004182018010608720041847d801061aaa004182f6801061a9e004185d2801061256004181c5801060c4e0041852c8010611f20041803c80106150a004186c8801061b1a004180228010616b20041854f82f5200770571001dc15ac0077056f001dc234c00770913001dc15cc00770de9001dc37ac00770647001dc008c00770d87001dc00fc007706db001dc10dc0077064b001dc00cc00770047001dc0084007708bb001dc18bc0077062b001dc37e400770d49001dc32e40077003b0020c1c1c008309150020c24ac00830caf0020c2e9400830a590020c189c00830a850020c010400b30d93002cc136c00b304d9002cc193c00b30bcb002cc01e400b300450650401061bd2004186f5801060c8e004186ca801061b0e00418317801060016004181e0801060ae2004182b5801060ade00418469801061226004182b9801061af6004185be8010616de004186da82e1a007f0033001fc011c007f0023001fc0084007f08bb001fc18bc007f062b001fc37e4007f0de9001fc1a4c007f05e5001fc0164007f04d9001fc1bec007f0ac9001fc2f2c007f0727001fc20bc1095003b8019800ee008e003b86f4800ee1bd6003b8323800ee0046003b86c3800ee0042003b845d800ee1bf2003b837a800ee0db6003b8349800ee0bca003b826980102006700470019c37a400670deb0019c191c006700230019c362400670d870019c0084006708bb0019c18bc0067062b0019c37e400670cb90019c0f04006703bf0019c03540067021d0019c00ec00670ba50019c189c00670033001fc2964007f048d001fc1244007f0493001fc03ac007f00ed001fc123c007f092b001fc29fc007f0707001fc1bd4007f06db001fc013c007f08a3001fc0c0c007f003f0041c134c010704bd0041c3684010706790041c2f54010705190041c1c44010703590041c01a40107088f0041c2234010705e70041c2f740107008f046f401a601a600698005801a61bd6006981e0801a60a36006982b5801a60ad20069817e817f2009f05730027c3104009f06490027c24ac009f000b0027c37ac009f0cb90027c1a741539003f8552800fe0ae6003f86f5800fe0c5e003f8315800fe0076003f85d2800fe0c4e003f8019800fe14b2003f8620800fe0c92003f8495800fe0e0e003f8005800fe077e003f81e0800fe01da003f8331800fe091e003f8246800fe01be003f806a800fe008e003f8011800fe0042003f86fc800fe1bd2003f8323800fe1972003f8020800fe11be003f85ee800fe007e004f814f8013e1a6e004f86d18013e1b56004f85a78013e0dee004f84608013e0caa004f80d382592007f062f001fc18ac007f0df9001fc37ac007f0cb9001fc0354007f03bf001fc00ec007f0ba5001fc189c007f0033001fc1234007f048f001fc237c007f0bdd001fc2964007f03c1001fc03ac007f0a7f001fc0384007f00dd001fc036c007f0de9001fc191c007f0023001fc3624007f0021001fc22ec007f08b9001fc34e4007f001d001fc31e4007f0a79001fc2f54007f0c6905e5400ee0406003b8072800ee01c6003b8023800ee1bd2003b86f5800ee0c8e003b8011800ee1b12003b86c3800ee0042003b845d800ee0c5e003b8005800ee0ad6003b86a4800ee0ae2003b82b7800ee11a6003b82b9800ee09e6003b825a800ee0972003b827b800ee1352003b848a800ee0806003b804c800ee158a003b836d800ee0766003b80ec800ee173a003b8181800ee0cd2003b832f800ee0076003f845c800fe007e004f85528013e0092004f814f8013e0e22004f86d58013e0e82004f85ad8013e1182004f81ae8013e036206f6801fc1b84007f04d3001fc00fc1955) (ReplayFast.packedGroup 3 0x338005800ce1bd2003386f5800ce0c8e003385ce800ce197200338010800ce1b720033845c800ce0c5e00338315800ce179a00338391800ce17ba0033800d800ce0df600338069800ce1bf2003381e0800ce077e003381ba800ce0bca0033806f800ce01c200338019800ee16b2003b8094800ee1bce003b8620800ee133e003b84c7800ee06ba003b8517800ee00a6003b802a800ee1bba003b8365800ee0502003b81d5800ee1182003b826b800ee00ba003b802f800ee131a0aa68019c18bc0067062b0019c37a400670deb0019c191c006700210019c36e4006708b90019c32e400670bcd0019c1c8c00670bdd0019c006c006706fb0019c37e4006705e50019c038400670d0b0019c2e940067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51f0011c146c004707230011c2f74004706fb0011c006c004700230019c32a4006708bb0019c00cc007706db001dc3654007706f5001dc100c007705e7001dc1c1c00770ba5001dc24ac00770627001dc2964007708d9001dc2d6400770661001dc360c00770073001dc23f4007707b3001dc222c0ca500338011800ce19520033845d800ce0ae6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6470011c361c004700210011c36e4004708b90011c18bc0047062b0011c2f340047000b0011c37e400470cb90011c15c40047056b0011c15bc004708d30011c14840047) (ReplayFast.packedGroup 0 0x470de90011c37ac0047))))))
def a5 : List (Nat × Nat) := [(16,0x31a024c07c01f), (17,0x634070824c08203e), (31,0xe0663407f024c120079039017808203e), (39,0xd5e17e04982000fe07903201780a803e), (52,0x4001fa0f80708378190093)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde90019c008c006708bd0019c1c2c0067041f0019c2a0c006706370019c18ec00670a7b0019c2a8c006706470019c008400670db90019c22e400670b1f0019c109c00670ca90019c22ec0067092b0019c1b5400670ca30019c0fbc006704210019c002c00670df90019c0ed4006704cf0019c3264006704250019c34f4006704df0019c1464006702290019c281400670c490019c26c4006701810019c062c006701eb0019c081c006706a50019c22ac0067050d0019c1fe4006708ef0019c12fc16c5002386f48008e1bd6002383238008e0042002386dc8008e1172002380058008e0782002382b98008e0ade0023828d8008e0ad6002386c38008e004600338019800ee0716003b85b7800ee0df6003b8564800ee0102003b86cf800ee1b2a003b829a800ee085e003b855c800ee0bbe003b8672800ee0ad2003b835f800ee0626003b84db800ee169a003b83c5800ee0ee6003b85c9800ee0b4a07528019c008c00670de90019c37ac006706470019c36240067062f0019c18ac00670df90019c0efc00670033001dc1b6c007705e5001dc063c007701e7001dc08740077003b001fc32a4007f0d61001fc0104007f092b001fc3104007f089f001fc1c1c007f003f0022c28e4008b08a30022c013c008b0ded0022c0e64008b01590022c182c17a900418317801060c56004186f4801061bd600418323801060042004186dc801061172004186fc8010600660041836d801060bca0041807080106007600418654801061bca0041835080106174a00418313801060046004186b080106043a004180f380106031e004186c480106179a0041865c801060bb20041859b8010614b20041846c80106165a004183db8010600820045845180116179e004583838011616aa004583f0801160096004581cc8011602b2004585e58011611b60bd48020c0e1400830deb0020c32e4008303750020c23cc008307c90020c1f1c00830b610020c0744008301d30020c0edc008305130020c213400830b1b0020c07d40d15003b86fc800ee1bd2003b8019800ee0db6003b82f2800ee043a003b8011800ee1bd6003b8323800ee0042003b86dc800ee1172003b865c800ee1176003b8020800ee14b2003b846c800ee0076004586f2801161ac20045862f8011603aa07c88020c37e400830de90020c00cc008306db0020c1794008300e10020c0374008300230020c37ac008306470020c3624008300210020c36e4008308b90020c18bc0083062b0020c002c00830cb90020c0efc008305730020c24ac00830c410020c227c008309a90020c192400830d9f0020c2e94008305e70020c28bc008306270020c274400830a2d0020c1a5c1529003b86f4800ee1bd6003b8323800ee0c5e003b8315800ee0042003b85e6800ee060a003b845d800ee1bf2003b8019800ee0db6003b82f2800ee031e003b806b800ee0046003b82b5800ee1a92003b865c800ee0ae2003b82b7800ee14b2003b846c800ee0076004184d480106174a004180208011618d60045863680116134e00458124801160d86004581508011617aa0045826c80116154a0045825880116196e0045833480116008a004784588011e1b3e0047843f8011e02b2004782f38011e0012004785b98011e02da09268022c0394008b00d90022c37e4008b0deb0022c00e4008b07f90450401061bd60041865c801061bd200418323801060042004186dc80106117200418317801060c56004184d480106174a0041831380106165a0041845d801061bf200418019801060db6004182f28010601c20041806a801060046004186c4801060016004181df801060ae600418290801060a3e0041828d8010617ba004186e2801061aae004183d9801060bce004186cf80106086200418324801060d2e004184cf80106131e0041802980106094a0652801dc37e400770de9001dc00cc007706db001dc1794007700e1001dc008c00770deb001dc191c00770d89001dc18bc0077062b001dc008400770bcd001dc36e400770cb9001dc0efc00770571001dc15ac0077056f001dc234c00770521001dc147c0077051b001dc19b40077004b001dc367c00770b55001dc2f2c007705e7001dc31b41aad00338011800ce1bd2003386f5800ce0c8e003386c3800ce0042003386dc800ce117200338317800ce0c56003385e6800ce00160033865c800ce0ae2003382b5800ce0ade00338469800ce0dea00338201800ce0e0e003385d2800ce125600338313800ce14b20033846c800ce0cc200338019800ee17ba003b801d801060bf6004186548010618d60041845d801061b0600418070830b200770de9001dc37ac00770647001dc008400770db9001dc22e400770cb9001dc361c007706f5001dc15c40077056b001dc15bc007708d3001dc002c00770707001dc24ac007708d9001dc19840077069b001dc18bc0077062b001dc100c00770ba5001dc189c00770a59001dc2cb400770d49001dc008c00770433001dc312c00770913001dc15cc00770437001dc192c00770d95001dc37e400770d63001dc267c00770651001dc32a4145d003386f5800ce1972003386f4800ce0c8e00338010800ce1b720033845c800ce0c5e00338315800ce1b0e00338201800ce174a00338313800ce0dea00338383800ce12560033852c800ce165a00338011800ce0866003385aa800ce1b2a003382f3800ce1bf2003382b5800ce1a92003381df800ce06e600338019800ee0bca003b86d3800ee1902003b80038249a006705710019c15ac0067056f0019c234c0067000b0019c37ac00670de90019c191c00670d870019c1bd4006707070019c24ac006708d90019c198400670a590019c18bc0067062b0019c100c00670ba50019c189c00670d950019c008c006700210019c36e4006708b90019c37e400670cb90019c0f04006705730019c146c006703bd0019c17ec006706cd0019c32a400670b9d0019c1b140067080f0019c22ec006703a70019c360c006700e10019c01ec00670d930019c130c1a09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x62b0014c0ffc00530ba50014c189c00530b2d0014c2e7400530ca30014c0fbc00530bcd0014c37e4005305d90014c13c4005304ed0014c2a04005301330014c00ec005306ff0014c285400530029001fc07cc007f0329001fc2a94007f0cef001fc0a8410f1003b82b9800ee1bd2003b8011800ee0842003b8324800ee1bd6003b865c800ee0016003b8323800ee0042003b86dc800ee1172003b836a800ee117a003b831b800ee0c76003b8495800ee0d2e003b858f800ee084e003b8654800ee1176003b8385800ee1606003b8317800ee0c56003b81ff800ee174a003b8313800ee165a003b8290800ee0a3e003b828d800ee00aa003b807d800ee0f7e003b82528194a00670deb0019c32e40067) (ReplayFast.packedGroup 2 0x14c06540053018d0014c0624005301810014c15cc00530de90014c008c005304210014c192400530deb0014c32e40053000b0014c191c005300210014c36e4005308b90014c1b54005308bd0014c18dc0053063b0014c24ac005306970014c2c7c005304270014c32a4005308bb0014c1c2c00530b030014c18bc0053))))
def a6 : List (Nat × Nat) := [(17,0x31a024c08203e), (20,0xc6816107c824c0f605e02e016c0a003e), (25,0xc680e0058024c0f203e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23831b8008e0c76002384958008e0e0e0023837a8008e0db6002382f28008e01c20023865c8008e0016002382b98008e1882002383248008e164e0023834b8008e0f6e002381c28008e133e0023806a8008e0712002385818008e0a420023828f8008e0a3600238011800b6005a0037801b800e6127e0039858b800e60f6a003983d9800e6092e003982528194a006f0aa5001bc0084006f0633001bc18dc006f063b001bc37ac006f0de9001bc191c006f070b001bc18f4006f0639001bc19bc006f0d87001bc24ac006f0707001bc1bd4006f06db001bc37e4006f018f001bc36c4006f089f001bc0874006f00db001bc1c8c006f0037001cc228c00730ca9001cc00a400730d45001cc1c9c00730825001cc15840073029b001cc212c1871003786f4800de0e160037831e800de0c7200378010800de0cde003786f5800de0c8e003786c3800de0c660037831b800de0c7600378495800de0e0e0037837a800de0db60037853d800de164e0037865c800de165e004e8016c18dc005b063b0016c37ac005b070b0016c2c9c005b0b030016c1484005b051f0016c146c005b00530016c0154005b06530016c019c0dfd00298010800a60c660029831b800a60c7600298385800a61bd60029853d800a61606002986fc800a619720029831e800a60c720029831a800a60cee002981fc800a60c560ca68011c18dc0047063b0011c31040047092b0011c37ac0047070b0011c2c9c00470b030011c002c004705210011c147c0047051b0011c018c004700650011c194c004700570477400861bf2002186f4800861bd60021832380086197200218385800860c5e00218315800860042002386dc8008e179a0023845c8008e00460029845e800a61946002981ff800a607de0029858f800a60c6e00298581800a614f6002985d2800a6084e0029831d800a60c4e00298654800a6060a00298596800a6117600298014800b6005a0037803b800de00ea00378039800de0066003785ee800de1be200378391800de134e00378124800de083e00378150800de07d600378552800de0962003784f6800de100209b08019c37e400670deb0019c32e40067070b0019c2c5c1629002d8014800b60ae6002d86f4800b60046002d8210800b60c92002d86f5800b61972002d8005800b60c8e002d8010800b61b72002d845c800b60daa002d845e800b60c6e002d831d800b61256002d834b800b6163e002d8213800b61952002d845d800b60e16002d8581800b60c5e002d8315800b607fe002d85d2800b60c4e002d8596800b60a42002d828f800b60a36002d854a800b60f6e002d8029800b600aa002d8329800b600ce06fe8014c37a4005300230014c22f4005306370014c18ec0053092b0014c1c1c005305730014c002c00530deb0014c191c005300210014c36e4005308b90014c2c7c005304270014c2e740053062f0014c18ac00530bcd0014c1c2c0053063d0014c18e4005300290016c1c8c005b0c4d04e2400a60716002986f4800a600460029845e800a60c6e0029831d800a6125600298383800a61bd600298323800a60042002986dc800a61172002981e0800a6006600298211800a60052002d81de800b61652002d84e4800b616320dca8014c37ac00530cb90014c37a4005300230014c22f40053070b0014c107c00530a830014c18dc0053063b0014c29ec00530aa30014c328c005303ef0014c37e4005300290016c301c005b05cb0016c05b4005b01630016c24a4005b015104d8400a60046002986f4800a6071600298019800a60846002986f5800a619720029845e800a60e160029820f800a615060029831b800a60c760029853d800a61546002982b9800a6084200298324800a6001600298323800a60042002986dc800a611720029836a800a612560029834b800a6160600298317800a60c56002981ff800a6174a00298313800a6165a0029858f800a6084e002981e0800a60312002980c5800a6032a00298014800b61362002d8016800de0dfe0037850a800de006e003983df800e607020039858e800e6155e003982ac800e6061a00398429800e60a6a0736801bc37ac006f0cb9001bc2cb4006f0521001bc147c006f051b001bc1454006f0067001bc04cc006f00f90329400b61bd6002d865c800b61bd2002d8011800b6117a002d8385800b61506002d831b800b60c76002d853d800b61546002d82b9800b60842002d8324800b60016002d8323800b60042002d86dc800b61172002d836a800b61256002d834b800b6163e002d8213800b61952002d845d800b61606002d8317800b60c56002d81ff800b6174a002d8313800b6165a002d8290800b60a3e002d828d800b600aa002d807b800b603ba002d83df800b60266002d8598800b6095e002d80168194a0053018d0014c0624005300230014c37a40053038b0014c00cc005304230014c37ac00530cb90014c22f40053070b0014c107c00530a830014c18dc0053063b0014c29ec00530aa30014c15cc005304210014c19240053000b0014c191c005300210014c36e4005308b90014c1b540053092b0014c1a5c005306630014c2c7c005304270014c32a4005308bb0014c2c0c0053062f0014c18ac005303ff0014c2e94005306270014c2cb400530ca30014c0fbc00530bcd0014c058c00530029001bc00dc007308ef001cc195400730055001cc1efc0073006b001cc102c0073003b001cc2a94007304d5001cc00e41141003b815081b42006f0de9001bc107c006f0ca3001bc0fbc006f0163001bc081c006f0195001bc37ac006f0cb9001bc22f4006f070b001bc2a0c006f0637001bc18ec006f0a7b001bc2a8c006f06d5001bc002c006f092b001bc198c006f0647001bc0c14006f0573001bc2e74006f0421001bc1924006f0b03001bc1484006f051f001bc146c006f04f5001bc0444006f0a15001bc04cc006f0863001bc0ca4006f0039001bc00dc00770aa5001dc194c007702a1001dc05a4007700f3001dc1df400770425001dc2bac1251) (ReplayFast.packedGroup 3 0x23865c8008e0016002382b98008e1882002383248008e164e0023834b8008e0712002384d48008e16060023831a8008e0c62002382998008e06ea002382988008e133e002383db8008e070a00238011800de0c4e003785d2800de0c560037833b800de1abe0037802a800de0ce60037837f800de00ca00378552800de0abe0037814c800de053602928016c37a4005b070b0016c18f4005b06390016c0084005b066f0016c37ac005b06470016c361c005b06330016c18dc005b063b0016c24ac005b07070016c1bd4005b06db0016c29ec005b0b270016c32e4005b0b3500274008e1bf2002386f48008e0e160023831e8008e0c72002380108008e0cde002386f58008e0c8e002386c38008e0c66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb1000ec227c003b0023000ec0074006f001b001bc2cb4006f0b33001bc189c006f072303874008e0042002383198008e0c6e0023831d8008e1256002383838008e1bf2002386f48008e0e160023831e8008e0c72002383378008e1bd6002383238008e1b0e0023837a8008e0db6002382f28008e043a002380168008e1146002386548008e01c2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66f000ec37ac003b0647000ec361c003b0633000ec18dc003b063b000ec24ac003b0707000ec1bd4003b06db000ec2c0c003b0df9000ec32e4003b05e5000ec063c003b) (ReplayFast.packedGroup 0 0xec37a4003b070b000ec18f4003b0639000ec0084003b))))))
def a7 : List (Nat × Nat) := [(14,0x4980f806002f), (16,0x18d012603e), (20,0x47816c09e04e024c07c036), (22,0xbf024c0fe03e), (25,0x32e95f8220093018007402200e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298383800a6006e00298388800a61bd200298385800a60c7a0029831c800a60cde002986f5800a60c8e002986c3800a60dea0029836d800a61bf2002986c4800a6004600298068800a6043a00298016800a6114600298654800a6031e002986d8800a6113e002980f3800a601ca00298071800a601b60029853d800a6164e00298581800a619720029801c800a60076002986dc800a6159e002986ba800a614fe00298014800fe00a2003f825e800fe12de003f85b1800fe009a06fe801dc00e400770de9001dc37ac00770647001dc1c2c0077063d001dc18e400770021001dc19bc00770d87001dc18cc00770637001dc18ec0077092b001dc1c1c007706f5001dc00dc00770711001dc1464007706db001dc37e400770d89001dc008c007700d1001dc08740077002d001dc228c00770ca9001dc080c007701e7001dc038c0077001d001dc15cc00770c41001dc192400770a7b001dc18d4007708cf001dc0fb4007704bd001dc1ff400770b63001dc26c4007701d90059400e6004200398319800e60c6e0039831d800e6125600398383800e6006e00398388800e61bd200398385800e60c7a0039831c800e60cde003986f5800e60c8e003986c3800e60dea0039836d800e61bf2003986c4800e6004600398068800e6043a00398016800e6114600398654800e6031e003986d8800e6113e00398101800e603ce00398071800e6003a003982b9800e6188200398324800e60c6a0039801c800ee1b72003b833a800ee119e003b8030800ee097a003b8417800ee16c6003b832d800ee121e0d40801cc00dc00730021001cc18cc00730637001cc18ec00730deb001cc37a400730647001cc1c2c0073063d001cc18e40073066f001cc361c0073092b001cc1c1c007306f5001cc1b6c00730df9001cc362400730023001cc03440073018f001cc36c40073089f001cc034c0073021d001cc00b4007308a3001cc0e2c00730b03001cc002c00730cb9001cc0f040073051b001cc15ac00730039001dc0dc400770895001dc209400770c67001dc212c00770569001dc37dc168d00398010800e60c660039831b800e60c7600398385800e61bd60039853d800e619720039853f800e61bd200398323800e60c7a0039831c800e60cde003986c3800e6125600398383800e60dea0039801b800e60e220039828c800e60db6003986fc800e61b1200398011800e601a2003980f3800e601b600398471800e6130200398402826c2006f0de9001bc37ac006f0647001bc0084006f0633001bc18dc006f063b001bc1c2c006f063d001bc18e4006f066f001bc361c006f092b001bc1c1c006f06f5001bc1b6c006f0df9001bc3624006f0023001bc0344006f018f001bc36c4006f089f001bc0874006f002d001bc228c006f0303001bc036c006f038b001bc29ec006f0b03001bc32e4006f03c1001bc18d4006f0631001bc18b4006f056b001bc326c006f0359001bc1bdc006f0069001bc0254006f0091001bc179c006f088f001bc00dc00730039001dc178c00770727001dc270c0077096d04e0400e6006e00398010800e60c660039831b800e60c76003986f5800e61bd200398323800e60e160039831e800e60c7200398337800e61b0e00398495800e60e0e0039837a800e60db6003986fc800e61b1200398011800e601a2003980c7800e61b620039844f800e6043a00398016800e6114600398181800e606b200398034800e60716003981e0800e619360039837b800e60122003982f3800e6111e00398045800e6012a00398654800e601b60039800e800e614f600398005800e619720039801c800ee1b72003b8567800ee14fe003b86b7800ee1afa0dde801cc00dc00730021001cc18cc00730637001cc18ec00730deb001cc37a400730647001cc1c2c0073063d001cc18e40073066f001cc361c0073092b001cc1c1c007306f5001cc1b6c00730df9001cc362400730023001cc03440073018f001cc36c40073089f001cc08740073002d001cc228c00730303001cc0d6400730069001cc0e2c007303c1001cc326c007306f7001cc0244007305e7001cc223c00730ca9001cc007400730635001cc19d400730aad001cc0f9c007308cf001cc0fb40073062b001cc1c8c007304b1001cc3684179900378010800de0c660037831b800de0c7600378495800de0e0e003786f4800de0e160037831e800de0c7200378337800de1bd600378323800de1b0e0037837a800de0db6003786fc800de1b1200378011800de01a20037810e800de005a00378451800de031e003786d8800de113e0037806d800de003a0037831a800de154a00378024800de006e0039864b800e60cea00398150800e60c56003986b880fda0047038b0011c37a40047070b0011c18f4004706390011c00840047066f0011c37ac004706470011c361c004706330011c18dc0047063b0011c24ac004707070011c1bd4004706db0011c37e400470cb90011c0f04004704d30011c136c004707110011c008c00730037001cc227c00730d9f001cc2a0c00730c49001cc179c0073021f001cc02440073002d001cc26ac00730c9b0451400de071600378005800de1bd2003786f5800de0c8e003781e0800de01a600378393800de006e00398556800e60bbe0d50801bc034c006f038b001bc002c006f0de9001bc37ac006f0647001bc0f04006f0573001bc2e6c006f0acf001bc3544006f0dab055f4008e1bd2002383858008e0c7a0023831c8008e0042002383378008e09b2002382698008e071a0023800e8008e07da002385588008e159e0c36800ec37a4003b070b000ec18f4003b0639000ec0084003b066f000ec37ac003b0647000ec361c003b0633000ec18dc003b063b000ec24ac003b0707000ec1bd4003b06db000ec3624003b000b000ec37e4003b03c1000ec00740047038b0011c01fc004700810011c179c004709ab0011c367c004705df0011c323c0047089f0011c32ec004703630011c228c004707110011c00b4004704db0011c087401a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x637001bc18ec006f070b001bc37ac006f0a7b001bc32e4006f0a7f001bc37a4006f0647001bc18f4006f0639001bc19bc006f0d87001bc24ac006f0707001bc1bd4006f0037001dc1c4400770519001dc1b6c00770df9001dc362400770023001dc03440077018f001dc36c40077089f001dc080c007701e7001dc036c007709a9001dc2c0c007703bf001dc2e9400770d71001dc189c0077082f001dc2a140077065b001dc1f04007707c3001dc2b7c00770805001dc13c4136100398010800e60c660039831b800e60c7600398385800e61bd60039853d800e619720039853f800e61bd200398323800e60c7a0039831c800e60cde003986c3800e6125600398383800e60dea0039836d800e61bf2003986c4800e6004600398068800e6031e003986d8800e6113e0039810e800e6005a00398451800e60072003b8014800ee154a003b801b800ee0e22003b828c800ee1952003b8101800ee01b6003b800e800ee1352003b8581800ee0c6a003b8318800ee0a62003b8203800ee0ce6003b8204800ee053e003b85d2800ee1ae2003b8313800ee0ac2003b8542800ee160e003b84f3800ee076e003b81f2800ee0fca003b81ce82dea00730573001cc002c00730de9001cc37ac00730647001cc2e740073038b001cc18cc00730637001cc18ec0073070b001cc18f400730639001cc19bc007303c1001cc022c00730085001cc26ac00730cbb02f3400a6004200298319800a60c6e0029831d800a61256) (ReplayFast.packedGroup 0 0x1bc00e4006f0021001bc18cc006f))))
def a8 : List (Nat × Nat) := [(14,0x24c07c02f), (17,0x4980f807a031), (20,0x4980f8076031), (27,0x5d004980f806201f), (28,0xac04980f806201f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298117800a6154a002985cd800a6071600298044800a60c36002981308179a004f0deb0013c32e4004f070b0013c2c0c004f0a850013c18dc004f063b0013c24ac004f0a7b0013c29fc004f01b10013c2c8c004f04df0013c002c004f0df90013c1484004f051f0013c146c004f0c6f0013c070c004f01c70013c0734004f02090013c1f14004f00310013c00d4004f06530013c26c4004f00f90013c04cc004f05150013c1444004f07d90013c13241825002386548008e003a002386fc8008e1bd2002386f58008e0c8e0023865c8008e0e160023820b8008e11760023820e8008e0832002382048008e1bc6002386c38008e1b12002386c08008e0be2002383198008e1646002380d18008e036e002380458008e019e002380e481eea0043037f0010c007400430de90010c2d04004300bb020b400760016001d86fc800761bd2001d86f5800760c8e001d865c800760782001d8385800760c7a001d831c800760c6a001d8318800760c5a001d8010800760c66001d8337800760c6e001d8581800761b0e001d831d800761256001d8383800761352001d837a800761746001d836d800760046001d82f280076031e001d80e480076043a001d86d880076005a001d844f800761146001d8654800760052001d800e8009e004e002b8315800ae0cee002b8015800de025a00378542800de112a0037801b800ee0cca003b86d2800ee0bce003b8592800ee1356003b81ae800ee1b6a0db6801bc1c2c006f0deb001bc0084006f0633001bc2c0c006f0cb9001bc00a4006f002b001bc2254006f0de9001bc191c006f012d001bc0074006f0637001bc18ec006f092b001bc1c1c006f0df9001bc18f4006f0639001bc19bc006f0d87001bc1bd4006f06db001bc008c006f05e5001bc0874006f002d001bc228c006f018f001bc36c4006f089f001bc0724006f000b001bc14bc006f052d001bc096c006f05b9001bc2234006f05e7001bc37cc006f0b25037b400ae0e16002b831e800ae0c72002b831a800ae0042002b8319800ae0c6e002b831d800ae1256002b8383800ae1bf2002b86f4800ae0cde002b86f5800ae0c8e002b86c3800ae0dea002b836d800ae0046002b82f2800ae043a002b8016800ae1146002b8654800ae004e002b8315800ae0cee002b800e800ae14f6002b865c800ae0052002b853f800ae0406002b806d800ae0f82002b83e1800ae0056003784d8800de11c600378274800de09e200378024800de0e220037826d800de0a3207e48013c0084004f06330013c18dc004f063b0013c1c2c004f0deb0013c29ec004f0cb90013c00a4004f0a7f0013c24ac004f07070013c37e4004f0de90013c18f4004f06390013c19bc004f06470013c361c004f06f50013c1b6c004f00230013c1794004f021d0013c00b4004f08a30013c32a4004f00db0013c26a4004f0b030013c18d4004f05210013c147c004f051b0013c2e94004f06270013c2a14004f07c10013c1f0c004f003b0013c26c4004f003d0013c00dc004f06530013c009c0ced003b8010800ee0c66003b831b800ee0c76003b8385800ee1bd6003b853d800ee1972003b8014800ee14fe003b86fc800ee1bd2003b831e800ee0c72003b8337800ee0c8e003b86c3800ee1256003b8383800ee0dea003b836d800ee0046003b82f2800ee01b6003b8581800ee1352003b85d2800ee0c4e003b8542800ee0f86003b86b8800ee06fe003b810e800ee005a003b8451800ee1952003b80c7800ee1b62003b844f800ee03ce003b86c4800ee0a62003b8402800ee0056003b85e3800ee0a32003b81f4800ee0e22003982b38300a006f0021001bc18cc006f0637001bc18ec006f070b001bc37ac006f0a7b001bc32e4006f0029001bc29fc006f0df9001bc37a4006f063d001bc18e4006f066f001bc191c006f0d87001bc24ac006f0707001bc1bd4006f06db001bc008c006f05e5001bc036c006f07c1001bc0074006f021d001bc00b4006f08a3001bc080c006f08e3001bc13a4006f04f1001bc2a94006f0049001bc0a7c006f0711001bc368c006f051903f2400760042001d8319800760c6e001d831d800760e16001d86f58007614f6001d865c800760052001d853f800761256001d8383800761bf2001d86f4800760c7a001d831c800760cde001d8323800761b0e001d837a800760db6001d8011800760bca001d810e80076005a001d8451800761952001d806d80076003a003784d4800de16060037831a800de0a420037828f800de0a360037833a800de119e00378315800de174a00378313800de150a003783e0800de0f8600378015800de004e003784d8800de007a06528014c0084005306330014c18dc0053063b0014c37ac00530de90014c191c0053070b0014c18f4005306390014c19bc00530d870014c24ac005307070014c1bd4005306db0014c37e4005300230014c17940053018f0014c36c40053089f0014c03540053001d0014c26a400530b030014c32e4005306350014c36e4005306750014c0fdc0053062b0014c1c8c00530ba50014c2f74005306270014c2d2400530b170014c00cc00530a9f0014c0fb4005303e70014c091c1bdd0023800e8008e1bd2002383858008e0c7a0023831c8008e0042002383378008e1bd6002383238008e1b0e002383198008e0c6e0023831d8008e1256002383838008e0dea0023836d8008e1b12002380058008e1bf2002381e08008e0ae6002381c58008e004600298068800a6031e0029810e800a61b6200298016800a6113e00298451800a6173a00298014800de1b72003781fb800de0e46003786b6800de157a0037865d8179a00530029001bc2a94006f0021001bc18cc006f0637001bc18ec006f092b001bc1c1c006f0de9001bc1c2c006f063d001bc18e4006f066f001bc37ac006f0647001bc361c006f06f5001bc1b6c006f0df9001bc3624006f0023001bc0344006f021d001bc00b4006f08a3001bc0074006f0635001bc00e4006f0037001dc18ac00770675001dc0a7c1b55) (ReplayFast.packedGroup 3 0xb930014c0e9400530dab0014c012400530cb90014c1c2c0053063d0014c18e4005305210014c147c0053051b0014c34dc005300230014c02bc0053002f0014c22f40053066f0014c328c005303ff0014c1084005303ef0014c1b54005304250014c16f40053040b0014c18dc0053062f0014c19240053063b0014c18ac0053092b0014c1bfc00530ba50014c1a8c005306270014c00a4005700270015c0ef400570dcb0015c21240057032902ff400a61bd20029800e800a6071e002986f5800a60c8e002986dc800a6195200298010800a61b5600298024800a60ae600298005800a6169e002985c9800a6074a0029869b800a6004600298057800a6081600298290800a60a3e0029828d800a60b7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd690016c2ca4005b0ca30016c0fbc005b040b0016c2714005b0dc50016c09ec005b000f0016c137c005b01ab0016c179c005b07b30016c01b41479002b86f4800ae1bd6002b8323800ae1092002b86e5800ae06520d3e8014c15cc0053000b0014c00740053038f0014c37a400530deb0014c191c00530db90014c32a4005300210014c2d3c0053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x290016c0074005b038f0016c37a4005b0deb0016c191c005b0db90016c32a4005b00210016c36ac005b0df90016c0f04005b070b0016c18f4005b06390016c35ac005b) (ReplayFast.packedGroup 0 0x5b))))))
def a9 : List (Nat × Nat) := [(14,0x12603e), (16,0x5b024c07601f), (17,0x3fc1f80f0056024c0cc036), (19,0x1d58cba57e04982000fa07103701ac0cc030016807c03a016), (20,0x7f82bc126091), (21,0x6af07f83f01e00ee07382ec126081), (22,0x2000ff07c83c415e09303e81ac06000e), (28,0xfd0708274134099)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2383838008e0e220023826f8008e1526002385818008e07fe002383378008e0c5e002383158008e174a002383138008e165a002385528008e0042002386fc8008e099e002386288008e049a0023820f8008e1a7a002386248008e02fa002381038008e0066002384558008e00fa002381db8008e0816002382af82c1a0043000d0010c00740043038f0010c002c00430de90010c37ac004306470010c1c2c0043063d0010c18e4004305730010c0ef4004300210011c32a400470b9d0011c008c004f08bd0013c19bc004f040f0013c105c004f06370013c02fc004f063b0013c0fec004f092b0013c0c14004f07070013c1d04004f073f0013c313c004f0c5302114008e0042002386548008e001a0023800e8008e1bd2002386f58008e0c8e002386c38008e0db6002382098008e015a041a8010c007400430de90010c37ac004306470010c1b640043000f0010c361c004300c3021c4003e001a000f86f48003e081e000f858f8109a001b001d0006c0e3c001b000b0006c37a4001b0deb0006c191c001b070b0006c18f4001b06390006c15cc001b05210006c147c001b051b0006c36e4001b00210006c0034001f06d90007c003c0047066f0011c109c004704230011c02f4004700c10011c352c00470aa50011c105c00470b930011c35cc0047026b0011c17e400470bc90011c16f40047061704e24003e0042000f86f48003e001a000f836c8003e003a000f86f58003e0c8e000f86c38003e018604388006c0084001b0de90006c37ac001b06470006c36e4001b037f0006c0074001b038f0006c37e4001b05710006c15ac001b056f0006c234c001b09130006c1764001b05730006c003c001b06330006c22f4001b00310006c18bc001b0d870006c3624001b00af0006c02a4001b00b70006c25c4001b000d0011c222400470da30011c230400470a870011c228c00470d2b0011c179c004700cf0011c14fc0047054d0011c1c1c004704bb0011c037c00470c750011c2f440047092b0011c0e1400470c3f0011c1bbc124d000f82b58003e1bd6000f86a48003e1972000f86f48003e0c8e000f86dc8003e0042000f86aa8003e003a000f81c78003e0016000f83858003e0c7a000f831c8003e0ae6000f82978003e0c6e000f85938003e0c76000f84958003e1882000f83838003e0c92000f84518003e016e000f805e8003e0182000f834e8003e0cde000f86518003e07de000f85528003e1b56000f820b8003e14fa000f82058003e0bce000f826e8003e0976000f80118003e1ae6000f86498003e0ac6000f85868003e076e000f81a38003e18ea000f85c98003e070a000f81328003e13be000f86158003e138a000f81d98003e001e002780438009e0fd20027810d81f5a00470de90011c007400470deb0011c191c00470db90011c0084004706370011c18ec0047092b0011c1c1c004708a30011c02dc0047038f0011c02f400470dab0011c102c004700c10011c105c00470aa50011c328c004703ef0011c1c2c0047063d0011c18e40047066f0011c2c9c00470cb90011c002c004705730011c3104004706490011c1a74004706630011c15ac00470d490011c3554004705330011c14bc004705310011c1804004707110011c14fc00470c570011c2a1c0047095b0011c2f24004703b30011c2714004707e90011c088c00470c590011c316c1251002186f4800861bd600218323800861b72002181bf80086003a002181c78008600160021865c800860e160021831e800860c72002182b9800861952002180108008e0092002385a78008e1b56002385c98008e074a002380148008e00620023831b8008e164e002380158008e0c76002384958008e18820023837f8008e0e0e002384d48008e0c92002383888008e0046002783378009e1946002781f78009e082e002782058009e138a002783178009e005e002783158009e174a002783138009e005a002784d58009e0d46002780468009a005b0de90016c00a4005b070b0016c18f4005b06390016c37ac005b06470016c36e4005b0ca90016c0084005b00490016c0074005b038f0016c36ac005b05730016c002c005b0b4f0016c2e4c005b03a50016c0dfc005b00310016c00ac005b00230016c2714005b040b0016c18dc005b063b0016c24ac005b07070016c1c44005b0b270016c1bfc005b0cb90016c2c0c005b08950016c2e6c005b03c10016c00dc005b0c1d0016c2ca4005b038b0016400de1bd60037865c800de0e160037858b800de164e0037831b800de0c760037837f800de125600378383800de0e22003780d5800de1bd200378651800de07de0037826f800de001e003786fc800de0c8e003781e0800de0dfa0037837a800de006a003781c5800de010e003782f3800de19760037820f800de1a7a00378624800de040e06a4801ac06ac006b07b3001ac01b4006b01fb001ac1d5c006b051303f34008e06fe002386548008e00620023831b8008e0c76002384958008e0e0e002383888008e0ae6002386208008e0c92002386f58008e0e16002385938008e0016002383318008e0042002385528008e003a002381c78008e1bf2002386f48008e0c8e002382b78008e1b0e002386c48008e015e002386c08008e0dfa0023837a8008e158e002382048008e004600358067800d6192200358101800d6113e003584ce800d60606003581ae836fa0063001d0018c37a4006306330018c2fcc1179002b81de800ae0052002b82b9800ae0016002b800e800ae071e002b86f4800ae1bd6002b8323800ae1b72002b8654800ae0042002b85a7800ae1726002b81d2800ae1b56002b8024800ae154a002b85cd800ae1972002b81e0800ae0e16002b831b800ae1606002b8593800ae0c76002b844a800ae1256002b837f800ae0e0e002b8388800ae005600318018800d61652003581c5800b200630deb0018c0f040063000b0018c146c00630de90018c191c0063056b0018c1b14006307110018c1bd4006306db0018c08a40063041f0018c37dc02b9) (ReplayFast.packedGroup 3 0x2385818008e14f6002383178008e0c92002386548008e173a0023831d8008e0c560023820b8008e1256002385d28008e017e002386068008e0c4e002381fd8008e165a002381828008e134e002384e28008e162e00238011800a6084600298013800a6189e002984bc800a60e820029820f800a6183a00298551800a61542002984d5800a602fa002980e782c4a004f073f0013c0cf40ef9002386f48008e117a002386f58008e1972002383858008e0c7a0023831c8008e003a002381c78008e0c8e002380078008e001a002382078008e19520023820b8008e017e002381fd8008e060a002384d38008e138a0023858b8008e1946002381f78008e01720023864b8008e0c6e0023831d8008e1256))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf83238003e1972000f83858003e0c7a000f831c8003e0ae6000f845e8003e0cde000f86518003e07fe000f82108003e07de000f836a8003e081e000f80078008e0c6e) (ReplayFast.packedGroup 0 0xf80108003e001a000f800e8003e071e000f80058003e1bf2000f86f48003e1bd6))))
def a10 : List (Nat × Nat) := [(6,0x15e093), (7,0x126040), (16,0x126081), (19,0x1fe0fa07c83b81bc0be), (26,0x4001f40e806b02800f006002d010004401c00c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd847e8003614ea000d8488800360f6a000d848f80036091e000d825080036001a001d833f80076098e001d83ea800760fa6001d8280820d2001f000b0007c232c001f062d0007c0f14001f03d30007c1964001f0ba3031440036030a000d80be8003602fe000d8268800360006000d847e8003614ea000d83da800360f62000d83d780036123e000d82508003602aa08e08005c1c2c0017063d0005c18e4001706350005c37a400170deb0005c32e4001706470005c37e40017001d0005c0e3c0017000d0005c00840017000f0005c3624001700230005c00a40017002b0005c35840017002d0005c002c005f0dc50017c00bc006308b90018c0ff4006306750018c1054006304110018c0f1c006306330018c18ac00630a270018c02c400630d9f0018c2c0c00630c910018c312400630ba50018c176c006305e70018c063c0063021f0018c05f4006306270018c153400630d970018c2d240063000303da400be0056002f86f5800be0016002f86e2800be005a002f8014800be1ac2002f86f4800be0c8e002f800e800be071e002f8007800be001a002f84b1800be113a002f8549800be190a002f8552800be1b0e002f8010800be1bf2002f865c800be077e002f82ec800be015a002f805a800be18ba002f8543800be0792002f85e7800be1b36002f829f800be0a9a002f800d800be0bce002f857f800be1872002f83c9800be17a2002f8630800be0006002f863b800be02fa07b48005c00b400170deb0005c00a40017002b0005c35840017000f0005c00340017001d0005c258c0017089d0005c321400170aa50005c008c00170de90005c191c00170d870005c00840017038f0005c37e400170cb90005c15c40017056b0005c15bc001708d30005c244c001705d90005c14bc001705310005c269c001706950005c2bc400170d9b0005c179c0017000b0017c00bc006300b50018c379400630bd10018c2f3c006309cb0018c056400630c9d0018c2dfc006301cf03f0400be001a002f800e800be071e002f8007800be0052002f8642800be1bd6002f84b1800be113a002f84d3800be15e2002f8376800be154a002f86f4800be0c8e002f86c3800be1b36002f82ed800be0a7e002f861c800be070e002f8549800be0486002f8016800be0056002f8011800be1b12002f8010800be1bf2002f8298800be0822002f81f6800be14aa002f826c83242001705730005c002c005f001d0017c0034005f000f0017c00a4005f0c850017c0e3c005f0deb0017c258c005f089d0017c269c005f0af10017c1bb4005f0aa50017c37a4005f06470017c361c005f0d9b0017c176c005f053f0017c2bfc005f0b450017c2e4c005f0c390017c32e4005f02d50017c0b5c005f022d0017c0f04005f02850017c3384005f0309055b400b60056002d800e800b6001a002d8007800b60052002d8642800b6154a002d81c7800b60016002d86f4800b61bd6002d8323800b60782002d8385800b60c7a002d831c800b60c6a002d82b9800b60a36002d82b5800b60716002d8038800b60cea002d820a800b60822002d8513800b60162002d86cf800b60bb6002d82f3800b616fa002d829f800b60a82002d8560800b6157a002d857f800b6168a002d84f0800b60bbe002d8362800b619c2002d85c9800b6061205688015c003c005700290015c00340057001d0015c258c0057089d0015c321400570aa50015c0e3c0057000b0015c37a400570deb0015c191c00570cb90015c0f040057052f0015c14c4005700d30015c1c8c0057079f0015c0b6c0057002b0016c0e2c005b0d6d0016c2ad4005b0d510016c157c0c01002b8007800ae0052002b8006800ae003a002b84b1800ae113a002b8297800ae0a62002b81c7800ae0f3e002b81b8800ae1bd2002b86f5800ae0c8e002b8549800ae048e002b8126800ae0e46002b8642800ae154a002b86c4800ae1b0e002b8010800ae1bf2002b865c800ae0056002d8319800b60c5e002d845c800b6146a002d8315800b6016a002d86cd800b617ba002d85ea800b61796002d8451800b60bce002d826c800b60e0e002d8001800b61256002d85ac8362a0057000f0015c00a40057000d0015c0074005709630015c22740057052f0015c14c40057038f0015c1e7c005703710015c37a400570deb0015c191c00570a930015c091c0057024d0015c1c8c00570d890015c008400570df90015c32e40057070b0015c18dc0057063b0015c24ac005707070015c228c005700b50015c0f1c005703ed0015c2c5c00570c470015c1364005700d50067400a61bd2002986f5800a60c8e00298007800a61b1200298010800a6001a0029800e800a6071e002986fc800a6197200298385800a60c7a0029831c800a60c6a00298297800a60a6200298654800a61b0200298574800a6146a00298571800a615e200298315800a60c66002985e6800a60c6e002984d3800a61526002983f9800a60c76002985ee800a606e20029858b800a60052002b844f800ae049a002b8123800ae0056002d8067800b601aa0c468015c003c0057000d0015c007400570ca90015c28d4005706330015c18dc0057063b0015c00a40057089f0015c0e3c00570af10015c1c2c0057063d0015c18e4005706350015c2b8c00570ae90015c18ac00570bcd0015c269c005705730015c002c00570de90015c37ac005706470015c2e74005703c10015c0e2c00570d6d0015c2af400570cbb02f3400a6003a002981c7800a6001e00298006800a6195200298578800a60e160029831e800a60c720029831a800a615c600298574800a60c56002985e6800a6134e0029851a800a60c66002986f4800a61bd600298323800a61b0200298011800a61b1200298010800a61bf2002986cf800a619220029855e8179a00470de90011c37ac004706470011c003c00470d870011c00340047001d0011c15c40047056b0011c15bc004708d30011c244c004705730011c10dc004704130011c192c004700ad0011c02d4004706510011c32a40835) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x185000ec07ac003b000d000ec1c54003b03e1000ec0f8c003b0bdd000ec24fc003b03df000ec003c003b0159000ec2824003b062b000ec189c003b0649000ec37b4003b03db000ec19d4003b0719000ec17cc003b05cf000ec18d4003b09b5000ec18e4003b0c25000ec335c003b063d000ec1b1c003b001d0011c241c00470a6b0011c0ddc004706250011c0084004705490011c191c004705c90011c2ec400470bf70011c1d940047024103c9400860a6e00218146800860522002185c58008607660021819d800860702002185a882852003b04c5000ec132c003b00cf000ec34a4003b0549000ec0ecc003b01d3000ec0a34003b0239045b40036030a000d80be8003602fe000d8268800360006) (ReplayFast.packedGroup 2 0x4706390011c18f4004703c10011c0efc004705cb0011c2a6c00470cd90011c057c1499001d80bb800761172001d8319800760c6e001d831d80076003a002383f08008e1012002380ac8008e0c9a002382448008e11f6002382e78008e1426048a800ec002c003b0177000ec1344003b0537000ec0efc003b018f000ec05fc003b))))
def a11 : List (Nat × Nat) := [(5,0x93), (6,0x2c2061028013c08a04101b00c005c0290100078032011), (7,0x555057024005c010), (14,0xe283f81f00e005f02ec16e0ae04f826012008003f81840a004f02080d806002e014808003c019), (16,0x75638187142f012807f03e01c80be05d82e016e09f04b021c10007903200d8060029), (17,0x32f87142c00f804001e40c205e0280104040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc270019c1bb4006705490019c0cfc006703530019c32fc00670b930019c160c006707170019c30ac0067053d0019c166c00670a8f03ad400c6027a003184a9800c60d8e0031847d800c60fc20031856e800c615de003181cc800c602a200318326800c60c7e0031845b800c60aaa0031819582e0a005f013d0017c254c005f06c70017c23ec005f0a490017c2984005f01950017c172c005f08090017c2b74005f0aef0017c293c005f039d0017c2704005f0b530017c271c005f02d304b4400b6026a002d80ca800b60f66002d80918172a0057000b0015c1ce400570bbf0015c08fc0ae900298005800a617620bfa800fc002c003f0639000fc2314003f0643000fc2bcc003f0afb000fc18f4003f06b3000fc0e3c003f0bb3000fc1914003f00b1000fc2ec4003f05c9000fc0eec003f037f000fc007c00530aed0014c2b9c005304550014c18ac00530bfb0014c2f6c005302510014c30ec1275001f80058007e0c72001f84628007e0c86001f85798007e15f6001f831e8007e0d66001f81c78007e1766001f83228007e0162001f80558007e019a001f80648007e1762001f82e48007e184a001f81dd8007e0a92001f84208007e17ee001f81288007e0d72001f849d8007e028e001f84758007e003e00298221800a618760456800fc002c003f0a6f000fc2be4003f0639000fc18f4003f06c7000fc198c003f08fb000fc2524003f06b3000fc2bcc003f0c25000fc1974003f0537000fc007c005305cb0014c0614005301eb0014c081c005300210014c15d40053023f0014c0094005309750014c0a540053063f0014c0edc005305b10014c1dfc005301a9032a400860a6e002181c1800860c720021831e800860d8e0021847d800861292002185378008615f2002184ec800860472002183268008605220021801082212003f015f000fc05b4003f016b000fc22fc003f0025022e400760016001d81fa800761196001d83168007608be001d85d0800760c4e001d832b8007606da001d824a800760006001d849c80076003e001d831280076137a001d8253800760466001d841180076089a001d80b682a020003000b0000c1344000303c10000c0efc000308cb0000c18b4000301770000c0074000300010014c11c40053045f0014c0f3c00530ba10014c2f34005304730014c0fd4005306490014c189c0053062b0014c195c005306750014c18d4005306390014c2bec00530af90014c29bc0053063d0014c1b1c0053069d0014c00a400570a4d0015c03a4005700070015c2434005709a10015c2924005700d50015c016c0057017d0015c0f0c005707e10015c033c005701070015c130c0fa9002981df800a619ae00298486800a6120a0029809a800a602fa002982e5800a60fc2002980af800a6022e0029867a800a609c60132800ec050c003b013d000ec04dc003b03db000ec173c07b9000180058000602ee00018268800060a6e000181e0800060002001d81bc800760462001d82a680076108a001d8146800760522001d81c080076110a001d82d1800760a4e001d8291800760a3a001d831180076003a002980c7800a602fa002980c2800a60052002b8067800ae107e002b8125800ae0aee0a0a8014c002c005304d10014c0efc00530a2d0014c232c0053062d0014c130c005304db0014c135c005304d90014c21dc0053045d0014c271c00530bcb0014c1b0c005304530014c116400530be70014c33ec005305cf0014c24141369001d8005800760a9a001d8118800760c46001d81e080076077e001d851c800760b96001d83f0800760732001d83d1800760ea2001d8323800760aee001d82e4800761246001d811f800760aea001d81cb8007613b2001d80048007602ae001d800e800a61a66002980af83062003b03c1000ec0efc003b08b9000ec18cc003b0a4d000ec24a4003b0635000ec3064003b0675000ec058c003b062b05e540026117200098319800260c6e0009831d800260c9a0009822d8002611f6000980b1822b20003000b0000c05dc000305370000c22e4000306330000c0074000309570000c2764000300010004c1f84001300090014c00a4005705750015c0e6c0057002b0016c2f54005b04470016c18ac005b05cf0016c19d4005b04450016c18d4005b0151067a400ae077e002b80bb800ae1472002b848b800ae1012002b8476824a2005303c10014c0efc005302b30014c0ac4005304470014c2024090d000980058002602ee000982e5800260dc2000981e080026077e0009845c800260c66000982da800261402000980af80026001200298012800a60aea0029845f800a614ae00298158800a60cd60029848b81112004b05630012c08fc004b0349014a40026117200098319800260c6e0009831d800260c7e000982258002611f60a128000c002c000309d90000c255c000301770000c0f04000303bf0000c05fc0003017d0000c0644000301950000c00a40003000d0000c1c5400030bdd0000c0f7c0003000f0000c15d40003062b0000c19240003039b0000c19d4000306350000c18e400030afb0000c2be400030a6f0000c33d40003063d0000c0554000306c70000c1a74000300090000c293400030cd70000c00ac000300010012c00940f29002b8005800ae13b2002b82ba800ae047e002b82a7800ae0a6e002b835a800ae0c4a002b8087800ae046e002b848c800ae0522002b850a800ae0a4e002b807b800ae0eca002b82e4804c2001303c10004c0efc001300e90004c2774001300090015c03bc005707ed0015c18940057019b0015c08dc00570919050a400a60782002981df800a6119600298316800a617a6002985ea800a61382002984ff800a6121200298315800a611fa002984c4800a612360029833a800a6149a0634800ec05dc003b03c1000ec0efc003b08cb000ec18b4003b001d0014c2f4c005304490014c2f54005309c10014c18ac005306750014c18d400530afb0014c008c0053017d0014c23f4005309a10014c2424005300070014c246c1499) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b82d4800ee15ce003b813e800ee0d6e003b85b5800ee0e92003b85cc800ee118e003b860b800ee05d2003b8462800ee1276003b84a9800ee02c20ad2801bc002c006f0639001bc18f4006f06b3001bc2be4006f0b9f001bc2bcc006f0c25001bc0f04006f03bf001bc1b1c006f08fb001bc1d04006f0779001bc0e7c006f06e7001bc1834006f0579001bc0edc006f093b001bc2314006f0037001dc231c00770a4d001dc04dc00770dc9001dc19340077030f03c0400de11ae003780b0800de073e00378363800de11f60037809e800de15de0037856b800de040e00378326800de0fca003781d8834420067000b0019c0e3c006708830019c0f040067031b0019c159400670c110019c2bc40067) (ReplayFast.packedGroup 2 0xee0016003b831c800ee0c7a003b8441800ee184a003b846b800ee0d66003b857c800ee173e003b8063800ee019a003b8065800ee071e003b857d800ee0782003b8363800ee11f6003b81d9800ee0672003b8195800ee0b02003b819a800ee0c9a003b839f800ee1726003b81a6800ee0b62))))
def a12 : List (Nat × Nat) := [(0,0xe283f81c00be05d82dc15c0a804802000fe061027810406c03001700a404001e), (4,0xf805702700f006102e81580a802e), (14,0x8e030416e0ae04f02100c204d01700a404001e008803c012004), (15,0x32f871415c09f03f813809a03f01700a4040011), (16,0x32f87142f012807f035c17c0bb05c02dc15c09f04000d8060029), (18,0x3f41b60be05d82c813e03a), (20,0xf206f035019e0be05d828013e084), (21,0xf206f035017c0bb050027c11c084), (22,0x53c10006102f014009a045018008002200e), (23,0xd625d2067033418a0c104802000dc064030815009e04902280c004000e), (24,0x35885802000ff06a030410006102a013c092020), (25,0x10007f83f41e40f107703901a80cd06082b808203f), (27,0x65f0e284001fe0f6078835c17c0b804001f4078020), (29,0xcbe10007f83dc1e20d706081f408203f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581568001605560005849d8001600920005853680016008e000581e1800160096000581c88001602ae000584f480016033a0005862180016182e000580f68001603d6000580f4800160b9a000584cc800160b8200058696800160d4e000582858001612860005846b80016117e0005867a800160caa000581d2800160a06000583b88001602ea000581a58001612b2000583f6800160efa000581728001606da0005840d8001617ee000585f8800161196000581e780016089a0005831680016000a004f8395826f20097000b0025c220c009703c10025c0efc009700cb0025c0324009700cd0025c00dc009706390025c18f4009706c70025c23ec009706410025c0e3c009700c50025c031c009703af0025c0ee400970a470025c00f40097035f0025c011c009703c30025c24ec00970a6d0025c1934009705190025c0124009702ab0025c0ab400970af30025c29bc00970af90025c309400970afb0025c2524009706b30025c231c00970a4d0025c173c00970bf50025c303c0097016b0025c06bc009709850025c1a9c00970a890025c0824009702070025c1704009707ff0025c1f74009701970025c1a7c009708b70025c23b4009701590025c28540097056d0025c1b7c00970b5f0025c05c4009707670025c2fb4009700290025c0dbc009708cb0025c0f3c0097043b0025c18b4009700110025c25a413750047831c8011e0c7a0047849d8011e075e004785378011e15f2004786128011e0782004781df8011e15ca004785228011e07260a4c801ec002c007b0639001ec18f4007b06c7001ec23ec007b064d001ec1464007b0af3001ec2be4007b0045001ec24ec007b0049001ec1d04007b073f001ec011c007b03b3001ec0edc007b0baf001ec00f4118900498005801260c720049831e801261276004981d78012615e6004985378012615f200498612801260782004981df801260d66004981cf801260c1a004984c28012615ca0a4c8023c29b4008f06390023c18f4008f06c70023c23ec008f064d0023c1464008f0af30023c29bc008f0af90023c3094008f03c10023c0efc008f09490023c1d04008f073f0023c0ecc008f03b70023c011c00930a4d0024c21cc00930ad70024c082c009301610024c304c009308d70024c0e941035004781d98011e0a32004784a48011e0d8e004784058011e02d6004780d78011e1336004785b48011e09c2004780cb8011e116e0047819a82852008b000b0022c18e4008b063d0022c1b1c008b08fb0022c1934008b03b90022c2bcc008b03c10022c0efc008b06b30022c1b9c008b07410022c1cfc008b03b30022c0edc008b003d0022c2314008b00450023c231c008f0a4d0023c173c008f0ae10023c06bc008f0399034c401160016004581d9801160c720045831e801160d8e0045847d801160c9a0045828c8011615e6004583598011607220045843980116182e0045810580116101a00458171801161156004585ba80116073a004582ba801160af60796801ec1464007b0a6f001ec2be4007b03c1001ec0efc007b0639001ec18f4007b0949001ec1b1c007b06a3001ec00f4008b0a150022c065c008b0c090022c1f3c008b0a4d0022c07b40083013f0525400f60c72003d831e800f60d8e003d84a4800f614de003d8351800f60a32003d857c800f60cc6003d81e0800f6077e003d82c7800f6074a003d832a800f61286003d8609800f60412003d8605800f61bc20a4c801bc002c006f0639001bc18f4006f06c7001bc23ec006f0641001bc0e3c006f0883001bc2bcc006f0af9001bc2bec006f03c1001bc1acc006f0c05001bc2544006f0b9f001bc00dc007b0575001ec00ec007b0041001ec00f4008b093b0022c1b9c008b073f0022c0d3c008b034b0022c2e4c008b05990022c0cdc008b0ae70022c09f4008b07470022c1e9c008b02cf0022c0bac182d00418005801060c7a0041835980106173e0041801d801060aea00418462801061a46004185d7801060c1a004183628010610360041839f801060b42004182c580b7a007b000b001ec18e4007b063d001ec1acc007b0883001ec2be4007b0b9f001ec00dc007b0af3001ec0e3c007b003b001ec00f4008303b30020c3094008308b70020c0ee4008300c70020c0334008300c90020c032c00830a6f0020c0f04008306c70020c23ec008309490020c05cc0083003f0020c193400830bad0020c297c0083032d0020c0ca400830af10020c2e4c00830a150020c09f400830d190020c03dc008300410022c0114008f08c70023c305c008f0aef0023c0544008f03170023c3434008f0dc70023c05f4008f01850023c0644008f08610023c30c4008f03a70023c1fb4008f00470024c0294009300af0024c025c009303d10024c23c408c9004783748011e008e0049800380126003204628023c1ba4008f0d010023c11f4008f00a902314011616d600458472801161a3a0045815e801160582004585c4801160a8a09e28020c0e540083013d0020c2394118d003f80b9800fe0782003f81df800fe0a32003f80a9800fe0d56003f8408800fe02d6003f809e82932007b000b001ec0ecc007b0639001ec18f4007b06b3001ec220c007b0af3001ec15d4007b039b001ec3094007b08b7001ec031c007b00cd001ec032c007b0afb001ec0f04007b06c7001ec23ec007b0555001ec1524007b02a5001ec1934007b0519001ec206c007b0599001ec1e9c007b0bc5001ec1d1c007b08c5001ec0e54007b02cf001ec305c007b02eb001ec24ec007b0173001ec30641021003b8005800ee0e82003b865f81de2006f000b001bc18e4006f063d001bc1acc006f0883001bc2be4006f0b9f001bc0314006f00cd001bc032c006f038f001bc2bcc006f0c25001bc0f04006f03bf001bc1b1c006f08fb001bc235c006f003b001bc1d04006f0779001bc00dc007b039f001ec1b9c007b060d001ec0edc007b0555001ec24ec007b08c5001ec1934007b0161001ec22ac007b0207001ec172c007b06ad001ec04dc1499) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d8023800f606be003d8373800f6007a004985268012602720049856c801261616004980b28012604120049867a8012615be0049863980126076e0049850a801260b3a073c801ec1464007b0949001ec1b1c007b0041001ec0674007b01ed001ec0824007b0b5d001ec1f3c007b08ed001ec0ecc007b0b5b001ec1cf4007b01a3001ec16b40ca900058005800160c720005831e800160d8e0005847d80016006e000581d78001607720005806480016019600058523800160c9a0005828c800160c820005806380016018a0005806680016071e000584418001614de0005857c800160cc60005857980016184a0005832e8001615f6000581e080016077e000584a4800160d660005801e8001606be) (ReplayFast.packedGroup 2 0x160016000581dc80016018e0005806280016019a00058064800160196000581c780016110600058537800160c720005831e800160d8e0005857c800160cc60005857980016184a000581e080016077e0005847d80016129200058359800160c820005801b80016075e00058523800160c9a00058002800f6075a003d85ce800f6118a))))
def a13 : List (Nat × Nat) := [(2,0xcbe0c103f01f408203f), (29,0x4001fe0f607703581a80be), (31,0x197c38a08003e81e40ec06102b813c070020), (32,0xeac7030b802000fa071032013c092030), (34,0x197c38a10007f83e01dc0e106082f810007d03880f0070030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab0028c02dc00a300c70028c031400a300cd0028c0e3c00a30a6f0028c309400a30afb0028c0f0400a303bf0028c252400a306c70028c014c00a30051002bc252c00af0a15002bc07bc00af07e7002bc2da400af0205002bc082c00af03b3002bc074c00af0215002bc2b4400af08b7002bc23b400af0399002bc03fc00af015b002bc040400af0055002bc25f400af0301002bc231400af011100984015605d20055844180156054e005581288015604b2005581548015604ba0055802480156102a0055821d80156087e0055821e80156063e0b8e8028c014c00a308830028c0e4400a30c170028c18e400a3063d0028c00dc00a309510028c0ba400a3036b0028c146400a303b50028c001400a300b10028c0eec00a300c70028c031400a300cd0028c0e3c00a30a6f0028c1b1c00a30af90028c198c00a30af30028c309400a3065d0028c1acc00a303a50028c074400a30b930028c21cc00a30b690028c0c5c00a3020b0028c084400a301f10028c1a9400a308d70028c22fc00a30cf50028c0e7400a30cdd0028c1a3c00a300f50028c281c00a3086d0028c0e0400a303770028c014400ab0c2b002ac094400ab02a9002ac28a400ab0bbb03a44014e0016005384418014e07220053860b8014e0c720053831e8014e006e005384a88014e05d2005381b58014e0a32005381da8014e000a0053805a8014e0162005380558014e016e005381dd8014e018e005380628014e019a005381c78014e14de005383638014e15f2005383318014e15e6005386128014e0cba005383598014e0756005380278014e074a005380e88014e1726005384398014e0442005381058014e008e0053846b8014e117e0053867a8014e19ba005384a08014e0d1e0053807a8014e140e005381c08014e00a2005381288014e0552005383a48014e1776005382d68014e0b5e005382378014e1486046c8028c002c00a302210028c02c400a300ab0028c02dc00a303bb0028c033400a3038f0028c252400a306b30028c1e6400a306bd0028c0e7c00a306dd0028c162400a305530028c1fa400a3086d0028c0ddc00a3028b0028c28a400a30c57023a4013e0016004f81d58013e05d2004f81b58013e018e004f80668013e0192004f80658013e1106004f81e08013e1292004f83638013e0d66004f850a8013e0e12004f80248013e050e004f81418013e04fa004f81548013e1196004f82338013e08ee004f83398013e0dba004f861f8013e17aa004f83cc8013e12fa004f8178825020093036b0024c1d24009305970357400de001600378002800de077200378062800de019a00378064800de019600378441800de14de0037857c800de184a003781e0800de077e0037831c800de0c7a00378363800de11f6003784a4800de075e00378498800de148e00378326800de0a320037801b801261276004985368012613f6004984758012614220049852680126039e0aee801bc002c006f0639001bc00dc009308c50024c18f4009306c70024c23ec009303af0024c0ee4009300c90024c032c00930a470024c1934009309490024c0014009308830024c29bc009309310024c02d4009300b10024c02ac009300b70024c0eec009300c70024c0314009300cd0024c0e3c00930af30024c2be400930c250024c2bec009303c10024c0efc009306b30024c1b94009300490027c231c009f0a4d0027c173c009f02e70027c06bc009f004b0027c088c009f02090027c32d4009f0b090027c1eec009f019f0027c065c009f069f0027c046c009f01150027c2854009f03a90027c07bc009f086b0027c0e14009f00510027c074c009f02150027c22dc009f08ed0027c21a4009f056d0027c0bbc009f037b0027c1854009f08190027c16dc009f0af70027c0ab4009f02ab0027c2f0c009f004f0029c1c4c08e9005180058014605ce00518441801460b9e00518359801460dca005183638014611f6005181d78014607720051806480146019600518523801460c9a0051805a80146016e0051806380146018a0051806680146071e0051834c801460fd2005181cc8014609c2005182db80146116e005182b6801460c2a005183b480146055a0051815580146176a00518027801461736005185cc81ada009f000b0027c0f3c009f04610027c2e9c0fe9004b828c8012e1292004b83638012e1262004b850f8012e15be004b84f78012e0236004b84c88012e0d3e004b85088012e03da07ce8024c002c009308830024c2bcc009306390024c18f4009306b30024c00dc009308c50024c1b94009306c70024c23ec009303af0024c0ee4009300c90024c032c00930a470024c1934009309490024c001400930a6f0024c24c4009300b50024c02c4009300ab0024c02dc009300c70024c0314009300cd0024c0e3c00930af90024c198c00930c250024c197400930afb0024c0efc009303910024c305c009302e30024c00f4009309330024c25ac009301010024c068c009309430024c2794009306550024c0e94009301d10024c08840093020b0024c0b24009300470024c235c009308bf0024c28fc00930b750024c2e6c009305ad0024c16bc0093025d0024c32f40093046f0024c290c08d9004780f88011e0c3e0047827381fa2007b0519001ec07b4007b0209001ec21cc007b09ef001ec07441a5d00378005800de0c720037831e800de0d8e0037847d800de075e003781dc800de019200378065800de148e00378326800de0a3200378002800de018e00378062800de019a00378441800de14de003781e0800de077e003784a4800de006e003d8526800f60082003d80ce800f603da003d8104800f60f9e003d84f7800f603a20d2e801bc002c006f0639001bc18f4006f06c7001bc23ec006f03af001bc0ee4006f00c9001bc032c006f0a47001bc1934006f0519001bc2524006f0005001bc220c006f0a6f001bc24c4006f00c7001bc0314006f00cd001bc2be4006f0b85001bc04e4006f0ad9001bc2c2c006f0165001bc0824006f0cf5001bc31cc1515) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5180288014e074e005380848014e0342005380838014e03320053866f8014e142a005380278014e03de005383f38014e03fa005381058014e10e6005381d98014e03a60053845b8014e00a6005581288015604b2005581548015600aa005783a38015e1086005785dd8113200a702e90029c0dac00a70053002bc1e6400af097d002bc0b4400af057d002bc012400af075b002bc17ac00af0287002bc167c00af0c2b023c4014e0016005381748014e06d60053836e8014e0af2005382e18014e0fee00488028c18e400a3063d0028c00dc00a309510028c0dac00a308830028c0e4400a30c170028c0ee400a30af30028c2be400a303b50028c204c00a305190028c001400a300b50028c02c400a3) (ReplayFast.packedGroup 2 0x5184418014607220051860b801460772005185798014615f2005181da8014610260051828c801460c720051831e80146006e005184a880146000a0051805a8014601620051805580146016e0051806380146018a0051806680146071e0051853780146184a0051857d801460782005181df80146129200518363801460d66005181b58014605d2))))
def a14 : List (Nat × Nat) := [(27,0xcbe0c103e81c408203f), (30,0x197c38a17104001fc0fa0790388124078038), (35,0x2fc17c04001fc0fa07903b01b80b603c), (36,0x3c41d80e707083401820b0), (37,0x6b10be03901a808003f81f40f2071032015009a04502080f0070030), (39,0x6b107883901c20d406683040fa07903681980c804902080fc05c01e), (40,0x65f07083040fa079037012408203f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b0030c24ec00c3036b0030c0bac00c300610031c09f400c70bbb0031c1d2400c707470031c0eac00c703a70031c0c2400c70b930031c285400c705ab0031c1aec00c701d10031c016400c703810031c2da400c707cf0031c231400c708710031c07c400c700f7067a4018600160061802880186118e0061831c801860c7a0061801b8018612a20061844180186077e0061857d80186184a0061857c8018614de0061857980186071e0061806580186019a0061806280186018e0061800280186016e006180558018601620061805a801860782006185268018600b60061849d8018605d6006181b58018619ae006182e7801860776006181dc80186128e006184a2801860d6600618031801861752006184628018611aa006180308019e00ca006784648019e08de0067833a8019e04a20067836e8019e0c560067859d8019e0e9a006784438019e10fa0067802e8019e174a006785ea8019e1796006782c38019e0732006781778019e0c4e006782588019e1a06006782dd8019e116e0067832b8019e0c4a006781bb8019e03a60067807c8019e10ce0a6a8032c0e3c00cb00650033c2bc400cf068d05214018e00a2006384638018e0c720063831e8018e006e006384a88018e1106006381df8018e15f6006386128018e15f2006385378018e15e6006381c78018e0196006380668018e018a006380638018e000a0063805b8018e0156006380588018e016a006381e08018e149a0063802d8018e1276006381758018e06d6006381dd8018e07720063832e8018e0d660063802f8018e118a0063846a8018e00c2006380318019e0aba006780328019e15e20067829b8019e1486006785118019e0532006781db8019e117e006781bd8019e15be006780b28019e021608688032c157400cb08830032c173c00cb038f0032c21f400cb005d0032c288c00cb05370032c28a400cb02510032c08fc00cb0d03050d4018e0016006381758018e06d6006380668018e0196006384418018e0782006384648018e08de0063833a8018e04a20063836e8018e0c56006383a68018e110e0063843e8018e17aa006385e58018e0586006382588018e109e006385b68120200c3000b0030c014400c308c70030c18e400c3063d0030c00dc00c309510030c220c00c303bf0030c2bec00c30c250030c2be400c30a6f0030c2bcc00c3038f0030c032c00c300cd0030c031400c300c70030c001400c300b70030c02ac00c300b10030c02d400c303c10030c293400c3005b0030c24ec00c302eb0030c0dac00c305cf0030c0ee400c306b30030c018400c7046f0031c094400c706dd0031c2cec00c7005d0031c161c00c70d030031c1ce400c7052905ca4018600160061802880186118e0061831c801860c7a0061801b8018612a20061844180186077e0061857d80186184a0061857c8018614de0061857980186071e0061806580186019a0061806280186018e0061800280186016e006180558018601620061805a801860782006185268018600b60061849d8018605d6006181b5801860b9e006181dc801860d66006180308018e0aea0063802e8018e0b06006382c08018e15e2006382a48018e0a6e028c8030c002c00c3055d0030c18e400c3063d0030c220c00c303bf0030c2bec00c30c250030c2be400c30a6f0030c2bcc00c3038f0030c032c00c300cd0030c031400c300c70030c001400c300b70030c02ac00c300b10030c02d400c300370030c254400c303c10030c014400c30a4d0030c016c00c3093b0030c231c00c303bb0030c0e6c00c3056d0030c33d400c301d30030c018400c70cbf0031c162400c70af10031c14dc052900618005801860736006182ae8018605d6006181b580186071e006183598018610fa006180308018e04a20063811f8018e0056006386818018e0a520b948030c002c00c308cb0030c18b400c3036b0030c146400c300c50030c033400c300c90030c032c00c3038f0030c220c00c303bf0030c251c00c309450030c2f3400c3043b0030c2e8400c3046d0030c29a400c306270030c152400c309d30030c195c00c301df0030c079400c3020b0030c247400c308e70030c25dc00c30cc30030c097c055d005f80058017e1106005f82e78017e071e005f81e08017e077e005f81e18017e0dca005f85fe8017e1762005f85108017e08da005f82ae8017e0a6e005f82a48017e00ba005f84ba8017e0a52005f85ca8017e0a4a005f829380a4200bb000b002ec15d400bb02ef030a4016e0016005b81da8016e0776005b81dc8016e0c7a005b83598016e11d6005b80b58016e00ae005b86e48016e15be005b809b8016e028e005b808e8016e022a005b81118016e040e005b84628016e0fd2005b83ef8016e1752005b80e88016e03a6005b860c8016e1296005b845b8016e0736005b84348016e0752005b84358016e1032005b81bd8016e070a005b857b8016e00b2005b82378016e07b2005b82428016e04720994802cc002c00b3027d002cc2e640d6d005784758015e0a32005781da8015e1322005780f88015e183206aa8028c002c00a305190028c0ed400a306390028c18f400a300370028c254400a300050028c02c400a300ab0028c02dc00a303bb0028c031c00a300c50028c033400a300cb0028c0e3c00a308830028c29bc00a306c70028c2be400a306630028c2bcc00a30c250028c197400a303bf0028c252400a306b30028c0e4400a30c170028c014400af093b002bc23ac00af0157002bc015400af0991002bc07c400af01ef002bc21cc00af0811002bc235c00af08bf002bc33d400af0d2f002bc195400af0cdf002bc0e5400af013d002bc03f400af02cb002bc0e9400af08c5002bc281c00af086d002bc1a3c00af0ba9002bc0e0400af0377002bc28fc00af0c2b002bc172400af0589002bc28a400af0c57023a401560c720055831e80156184a00558475801560a32005581df8015600a6005580b08015619ea005580e98015610e60055811081fa200a707e50029c081c0d59) (ReplayFast.packedGroup 4 0x5f810b8017e075a005f828c8017e076a005f805a8017e016e005f81dd8017e018e005f80628017e019a005f80648017e0196005f81c78017e184a005f832e8017e077e005f83598017e118e005f860b8017e00a6005f84398017e02ae005f80b08017e03c6005f80f58017e0416005f84088017e11ae005f845f8017e1536005f83f38017e020a005f80818017e058e005f81d58017e0a16005f86978017e074a005f82828017e147e005f83b68017e0b92005f82e18017e0e92005f860a8017e055a005f839a8017e17f2005f8660825da009f08830027c0f04009f0af90027c2bec009f06390027c18f4009f00370027c2544009f0af30027c0014009f0a6f0027c1b1c009f09490027c0144009f069d0027c2314009f06c50027c084c009f020f0027c0eb4009f05190027c0ed4009f00b50027c02c4009f00ab0027c02dc009f03bb0027c0ee4009f00c70027c0314009f00cd0027c1acc009f036b0027c016c009f08c70027c305c009f08730027c082c009f07e70027c0eac009f004f002fc1d6c00bf06cb002fc0e940e69005b80058016e0dca005b802f8016e17320bfc8028c146400a306390028c18f400a300370028c254400a300050028c02d400a300b10028c02ac00a300b70028c031c00a300c50028c033400a300cb0028c0e3c00a308830028c2bcc00a30a6f0028c2be400a30c250028c2bec00a303c10028c0efc00a309490028c1b1c00a306b30028c014400b708c7002dc293400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f81e08017e15f2005f857d8017e006e005f84a88017e15e6005f80028017e14de005f83638017e1292005f80288017e0d3a005f84628017e0d8a005f81098017e041e) (ReplayFast.packedGroup 0 0x5f80058017e0c72005f831e8017e009e005f849d8017e1106))))
def a15 : List (Nat × Nat) := [(39,0x197c1c20c103e81e408203f), (40,0x197c18207d03c81b808203f), (41,0x2000fa07a03a01840bc05c0248114078020), (42,0x65f0e282000fe07d03d01e40dc06102480f0070020), (43,0x6b106a02000fe07d03d81e40c806102e0150070020), (44,0x7883b819e0c105f02bc154084), (45,0x8003f81f80f207703901c20d4068033c1920c1042013808203f01d00d805c01e), (46,0x2000fc07903841bc0da06a03401980c9), (47,0x197c1900c103e81e408203f), (50,0x4001fc0fc07903bc1c20d406803241820bb05702a808203f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070031c04c400c708ed0031c13bc00c701610031c27e400c700530031c331c00c704c90031c1f6c00c706710031c233400c70a3104654018600160061831c801860c7a006186128018611d6006181df801860782006180748018606d2006182aa80186071e006185378018615f2006184a4801860d8e0061835980186075a006185dd8018617520061846280186027a0061851980186043e006180c2801860322006180ca8018614c20061802d801860fd2006181d98018600c2006380298018e0992006381d88018e0f0a006383c18018e074e006381888018e0b2e006381cc8018e142a006380788018e03b6006382838018e0262006383f68018e11da006383ed8018e02260063824a8018e17ca06b48030c002c00c303b30030c155400c30a6f0030c2be400c306390030c18f400c309490030c1b1c00c3016f0030c058400c30cc70030c33d400c3062b0030c076c00c308d10030c29041429005b831c8016e118a005b831e8016e14de005b86128016e027a005b84758016e032a005b85308016e077e005b81e08016e01d2005b82da8016e128e005b84a28016e041a005b80f88016e03de005b867a8016e02a2005b80778016e10c2005b80988016e0932005b82558016e0d0a076e8028c18e400a3063d0028c1b1c00a308fb0028c013c00a3064d0028c00dc00a309510028c001400a300b50028c02ac00a303bb0028c0ee400a300c50028c033400a300cb0028c220c00a30af30028c29bc00a30af90028c309400a303c10028c0efc00a30b850028c252400a306b30028c0e4400a30a4d0028c014400b703ad002dc2ea400b708c5002dc235400b7005b0030c24ec00c3016b0030c27cc00c301370030c05f400c301870030c065400c302070030c018400c700630032c0ec400cb06a50032c1f9400cb0a8b0032c046400cb01f10032c04c400cb00f7067a4018e1752006385dd8018e061e006381b48018e0aaa006381e08018e0f4a006383a28018e0b3a0063815e8018e1bb6006385c98018e06320b648030c2eec00c3030f0030c0da400c305550030c031400c300cd0030c032400c300cb0030c0e3c00c308830030c0efc00c302890030c0a0c00c3005f0030c132400c303b10030c331400c307a50030c232400c30cf10030c167400c30b930030c332400c305af05214017e0016005f809b8017e11ce005f842d8017e07ae005f84ed8242200b7000b002dc2eec00b7030f002dc0da400b70555002dc0bac00b702f5002dc1e0400b70b97002dc167400b702a9002dc2e4c00b7074d002dc16bc00b706dd002dc0194144100518005801460c720051831e80146006e005184a8801460d8e0051847d80146009e0051832680146061e00518441801460b9e005181b4801460aaa00518002801460156005181dd801460772005181c78014615e60051857c801460d66005180288016e1276005b81758016e13ae005b817a8016e0eb6005b84278016e04fa005b81548016e0546005b83a28016e0e62005b83a68016e0a7a005b82d48016e0b56005b836e8016e052e0a208028c18e400a308830028c2bec00a30c250028c2be400a30af30028c001400a3063d0028c00dc00a309510028c1b1c00a308fb0028c013c00a3064d0028c0f0400a303bf0028c0e4400a30a4d0028c014400b7030f002dc0da400b70555002dc031400b700cd002dc032c00b7016b002dc27cc00b70207002dc016c00bf075d002fc1d1c00bf03ab002fc0af400bf06a5002fc0ec40e89005b80058016e1106005b81e08016e077e005b81c88016e149a005b831c8016e15f6005b86128016e15f2005b85798016e000a005b831e8016e006e005b84a88016e0d8e005b847d8016e009e005b83268016e00a2005b80658016e13e6005b80be8016e026e005b805a8016e0192005b81448016e0506005b813e8016e00b6005f80d98017e024a005f81eb8017e13b60908802dc220c00b703c1002dc0efc00b70391002dc293400b70639002dc2bec00b70c25002dc2be400b70af3002dc001400b7063d002dc00dc00b70951002dc1b1c00b708fb002dc013c00b7064d002dc014400b700cb002dc27cc00b70207002dc061c00b7016b002dc0c3c00b70369002dc155400b700b5002dc02ac00b703bb002dc031400b700cd002dc032400b7038f002dc29bc00b70663002dc252400b7077f002dc1a9400b703b7002dc07c400b701ef002dc132400b703b1002dc235c00b70d2f002dc195400b70cc5002dc1e9400b70745002dc0e9400b708c9002dc208400b702bd002dc290c00b705ab03ad40146001600518187801461106005182e78014606d2005182aa80146016a005180588014601560051805b801460776005181dc80146018a005180668014601920051806580146071e005181e080146077e0051831e801460d6600518462801460d8a0051868d8014600b6005183ad80146109e0051813e8014605520051849d80146075600518304801460e62005184758014602d6005182d5801460b52005180288017e0d4a005f81d88017e1992005f85fb8017e14860a208028c05ac00a302890028c081c00a302010028c172c00a301470028c047c00a30cc305ee4013e0c72004f831e8013e006e004f84a88013e000a004f805a8013e016e004f81dc8013e018e004f80628013e019a004f80658013e071e004f84418013e15e6004f85378013e15f2004f86128013e15f6004f81e08013e077e004f84a48013e0d8e004f83598013e076a004f828c8013e00a2004f81d68013e0d3a004f810b8013e041e004f81098013e118a004f83628013e009e005f849d8017e00be006181c8801860b9e006185268018615be006180b5801861b9200618105801860d56006180a380186022a006183e7801861832006181d38018609fa00618434801861296006181bd801860752006180308018e0eb60063842781cc200c3000b0030c220c00c305cf0030c0f0400c302ad0030c0aac00c30c150030c1cc400c30be90030c2fbc00c303cf0030c2ec413f9) (ReplayFast.packedGroup 3 0x67f041a4019600160065831e8019612a20065813e8019611960065814180196050e00658144801960d66006582e1801961166006585f28019608f2006581ea801961406006585fb8231200c703cf0031c0f6400c709d90374401860b860061823c8018613b2047a802dc002c00b70639002dc18f400b70c25002dc23ac00b70369002dc155400b7038f002dc2bcc00b70a6f002dc2be400b70afb002dc0f0400b703bf002dc252400b706c7002dc1acc00b70061002dc2f0400b70395002dc1b1400b702cf002dc28cc00b708c5002dc214400b7075d002dc087c00b70185002dc065400b7069d002dc0e9c00b70307002dc298400b7005b0031c285400c703710031c1fa400c700f10031c076c00c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6981c7801a60d6600698506801a60296006980be801a6030a00698032801a61a0200698003801a606e2006983d6801a6094200698033801a6098e00698693801a60976006985bb801a6179a006985ea801a608fe00698240801a6143200698512801a60a6e0069811e82e3200cf09470033c251400cf08770033c1f5400cf019b0033c126c00cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x698141801a6050e00698475801a61106006981df801a6078200698074801a6016200698055801a6016e006981dd801a6077200698063801a6019a00698064801a60196) (ReplayFast.packedGroup 0 0x698005801a6016a0069831e801a612a20069813e801a6119600698151801a60552))))))
def a16 : List (Nat × Nat) := [(39,0xcbe0c103e81e408203f), (40,0xcbe0c906081f408203f), (45,0x32f87141f20f1066830416008003f81f40c204901f80f007003601800b804001e), (47,0xbe044015c0ac04802000fa074030813c09a04501e00c005c020), (48,0x7c835c1820b105702a00e003a01b00b805001e), (49,0xf906b82b812003a01b00b803c010), (50,0x34484401a80c105f02c4140084038012406c03001700a004001e), (51,0x6b1094012407003601800b80520240078028010004), (52,0x1a241f20d406082c410807f03e81c00c2054024810407e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x343003ac1cf400eb03b3003ac167400eb0b93003ac285400eb05a7003ac065c00eb0a6503e7401ce0672007383cd801ce04720073811a801ce0876007384e68113200e3000b0038c0e3c00e309470038c251400e309370038c334c00e306570038c0dc400e300190038c006c00e306270038c232c00e3062d0038c2e8400e3073b0038c2efc00e302390573401ae028a006b831c801ae0c7a006b8363801ae1292006b8537801ae0d46006b847d801ae0c9a006b857c801ae184a006b81e0801ae077e006b856d801ae12a6006b8526801ae0046006b80e782c2a00b7000b002dc0aa400b702ab002dc0a9400b70639002dc18f400b706c7002dc23ec00b70005002dc18fc00b70565002dc033400b700c9002dc032c00b7038f002dc220c00b70af3002dc2be400b706b3002dc013c00b7093b002dc016c00d7027d0035c338c00d700610035c190400d70d150035c2ef417fd006180a7801860b660061853780186184a006181df801860c720061831e801861292006183638018611d6006184988018600c2006b81c9801ae1476006b860b801ae0f4a006b81d9801ae0fd2006b81db801ae0eea006b83bb801ae073a006b81d5801ae0b96006b80e781eea00c306390030c18f400c30c250030c23ac00c305b30030c29bc00c303c10030c0efc00c30a4d0030c230c00c300710030c0edc0dc5005b80058016e0c72005b831e8016e1106005b83638016e11f6005b80028016e0c7e005b81528016e0556005b81548016e009e005b849d8016e0b66005b82b28016e018e005b80668016e0192005b80658016e071e005b85378016e15f2005b83318016e15e6005b86128016e0782005b81df8016e0d66005b802d80186072600618690801860dc600618526801860c82006181db8018601d2006180a580186016e006180558018601620061805a8018611d6006184658018600d6006180388018612a200618143801860506006183f88018600c2007381ce801ce000e00738356801ce02fa007380c2801ce1a02007383d6801ce094200738033801ce1a4e0073825d801ce179a0073823f801ce13b204808038c052c00e305b30038c252400e306c70038c24c400e30a370038c1fa400e303b30038c2e0c00e307850038c0e6400e303a70038c255400e301cf03de401ae0016006b8475801ae1292006b8363801ae0d66006b82ba801ae116e006b817c801ae068a006b81a4801ae02a2006b83f8801ae0f22006b83d0801ae0caa006b8240801ae19c6006b81d5801ae036a05d6802dc002c00b70639002dc18f400b70883002dc1b1c00b708fb002dc001400b7063f002dc0a9400b702ab002dc0aa400b7004f002dc24ec00b705b3002dc0ed400b70373002dc159400b700cd002dc032400b700cb002dc0e3c00b70af3002dc29bc00b70af9002dc309400b70afb002dc0efc00b706b3002dc230c00b70c17002dc051c00b707a5002dc014400b7005b0035c15d400d708b70035c01ac00e303990038c0bdc00e302c50038c29cc00e300710039c0ebc00e702870039c0c5400e70d090039c343c00e70b930039c02dc00e700b10039c02d400e708eb0039c0cc400e704410039c11e400e707e10039c28a400e7000d000f401c60d66007182b2801c60556007182d9801c600a200718066801c6019200718065801c6071e00718363801c611f600718671801c600e2007382c7801ce065200738198801ce0e5a00738320801ce14520073856a801ce04da00738055801ce047e007381a482bda00e3000b0038c0eac00e306c70038c23ec00e309490038c1acc00e30b930038c285400e30d170038c169c00e3039d0038c2ffc00e307ff0038c190400e301cf0038c06e40f75006b82d9801ae0aca006b8415801ae10aa006b8185801ae061e006b83c6801ae1726006b85f3801ae068a0776802dc0aac00b705b3002dc0a9400b707a5002dc0cac00b702f3002dc0ccc00b7032f002dc20ac00b70855002dc2b5400b70b93002dc0c3c00b707ab03c6401460016005182c08333a009f000b0027c16cc009f05650027c2bcc009f0af90027c0f04009f06390027c18f4009f06b30027c00dc009f0c170027c1e94009f02f50027c253c009f02bf0027c2374009f05810667400de0016003782d9800de0aca003781e0800de0b9e003786ae800de05fa003785c9800de0fe2003783c8800de1a6200378167800de1a2606ea8002c002c000b00c90002c032c000b038f0002c220c000b0af30002c29bc000b0af90002c3094000b0afb0002c0f04000b03bf0002c18e4000b063d0002c1b1c000b08fb0002c2524000b09470002c2514000b06b30002c0014006f03bb001bc02dc006f00b5001bc00dc009f09510027c013c00a3064d0028c0da400a30051002dc231c00b70c17002dc03a400b7005b0035c24ec00d702e90035c25cc00d7006b0038c01c400e7027d0039c0aa400e705c30039c232c00e709970039c259c00e700070039c18b400e7039f0039c231400e70ba10039c1a7400e701410039c189c00e706570039c268400e7090d0039c04d414c100718005801c605d2007182aa801c60c7a007184a3801c6128a00718359801c61866007186e8801c6075a007185dd801c6175200718465801c6089a00718462801c60c5a0071846a801c60282007185d0801c60c4e0071832b801c6125e00718486801c6026a0a608035c0ba400d705550035c0e3c00d700690035c374400d70bbb0035c288400d703cf0035c157400d7025f0531401a605120069813e825da00b7000b002dc220c00b70051002dc305c00b708c7002dc18e400b7063d002dc1b1c00b708fb002dc013c00b7064d002dc00dc00b70951002dc001400b700b5002dc02c400b700ab002dc02dc00b703bb002dc031c00b700c5002dc033400b700c9002dc032c00b7038f002dc2bcc00b70c25002dc2bec00b706b3002dc0e8400b7005b0034c0a2400d302870034c09f400d302a90034c01a400d703cf0035c0f6400d706e90035c0f5400d70bf70035c00041189) (ReplayFast.packedGroup 3 0x19d003bc0bf400ef097d003bc1ef400ef06eb003bc0e6400ef01ed003bc0b3c00ef07d1003bc0ec40f2100738005801ce15f20073831c801ce0c7a00738359801ce071e00738579801ce0dce00738608801ce177a0073869a801ce118a007380a2801ce0d8e007384a4801ce14de00738351801ce184a0073857d801ce0782007381df801ce07260073866b801ce16160073860b801ce0382007380de801ce039a007380f6801ce1676007381ce801ce0c220073817f801ce11ae00738177801ce11ba0073815c801ce00e200738529801ce09d60073803a801ce15ce0073819c801ce00e6007783cd801de014e0077800d801de0472007785c08113a00eb06c7003ac23ec00eb0949003ac1acc00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c7003bc23ec00ef005b003bc193400ef02a9003bc0aac00ef0005003bc18fc00ef0565003bc031c00ef00cd003bc032400ef00cb003bc0e3c00ef0883003bc2bcc00ef0a6f003bc2be400ef03c1003bc0efc00ef0949003bc1acc00ef0d35003bc231400ef06a3003bc051400ef006b003bc24ec00ef06e7003bc01cc00ef0a4d003bc230c00ef) (ReplayFast.packedGroup 0 0x3bc002c00ef0639003bc18f400ef))))
def a17 : List (Nat × Nat) := [(2,0x65f06081f408203f), (27,0x7142000fd07c83c81c80e106a03341820a0), (39,0x65f0e284001fa0f907083041700a0), (40,0x8003f41ee0f4079037c1a80bc), (45,0x197c1f20c1058810407e011), (48,0xcbe1c508003f41f20bc05c02000fe07103080c0040011), (52,0x7f03c41820b104f010407e010), (53,0x197c38a0f804001c40c204f02080c0040011), (56,0x1ac429c11006f035c19c0ae05002100dc06402f01500a004f026811408203f0180080022004), (57,0x65f0e284001fe0fd0708280100079038813408203f01c00c0040011), (58,0x1ac42f010007f83f41de0e406f02f817608003c81c40c8038), (59,0x32f83fc1820b1038810407e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f000ec057c003b010b000ec0c24003b0789000ec218c003b0267000ec0dec003b0b95000ec1e3c003b0787000ec0dbc003b08e9000ec237c003b0909000ec0064003b001b000ec007417c9001f831c8007e0c7a001f803b8007e12a2001f813e8007e050e001f83638007e11f6001f802d8007e0c9a001f81548007e0556001f81528007e000a001f831f8007e0aca001f80638007e019a001f80648007e0196001f81c78007e1106001f85798007e14de001f857c8007e184a001f81df8007e0776001f805b8007e0156001f80588007e016a001f80038007e0726001f866b8007e182e001f803d8007e1276001f84758007e0046001f80f58007e00e2001f85788007e00fa001f82c08007e0b06001f81468007e0a76001f829b8007e14b6001f85108007e08f6001f82218007e001a001e803ec002c00fb06b3003ec22dc00fb0ccf003ec054c00fb01d3003ec0ec40fd500718005801c6019a00718441801c601960071802d801c60c720071831e801c60d8e0071847d801c60c9a007181df801c6184a0071857c801c614de00718579801c6019200718002801c60c7e00718155801c605520071803b801c6016e0071805a801c6000e0071866b801c607260071860b801c600f60071849d801c611d600718011801c603d6007180c3801c602fa00718058801c60156007184a8801c604fa00718141801c6050e007182b2801c6018e00718062801c6071e0071857d801c6129200718359801c600fe00718038801f60aea007d845b801f600fa008180a98020603a6008184e7802060fd600818367802060992008181d880206185e008183ba80206069204808038c220c00e30afb0038c0e3c00e300cb0038c032400e302a90038c18e400e3063d0038c01dc00e309510038c0a1c00e302830038c09f400e300b70038c02ac00e300b10038c02d400e300070038c033400e3005b0038c1b1c00e308fb0038c193400e303bf0038c309400e30af90038c29bc00e30af30038c001400e3063f0038c0aac00e30cd70038c0e4c00e30c170038c01ec00e3093b0038c23ac00e300230038c05f400e3007f0038c065400e303c10038c1acc00e300710040c23140103001f0040c2ea4010306c50040c0ad4010302dd0040c119c010303710665401c611060071866b801c6019200718065801c60782007181df801c6129200718363801c607860071834e801c200ff08cb003fc22cc00ff0461003fc11e400ff047b003fc332c00ff037105c8401f60016007d8359801f60aea007d845b801f60b0a007d817d801f602a6007d80e9801f60fd6007d8265801f60762007d84c3801f60eee007d8229801f608a2007d81d5827c200f7000b003dc18f400f70951003dc1acc00f702eb003dc01ec00fb06eb003ec1d3400fb02ef0308401ee0016007b831e801ee12a2007b813e801ee1196007b8316801ee1292007b84a3801ee128a007b8363801ee0d66007b81cf801ee0dba007b8372801ee0b86007b85d0801ee118a007b8313801ee0d3a007b832b801ee120a007b8486801ee026a0cd28003c002c000f06390003c18f4000f00770003c2544000f06c70003c23ec000f005b0003c1934000f02a90003c0aac000f00050003c18fc000f08830003c2bcc000f0c250003c2bec000f03c10003c0efc000f06b30003c2934000f08c30003c001c00f7093b003dc0bf400f709ad003dc0ba400f709a3003dc1e6400f70579065f4001e016a000780588001e016e000781548001e018e000780668001e0192000780658001e071e0007831e8001e11d60007854d8001e02ae000780be8001e00ca00078003830f200ef0639003bc18f400ef06c7003bc23ec00ef005b003bc193400ef00cd003bc032400ef0883003bc29bc00ef0af9003bc0f0400ef03bf003bc252400ef0077003dc190400f70931003dc01ec00fb0b09003ec293400fb014d003ec06740f79007b831c801ee0c7a007b8363801ee11f6007b803b801ee0c82007b802d801ee0c9a007b8066801ee0196007b8441801ee184a007b80e7801ee00f6007d849d801f6029e007d84758008a00f7000b003dc073400f701c5003dc06f400f70639003dc18f400f70949003dc1b1c00f70883003dc29bc00f708fb003dc01dc00f70641003dc24c400f700b5003dc02dc00f700c7003dc031400f700c9003dc032c00f70af3003dc2bec00f703c1003dc0efc00f70947003dc251400f706b3003dc01ec00fb039f003ec1b7400fb06e5003ec231400fb0145003ec01f400ff0a4d003fc03a400ff0961003fc195c00ff0627003fc2e8400ff062d003fc232c00ff0277003fc09c400ff0bd9003fc2f8c00ff04bb04fb401f60016007d80e6801f6038e007d80de801f6077e007d84a3801f6128a007d866b801f6126e007d832b801f60c4e007d85d0801f60c5a007d8465801f604ee007d8138801f617b2007d867c82f8a00f7000b003dc07b400f70639003dc18f400f706c7003dc23ec00f70077003dc190400f7005b003dc193400f702a9003dc0aac00f70005003dc18fc00f700c7003dc033400f70883003dc2bcc00f70a6f003dc309400f70afb003dc1acc00f70079003dc184400f702fd003dc230c00f70c17003dc0bbc00f7007b003ec28741189007b8005801ee1106007b866b801ee0b6a007b846b801ee072e007b80f6801ee039a007b80e3801ee038a007b80de801ee1292007b8363801ee1262007b805a801ee0156007b8154801ee018e007b8062801ee019a007b8064801ee0196007b81e0801ee077e007b84a3801ee128a007b81e1801ee11aa007b80a2801ee0216007b8669801ee0262007b849b801ee00e2007b800a801ee002e007b832b801ee04ee007b8138801ee0d06007b8340801ee0c4e007b82e8801ee174a007b827a801ee03a2007b80cb801ee0a12007b841d801ee0f9e007b8507801ee0992007b8377822d200f30565003cc0f0400f30b3b003cc1d5400f306eb003cc231c00f30c17003cc0e6400f302cf003cc067400f307d1003cc0ec40f21) (ReplayFast.packedGroup 3 0x1f83598007e1a6a001f85cf8007e118a001f80198007e027608c2800ec002c003b0639000ec18f4003b0077000ec2544003b027d000ec0a0c003b0287000ec1b1c003b08fb000ec016c003b064d000ec0aac003b0373000ec0014003b063f000ec0334003b00c9000ec032c003b038f000ec220c003b0af3000ec3094003b065d000ec2be4003b0afb000ec0efc003b06b3000ec007c003b0641000ec34d4003b0b9f000ec2314003b0c11000ec00cc003b039f000ec1b9c003b060f000ec2bc4003b08c3000ec305c003b093b000ec309c003b0cd7000ec008c003b03b7000ec0d04003b033f000ec0d4c003b0343000ec32fc003b0181000ec05f4003b08bf000ec2e4c003b0691000ec207c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63d0003c1b1c000f08fb0003c0014000f063f0003c220c000f0af30003c2be4000f03c10003c1acc000f02ab0003c0aa4000f00770003c2544000f027d0003c0074000f001f0003c1904000f0007002dc0e4c00b70147002dc04ec00b70c17002dc24ec00b708c5002dc1b9400b70a1d002dc2cec00b702ef03084007e0016001f81c78007e0c7a) (ReplayFast.packedGroup 0 0xf000b0003c18e4000f))))
def a18 : List (Nat × Nat) := [(3,0xcbe0c1058810407e011), (60,0xcbe1c50bc04001fa0e106f03701820a004001e40e2038)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a9003bc1b7408e900718175801c60aca007181c7801c61106007181e0801c6055e00718128801c600e200778184801de17260077818a801de16d6007785dd801de0e4a007782d6801de144200778521811b200e3038f0038c338400e3074b0038c2eec00e303150038c288400e3046d0038c2e4c00e305370038c167400e3059f0147401860aaa006186ac8253a0023000b0008c016c002300b50008c02c4002300ab0008c02dc002308830008c0014002300070008c007c002306390008c18f4002306c70008c23ec0023063f0008c1594002300c50008c0334002300c90008c032c0023038f0008c2bcc00230a6f0008c2be400230c250008c2bec002303c10008c0efc002309490008c1acc002309310008c01840023093b0008c1874002300110038c193400e305b30038c155400e3004f0038c30cc00e302510038c01dc00e303930038c335c00e30c170038c253c00e306030038c1e9400e303a70038c0afc00e302bb0038c2e4c00e300510038c32d400e30d170038c30d400e301c10038c06f400e301cd0038c184400e30071003ec2edc00fb03330236401c60c7a00718462801c611aa0070803bc002c00ef0639003bc18f400ef0061003bc24ec00ef0883003bc1b1c00ef08fb003bc001400ef063f003bc004400ef064d003bc155400ef005b003bc013c00ef0251003bc0e3c00ef0007003bc30cc00ef05b3003bc159400ef061d003bc0ebc00ef00ab003bc02dc00ef001f003bc032400ef00cb003bc2be400ef03c1003bc0efc00ef06b3003bc293400ef08c3003bc0e4400ef02fd003bc357400ef07a1003bc2e4c00ef0d31003bc0e6400ef0613003bc22a400ef043f003bc113c00ef0c450235400460c720011831e800460d8e0011847d80046000a0011831f800460aca0011800380046071e0011802d8004600c20011849d800460c3a001184a4800461106001185378004612620011805a80046016e001181dd80046003e00118066800460192001180658004615e60011857c8004615f6001181e080046077e0011835980046076a00118008801de149a00778461801de072200778074801de033a0077817e801de0f7a007780df801de037a007780e6801de00ee007d8462801f612c2007d803d801f6055e007d835e801f60a86007d816781e4200f70251003dc096400f709bf003dc2f5c00f7015b0528401de00160077817e801de0722007782b2801de071e0077830e801de1106007781e0801de077e007781e1801de0dca00778679801de112e00778171801de04a20077812c801de0732007785f5801de089a007785288285a002306390008c18f4002306c70008c23ec002300050008c18fc002305650008c001c0023038f0008c016c002300610008c24ec0023061d0008c2524002308830008c29bc002309310008c02dc0023001f0008c031c002300c50008c0334002300c90008c032c00230af30008c2be400230c250008c0e4c00230b090008c305c002301c10008c06f4002301ed0008c01ec0023039f0008c2354002308c50008c0b9c0023007d0008c0944002302590008c01dc002307b30008c004400ff083d003fc2f5c1241007b8005801ee1106007b857c801ee0c72007b831e801ee0d8e007b84a4801ee14de007b8498801ee019a007b8064801ee1612007b80f6801ee039a007b80de801ee0382007b81c9801ee182e007b866b801ee00c2007b849d801ee00b6007b8058801ee0156007b805b801ee000a007b8003801ee003e007b847d801ee0c7e007b82b2801ee018e007b8065801ee071e007b8579801ee184a007b857d801ee077e007b84a3801ee128a007b8359801ee00f6007f82a4801fe054e007f8466801fe0c5a007f803e801fe118a007f8669801fe126e007f81b8801fe0cae007f8313801fe174a007f85d0801fe0c56007f836e801fe0056007f8464819da00fb000b003ec2bcc00fb0639003ec18f400fb06b3003ec1b9400fb0a1d003ec01e400fb02ef0308401ee0016007b8441801ee19ae007b81c7801ee0c7a007b849d801ee0c3a007b8055801ee016e007b8062801ee0192007b8065801ee0782007b81df801ee0d66007b8157801ee12be007b8128801ee00e2007b81e1801ee0dca007b8173801ee00ee007b83d9801ee0022007b841e801ee17ae0920803bc002c00ef00b5003bc02dc00ef03bb003bc251c00ef0945003bc1acc00ef0371003bc2ff400ef0b9b003bc232c00ef044d003bc285c00ef062d003bc004400ef08a7003bc2e8400ef07ad003bc129c00ef0627003bc195c12590071831e801c6128e007184a2801c6118a00718669801c6126e0071800a801c6002e007184df801c617ae0071833e801c6096200718008801c6114e00718611801c602ce08388030c18e400c3063d0030c252400c306c70030c220c00c30a6f0030c24c400c3005b0030c001400c300070030c007c00c308fb0030c18fc00c300cd0030c032400c300cb0030c2be400c30c250030c0f0400c303bf0030c23ac00c300610038c193400e300230038c01c400ef01cf003bc2c241499006182b2801860aaa00608038c0ed400e300230038c067400e301cf02e64016e1106005b80028016e000e005b800f8016e0c72005b831e8016e0d8e005b847d8016e0c7e005b80668016e0192005b80658016e14de005b857c8016e184a005b81e08016e077e005b84a48016e06c2005b81b28016e0d52005b81b38016e19c6005b849d8016e1262005b84758016e0046005b80e78016e0b9a005b85848016e033a0a4c800fc18e4003f063d000fc1b1c003f08fb000fc18fc003f001d000fc0d94003f0367000fc338c003f014f049d400760c72001d831e800760d8e001d847d800760c7e001d857c800760782001d81df80076003a001f85268007e029a001f80a08007e180208c4800ec2bcc003b0af9000ec2bec003b03c1000ec18e4003b063d000ec1acc003b0393000ec0524003b013b000ec305c003b0951000ec2314003b0bc5000ec341c003b0309000ec0c541725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6d8055801b6016e006d8002801b6000e006d800f801b60d8e006d847d801b60c7e006d82b2801b6019a006d8064801b60196006d81c7801b615f2006d81e0801b6077e006d84a3801b6128a006d8359801b60726006d818d801b6149a006d8600801b60e92006d83a5801b601d2006d8462801b6075a006d85dd801b60e4a006d81d3801b60b2e006d8524801b61196006d85c9801b6121a006d8316801b60b5a006d832b801b60dc6006d8416801b60c4e006d829e801b60762006d82d9801b6055e006d85d0801b6052e006d8326801b60496006d852e8110a000706390001c18f4000700110001c25440007005b0001c001c000706c70001c23ec000700050001c18fc000708830001c2be4000706b30001c000c00db08c30036c26b400db02e90036c0c6c00db07490036c012400db05ad05c94000e0c720003831e8000e0d8e0003847d8000e000a0003831f8000e0aca000380038000e071e0003802d8000e0c3a000380088000e12a20003805a8000e0162000380558000e016e000381dd8000e11060003800f8000e018a000380648000e0196000385798000e15f2000381e08000e0d66000381c98000e182e000381758000e00e2000382a18000e0aa2000382a48000e054e0003803b8000e19c2000383a58000e1776000381d58000e063a0003823c8000e08820003823f8000e13e200038001801b60026006d803681eb200ef000b003bc0bac00ef0309003bc0b0c00ef0b93003bc237400ef) (ReplayFast.packedGroup 1 0x6d8005801b60c72006d831e801b61106006d8612801b60006006d849d801b611d6006d8008801b612a2006d802d801b6016a))))
def a19 : List (Nat × Nat) := [(1,0x197c1c20c103f810407e011), (8,0x197c18207f038810407e011), (14,0x197c38a10005801f00a2011), (15,0x197c38a0c105801f00a2011), (45,0x197c2020c103f810407e011), (48,0x1fa0f907883841a80cc0648314182084), (54,0x32f834019a0c103f810407e011), (56,0x8003f81fa0f207883901c20c906082e016004101f80d805c01e), (59,0x8003f41e80f207883a41c80e106a032418a0b605000e806c01e), (61,0x15542300e10608284130079024810403c011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b834b800520033000b000cc220c003303c1000cc0efc00330391000cc293400330cd7000cc173c00330639000cc18f4003306c7000cc23ec0033038f000cc00140033063f000cc000c00330641000cc00440033064d000cc2be400330af3000cc1acc0033035b000cc34d4003308c5000cc001c0033001f000cc0dcc00330565000cc031c003300cd000cc0324003300cb000cc29bc00330c25000cc2bec00330949000cc0eb400330b9f000cc2ef400330ce3000cc1ccc00330b09000cc1874003306e7000cc01cc00330251000cc0964003301bd000cc0734003301ed000cc01d400330015000cc294c00330017000cc029c0033001b000cc2e04089d001780058005e128e001784a28005e11960017821d8005e0c5a0017848e8005e1742001783138195a002b000b000ac251c002b0945000ac334c002b0937000ac0064002b001b000ac195c002b08cb000ac189c002b062d05d0400460016001181ad800460aca001185798004615f2001181e0800460c720011831e800460d66001182aa800461a420011868a80046182e0011868f830420007000b0001c220c000700050001c001c0007001f0001c18e40007063d0001c1b1c000708fb0001c18fc000700c70001c0334000700cb0001c2bcc00070c250001c0f040007005b0001c0044000709510001c000c002b093b000ac23ac002b006d000ac01f4002b007f000ac0c94002b0015000bc1934002f0b53000bc29cc002f02cd060b4005600160015831c800560c7a001580088005612a2001580368005611060015806580056019a0015806380056000a0015800380056003e0015802d8005600060015849d80056184a001584758005600fa0015803f80056064a0015857c800560d66001585dd8005614de00158363800561292001581e08005615f600158579800560d8a00158462800560d3a0015805a8005601560015847d800560c7e001582b2800560192001581df80056076a001580118005602fa001580ca8005603d60015800a8005e002e0081846380206182e008180748020612c2008180d0802060332008185478020617ca0081850a802060b3e05d2800bc002c002f0195000bc05f4002f0639000bc18f4002f0947000bc02d4002f0883000bc2be4002f06b3000bc0044002f0951000bc032c002f00cd000bc031c002f0005000bc001c002f001f000bc016c002f0003000bc24ec002f0c25000bc23ac002f006d000bc01f4002f007f000bc2eec002f08cb000bc18b4002f0ba3000bc29bc002f06c7000bc2524002f03c1000bc2bec002f0af3000bc1b14002f08c5000bc1a74002f00b7000bc0eec002f08fb000bc18fc002f0565000bc0314002f00c9000bc0e3c002f03bf000bc2514002f0391000bc0af4002f02c1000bc2934002f0cd7000bc24dc002f0657000bc189c002f0ba5000bc2e84002f062b000bc2bb4002f0549000bc1e8c002f02af000bc2f4c002f0245000bc2a5c0ccd001580058005615f20015831c800560c7a0015835980056177600158537800560d8e001584a48005607820015857d8005615e60015836280056118a0015834e80056184a0015847580056077e0015847d80056128e001584a280056139e00158476800560102001581c880056149a0015866b8005619a60015849b8005602160015800a8005e002e0083832b8020e0262008383418020e0c4e008382e88020e174a008381d28020e03a2008383158020e1726008383e78020e0cea008382d68020e14ca08c88040c0f04010308c70040c305c010301570040c2a3c010303b104cc401fe0c72007f831e801fe0d8e007f847d801fe0c7e007f82b2801fe0782007f85b5801fe0eba007f8463801fe182e007f81d3801fe151e007f8166801fe0762007f85a9801fe02ae0998803ec002c00fb0883003ec29bc00fb0639003ec18f400fb06c7003ec2be400fb0949003ec0f0400fb0afb003ec004400fb0951003ec2bcc00fb006d003ec1b1400fb08c5003ec1a7400fb0c25003ec000c00fb093b003ec23ac00fb00b5003ec02c400fb0005003ec001c00fb001f003ec23ec00fb063f003ec031400fb00cd003ec032400fb00cb003ec0e3c00fb0663003ec0efc00fb0947003ec251400fb06b3003ec0eac00fb031b003ec0c8c00fb0315003ec0c7400fb0327003ec230c00fb0c17003ec2e4c00fb0655003ec16d400fb0cd7003ec0af400fb03a5003ec043400fb082b003ec193400fb0023003ec05f400fb0187003ec065400fb01eb003ec334c00fb0937003ec04c400fb0371003ec005400fb0017003ec195c00fb0687003ec1a0c00fb0627003ec174400fb09cf003ec16fc00fb09f1003ec276c00fb0ceb04d7401b60016006d831c801b60c7a006d8441801b6184a006d8001801b61276006d8475801b60022006d84a8801b600b6006d805a801b6000a006d8003801b6003e006d8363801b611f6006d831f801b6018a006d8066801b60192006d8065801b614de006d857c801b60cc6006d8579801b615f6006d81e0801b6077e006d84a4801b6128e006d84a2801b60d66006d8036801f61186007d860b801f60b6a007d866b801f600fa007f81d5801fe062a007f818e801fe1726007f832a801fe074a007f8184801fe19c2007f85e2801fe075a007f85dd801fe0b3a007f8462801fe19da007f8086801fe0c9a007f8011801fe02fa007f80c3801fe032a007f80f5801fe19a6007f849b801fe0262007f800a801fe002e007f84ed801fe0d0e007f8341801fe13e2007f82df801fe139e05d0803ec220c00fb006d003ec305c00fb0639003ec18f400fb0c25003ec000c00fb093b003ec23ac00fb0011003ec254400fb005b003ec001400fb0007003ec007c00fb06c7003ec23ec00fb063f003ec159400fb00c7003ec033400fb00cb003ec29bc00fb0af9003ec0f0400fb0949003ec1acc00fb0b6b003ec2d9400fb074b003ec193400fb03a7003ec0c2400fb0023003ec2e4c00fb0a15003ec07ac00fb05ad003ec074400fb0777003ec0ec40f9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb0009c18e40027063d0009c1b1c002708fb0009c220c0027038f0009c00140027063f0009c000c002706410009c00440027064d0009c2be400270af30009c1acc0027035b0009c34d4002708c50009c001c0027001f0009c0dcc002705650009c031c002700cd0009c0324002700cb0009c29bc002706630009c309400270afb0009c0f04002703bf0009c2524002703910009c173c002702bf0009c0ae400270a4d0009c335c002700190009c30440027039f0009c1b9c0027060f0009c24ec00270cd10009c008c0027007f0009c064c002703ab0009c0c540027031d0009c2e4c002706550009c04340027006d0009c004c010306e10040c0d0c010307790040c0144010305810040c14f4010305750040c16240529001381c78004e002600818302802060ebe0081829481c820027038f0009c168c002702650009c00ec002708d70009c057c002707cd0009c004c00fb007d0040c02bc010300a90241401f608d2007d8052811aa00db000b0036c1b1c00db06630036c252400db06550036c043400db06b30036c2e4c00db01950036c064c00db017d0036c0e3c00db0c110036c1b9c00db093b0036c183c00db039f0036c34d400db03730036c197400db0af10036c005400db0c270036c0cdc00db050f0036c0d0400db03430036c1e2400db08bf0036c1a4400db081f0036c099c00db015f0036c2e5400db078f0036c1f3400db08630036c0dbc00db037b03c34016e1292005b83638016e0712) (ReplayFast.packedGroup 0 0x27))))
def a20 : List (Nat × Nat) := [(1,0xcbe0c103f810407e011), (8,0x197c38a0ff07e83e41820be), (9,0x197c1a20c9060810407e011), (10,0x1ac429c11006702b813c08403701900bc054028013c09a0450180080022004), (11,0x358844015c09e04c013c09a030017008003c011), (45,0x1ac429c110072033813c08403201780a8050027813408a0300178080022004), (62,0x2e816c0ac04f010407e02c), (63,0x32f87142000f107703b01a20c105802000f806102f0140070020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf9000dc0e3c003708fb000dc00140037063f000dc0d6c00370af3000dc001c00370c11000dc2e7c00370ce3000dc2ef4003703ad000dc34d4003708c5000dc00440037064d000dc000c00370565000dc031c003700cd000dc0324003700cb000dc29bc00370c25000dc0f04003703bf000dc0e4c003705cf000dc293400370adb000dc04fc0037019d000dc24ec003707bd000dc0bf4003701ed000dc01e400370075000dc0a9c0037025f000dc09740037095d000dc2b9c0037001b0019c0b3c006705a70019c2dd4006705b70019c2e4c006705750019c15ec0067057d0019c167c0515001b817e8006e14ce001b83c88006e067e001b86788006e0a7a001b85c98006e0b3e028e8003c002c000f06390003c220c000f0af90003c2bcc000f063d0003c1acc000f06c70003c23ec000f00050003c18fc000f038f0003c0d6c000f0d350003c2314000f00110003c1934000f00c70003c0334000f00c90003c032c000f0a6f0003c3094000f03c10003c0efc000f039f0003c1b9c000f093b0003c001c00370393000dc29340037013d000dc2b6c00370951000dc2e7c0037031b000dc00cc0037027d000dc01fc0e91000780058001e0c720007831e8001e0d66000784418001e15e6000783738001e1276000781cf8001e15f2000783638001e11f6000780028001e0c7e000781c78001e06b60007869a8001e118a000780088001e0c9a000780018001e019a000780648001e0196000785378001e184a0007857d8001e11860007860b8001e0032000784a88001e173e0006800cc04dc00330949000cc1b1c003306a3000cc2bd4003301cf05854001e0016000783598001e1106000781c78001e0aca000781ad8001e0026000783738001e12760007809b8001e0c1e000781cf8001e1a6a000780668001e0196000783638001e0cc60007832e8001e0782000784a48001e000e001981448006605060019813e8006615e20019861380066076e001981a080066067e001981a980066197e0019845f800660d22001985c9800660caa0019840f800660afe001980af80066021600198184800661772001982e58006610c600198133800660326001980ca8006606f6001985ca800660f1e001983c38006606de001983e6800660a16001980d68006619a60019802180f32000f000b0003c1acc000f06e70003c24ec000f01370003c2524000f0b6b0003c0eac000f03150003c0c74000f0b930003c1954000f03090003c0434000f0ce10003c0ae4000d001380058004e0dc2001381a18004e0ef2001380288004e0b020013829e8004e0aea001382c480a52000f000b0003c1acc000f0b930003c0c24000f0ce10003c0bb4000f060f0003c0e3c000f00070009c004c00330cd5000cc1ba400330335000cc09940f11001380528004e015e03d08003c002c000f06b30003c2e4c000f03090003c3384000f02ed0003c1b9c000f093b0003c183c000f039f0003c0e3c000f0d350003c2bc4000f095d0003c207c000f0c270003c0cdc000f0cd50003c0edc000f03410003c1e24000f08d70003c1a44000f02670003c057c000f0b950003c1e3c000f05cb0003c218c000f01930003c0dec000f07cd0003c0dbc0f0d000380058000e0c720003831e8000e0d8e0003847d8000e000a0003831f8000e019a000380648000e0196000381c78000e1106000385798000e15f2000383598000e000e000380018004e0c82001381ad8004e1a6a001384628004e002200138009800660032001b83738006e1276001b80358006e12a2001b85cf8006e0e8e001b83a48006e0636001b818a8006e182e001b818482e4a0033000b000cc004c00330639000cc18f4003306c7000cc23ec00330883000cc0e3c00330005000cc18fc00330003000cc190400330011000cc193400330af9000cc2bcc003306b3000cc0d6c00330d35000cc231400330007000cc007c00330565000cc031c003300cd000cc0324003300cb000cc29bc003303c1000cc0efc00330c11000cc0eb400330b9f000cc2ef400330ce3000cc01ac0033093b000cc18740033001b000cc2934003308c3000cc0e44003300e9000cc0674003302fd000cc006400db0b750036c1ef400db05b70036c1e6400db05a70036c15d400db01bf0036c06f400db01cd0036c07b400db057b0036c15f400db02a70036c2e4c00db09610036c01d400db059f0036c01ec00db0ae70036c02bc0515001b80058006e0c72001b831e8006e0d8e001b847d8006e000a001b831f8006e0aca001b80038006e071e001b80018006e0c82001b81ad8006e1106001b80658006e0192001b80668006e0022001b857c8006e15e6001b83598006e1a6a001b84628006e1822001b85cf8006e19c6001b80358006e1276001b830e8006e177a001b81d68006e0c9a001b800f8006e018e001b85378006e184a001b857d8006e077e001b84a48006e19ae001b85848006e00e6001b80de8006e039a001b80f68006e04a2001b812c8006e002a001b803a8006e14a6001b800b8006e014e001b800d801b61702044e800cc002c0033038f000cc0d6c00330c11000cc2ef400330565000cc220c003305cf000cc0bf400330a67000cc2dd4003305b7000cc1e6400330791000cc0cfc00330343000cc15d40033057d000cc0a9c0033053d000cc2e4c0033071705734004e00160013831c8004e0c7a001383638004e11f6001380018004e0c82001384418004e15f2001385798004e0d66001380028004e0c7e001381c78004e06b60013869a8004e000e0013800f8004e06e6001382b28004e018e001380668004e0196001381e08004e00260019860b80066059e00198166800660f220019838e800660a860019829e8006606820019819f800660686001982ba8006617260019819a800660032006d8608801b6177a006d82cf801b615ce006d837680a3a0033000b000cc18e40033063d000cc1b1c003308fb000cc18fc0033035b000cc2bcc003306b3000cc0e7c003306e7000cc0d540033093b000cc01fc19a1) (ReplayFast.packedGroup 3 0x4380058010e0d6600438021801b6067e006d838e801b60e7a006d819c818420087000b0021c072c008706c70021c1acc00870c110021c2e7c00870ce30021c04e400870bbd0021c0eb400870d350021c252400870b930021c19540087059d0021c167c008701a50021c04340087073d0021c0a2c0087028f0021c0edc008703410021c14f40087086f0021c15d4008706910021c1e44008703850021c08ec008702390021c0e74008702ff0021c2e540087078f0021c1f34008708170021c0dbc0f0d00338005800ce06b600338608800ce0b4e003385c9800ce0b3a0033839e800ce0682003381a8800ce0aea00338177816da0037000b000dc18e40037063d000dc1b1c003706b3000dc220c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5650021c0f04008709490021c29dc008700430036c0eac00db05a70036c2e4c00db06550036c1cb400db059d0036c167c00db010d0036c1cf400db028f0036c0edc00db03410036c0d4400db05390036c21bc00db08bf0036c2cec00db03850036c0aa400db02590036c1ac400db036f0036c1f3400db04e70036c059c00db012f0036c01bc0795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x38f0021c0d6c00870c110021c2ef400870ae70021c1524008708830021c1bb4008701cd0021c072c008706c70021c2e7c00870ce30021c04e4008703ad0021c34d40087) (ReplayFast.packedGroup 0 0x87000b0021c1acc0087))))))
def a21 : List (Nat × Nat) := [(1,0x65f060810407e011), (3,0xcbe0ff06f830408203f), (9,0x7142000ff07e83c81dc0df06a02f81780bb), (12,0x6b107202000f207103201840bc0540278134060020), (13,0xcbe0ff066830408203f), (25,0x7f83f41e40ed07203841bc0d406803241820be), (33,0x3969b6cd6217107f83f41c80e106f03501980c906082e810804f026810407e010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x565003dc0efc00f70a6d003dc28ec00f7006d003dc193400f706a9003dc16cc00f70555003dc1e9400f703b3003dc1fa400f703b7003dc1c7c00f70777003dc0e7400f703ab003dc172c00f701cf03dd401be0c72006f831e801be1106006f8612801be0d8e006f847d801be000e006f8320801be11d6006f8461801be000a006f831f801be019a006f8064801be0196006f81d6801be00de007b81b2801ee0d52007b80368338a00df03ad0037c18e400df063d0037c220c00df0c250037c1b1c00df08fb0037c001c00df06410037c23ac00df0c170037c230c00df00b50037c02c400df00ab0037c02dc00df00030037c001400df063f0037c159400df00c70037c033400df00c90037c032c00df038f0037c2be400df06b30037c006c00df064d0037c01b400df09510037c2ea400df00430037c231400df01370037c01bc00f70cd9003dc057c0b95006f831c801be0c7a006f8359801be15f2006f85d4801be118a006f8461801be14de006f8363801be0cc6006f84a4801be0aca006f8039801be0caa006f8086801be1726006f82cf801be0b3a006f85dd801be11f6006f860b801be0036006f8326801be075a006f866b801be184a006f80c9801be032a006f8669801be06e2006f8037801ee0262007b824e801ee0102007b8250801ee0952007b83e6801ee10ca007b81ce801ee076e007b803d81dd2010309470040c25140103067b03f7401ee0016007b82a1801ee0a7a007b814a801ee052e007b8147801ee0a56007b8374801ee08da007b840e801ee049e007b8144801ee05da0be08039c16b400e705af0039c1ea400e7053d014b401be0c72006f8462801be14de006f81d6801be0c7a006f8612801be032a006f8669801be03d6006f866b801be0b6a006f8363801be15f2006f8331801be077e006f847d801be1292006f81d5801be0242006f808c801be0262006f8037801ce1a5e0073832a801ce09fe007380e8801ce0b5a0073853281f3a00df049d0037c087c00df09470037c251400df04f50037c143400df07e90037c074c00df08ed0037c174400df08630037c129c0d05006d857c801b6184a006d831c801b60c7a006d84a4801b60d8e006d8536801b615ea006d80e7801b60b9a006d83dd801b6034a069e8021c0e3c00870bbb0021c11bc008703d90021c2b540087024f0021c0a240087054901574006e0aca001b82d98006e0aaa001b83d28006e0b3a001b86788006e1726001b82d381dda000f000b0003c000c000f06390003c18f4000f06c70003c23ec000f00050003c18fc000f00c70003c0334000f00c90003c032c000f038f0003c220c000f0a6f0003c2be4000f06630003c2bcc000f0c250003c1974000f0afb0003c2524000f06b30003c0d6c000f00110003c34d4000f064d0003c2314000f0007000dc3044003703ad000dc2e7c00370ce3000dc006c008708c30021c305c008701390021c2c2c008701cf0021c07b4008700750021c010c00db093b0036c254c15e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x64d0043c0224010f0b6b0043c0c54010f00870045c2e4c011703090045c021401170ce10045c2f14011706e90045c0ae4011708c50045c2ee4011702650045c098c011703d90045c000407a9008980058022607420089831e802260d8e0089847d802260c820089805a8022601620089805580226016e008980668022601920089806580226071e00898441802260d66008981448022605520089803480226050e0089813e802260dd2008985fb8022607b2008981ea80226000208c48043c002c010f03650043c18f4010f06c70043c23ec010f06410043c02d4010f00b10043c02ac010f00c70043c0314010f00cd0043c0324010f00cb0043c0e3c010f06630043c220c010f03c10043c2524010f06b30043c0c54010f031d0043c2e4c010f06550043c0c24010f00850043c1ba4010f033b0043c15d4010f08b70043c054c010f00870044c01a40113027d0044c0f640113053700124021e07660087831e8021e11d6008783598021e19c2008785e28021e072a008784628021e0fc2008784088021e043e008780c38021e032a008782648021e0fd2008786698021e0a26008781b88021e0dde0087851580f5a010b02890042c0bb419c1008380058020e06ca008382d98020e0aaa008386ac8020e0f4a008385398020e10560083818a8020e057a008385c98020e0e8e008381988020e051206e8803dc18e400f7063d003dc309400f708eb003dc305c00f708c3003dc1b1c00f708fb003dc18fc00f7) (ReplayFast.packedGroup 2 0x3dc18f400f706c7003dc23ec00f70007003dc190400f700b5003dc02c400f700ab003dc02dc00f70003003dc001400f7063f003dc033400f700c9003dc032c00f7038f003dc29bc00f70af9003dc198c00f70af3003dc309400f70afb003dc0f0400f70949003dc1acc00f7007b0041c2544010703650041c020c010f))))
def a22 : List (Nat × Nat) := [(3,0x65f07f830408203f), (13,0x8003f41f20f207783901920c1), (33,0x4001fc0f207883bc1c80c105e02e808203f01d00b803c010), (54,0x197c38a08003c81c40dc06102f0134060020), (55,0x197c1de0cc060818408203f), (57,0x10007e83c41de0eb05f02f017603a), (61,0x68932f87141dc0e0066032418206e030813408203f), (64,0x35880b803c010007802800c004), (66,0x3f41e20ee0740324182091), (68,0x1a241fc0f106a0304162084030810407e010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1795 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1795 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1795 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1795 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1795 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1795 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1795 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1795 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1795 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1795 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1795 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1795 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1795 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1795 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1795 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1795 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1795 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1795 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1795 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1795 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1795 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1795 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1795 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1795 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1795 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1795 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1795 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1795 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1795 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1795 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1795 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1795 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1795 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1795 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1795 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1795 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1795 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1795 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1795 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1795 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1795 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1795 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1795 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1795 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1795 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1795 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1795 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1795 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1795 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1795 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1795 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1795 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1795 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1795 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1795 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1795 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1795 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1795 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1795 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1795 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1795 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1795 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1795 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1795 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1795 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1795 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1795 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1795 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1795 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1795 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1795 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1795 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1795 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1795 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1795 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1795 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1795 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1795 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1795 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1795 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1795 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1795 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1795 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1795 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1795 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1795 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1795 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1795 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1795 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1795 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1795 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1795 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1795 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1795 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1795 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1795 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1795 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1795 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1795 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1795 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1795 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1795 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1795 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1795 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1795 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1795 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1795 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1795 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1795 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1795 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1795 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1795 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1795 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1795 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1795 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1795 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1795 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1795 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1795 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1795 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1795 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1795 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1795 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1795 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1795 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1795 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1795 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1795 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1795 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1795 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1795 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1795 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1795 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1795 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1795 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1795 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1795 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1795 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 7, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1795 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8839) : outRef i%2≠0 → outRef i/2<1795 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8839 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8839 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8839 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8839 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8839 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8839 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8839 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8839 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8839 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8839 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8839 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8839 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8839 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8839 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8839 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8839 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8839 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8839 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8839 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8839 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8839 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8839 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8839 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8839 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8839 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8839 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8839 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8839 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 3, newAt (1792+i.val)<8839 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1795) : newAt i<8839 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
