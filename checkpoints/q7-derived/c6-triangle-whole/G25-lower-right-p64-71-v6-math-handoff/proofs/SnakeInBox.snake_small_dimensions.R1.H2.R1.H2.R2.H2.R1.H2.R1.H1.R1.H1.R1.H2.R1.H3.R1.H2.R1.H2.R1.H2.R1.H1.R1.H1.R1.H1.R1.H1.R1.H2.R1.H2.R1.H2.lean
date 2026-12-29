import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x809a019800c31734d03123a9cead0a2cea80a24ea380960188008e61085016235f016035d015e35c48cd29860178005fe62e6c39f0e6c3a08001fe50c2827f255427c254427a2538206081074c0558741055073d0e9414605042620e3dfb10c3c0c4095c255095020b02f40ba04cc130 else 0x52c150c50fd5090eea01e0c853c4518829380ad4420881fda03ae07581b6063816204680aa01d801cbe22ea103080a601c2580eb42568eb381860568112028806e0051c6075936087511d60d811d58f6a393ce4e4098e563954f583d5ce478156043809e01a801102b0ec83aa0eb6042) else (if page < 3 then 0x80be021802d0ae42ad0ac42bd55442b555542ca0cc823dfd24115051831167e3dfcf8852fd64352f966f7f41fbe39c4e755138e77820a070819a05c80ba0208028c50312554c55355a92ef4bc82f2d519572ca942a58a9c52dd5842a6d5bc82c609f240c908511890a5121fdc1629444 else (if page < 4 then 0x75418cb752dd4773f981273d98106e3da076c81bd26f39b526005b4965fd97b65e991b64bd923647991c5e1d786628986061a18625f917e34dcd623835e07c81d20d383260aa821607b81ce069817e04c80c602380355cc5a055cd573d6805745252497526345f20c781c6067817604a else 0x3148bcf2a78966244475f1bd058d0f10323088816b03d1e887e89e3478f9faa77a1df1769dda675f5f8d74e1d3e74eded874f5c526ee5bbd7b45bbf7b4da5f6989a5c6991a6053bd8cf7b7d3534d9dde37105d987789bc849a126b6ced18b4621a466945a506901d1d6951a53693dd4e))) else (if page < 7 then (if page < 6 then 0x1f5c7cb1e9c7991e107781dbc76e1dad6a5583d32d18d500d3d0860e1818cf42dd05ee2c84a49223483513004b512ac4a2126446a116c44b10e04210fb43d65cf17195c016fc5b7d6da5b396be5a4168359a165b59295e757495c456d15a0563555b51c90bb4168f8a3aece7c3624d3e else 0x366cd9232fccbe3264c93322cc8531f4b652d44b442ce4b1b2c68b182c54b132b8cad92b40ac82af4ab22aa8a32289ca1d284ca0527d09f327c89f027b89ed27209be26d89b226b49a9268c99e2654992263497121d486b2174852212082e20b4829209482420887f11fbc7e71f807de) else (if page < 8 then 0x3606e503586de03546d917485c009982640980256093413204b80c6030c0b902c828409c015c05440e384761105a595f6524d3034c052f34bc92ea4ba52e84b7d2dd4b6cfee3ed0fb33ec8fb13ec0faf3cb4f233bd8ef53bd0ef33bc8ef13b00e1c384cdff3784de0377cdde3774dac else (if page < 9 then 0x7881de06c4db307385b267369cd65ea9cd46c8d7956c7d7946c75a9b5f9958a59216c75b0d6c259b9658595565334e96735965646258559956593f256515801984655570865356755971949588560c0a348cc8f523e0e65457c6f334f46e746ec6eb34d40e534c40e434bcc8731e4c78 else 0x843e10e843610b842a1098422107841a105840e10200f43581a0d03c5f6ddf5725c34f6a25c996a5493338cde071c1070b65d9951409175d408c706306d2de27b1a87353cc1741e507d4c4d2465d09f397e01d5a7e45d067ab1f797261ee87d55f3c6cb9f316a59b016c01aff702dd73)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x24ac0035c6803a0b15c8472351863085db968e97a52285c27169001531c8c6f004c5b616a401800586c11ae06b71ad86b41af06b54060f4e38e536a31d8c75587d5675415636594963c58ed5b955f557c52a43c616fd69359b166b013c10550dd6c05b05e1e48a1ddc455972a847a115 else 0x3088d571a3ca781a10a5c1ec40df013922e29b013a00e1fa829994f20a7522d041003764183560131e615d910cf08a0f47010d08a413436a0dac3404a000d958d40071c8c0fe0d6528824649293d6835f35003791c003420de97838444bb84d6018b58c87141aa400613746ad3c24d43) else (if page < 13 then 0x1aa01072975ab9341c8d58464d172a187473a00e860629a3d4e54e5234556a9506dae23510f4a3d2d281052cc5e3db4285013495b3d88d166b819ac355813f29aca684a24d1101a8a760d05dd60d81021724436d22edaf76bd9f2c4b3d634844d3dd39017c75f20a572268aa465c196a else (if page < 14 then 0xb942f40bd43440d40368551508441fd0800cf03660b6019e19d419a1a6800065c5df777e98f10695777612184608e011a046d911643d9137829e057805e035715bca7961e5f6db01d1656581e0ba98307965e5c730def0642d9096421d6805001c40d0cb963074a6d23a41bc45cccf9 else 0x375828639590c7da1d754d018476029baf6ea0bfc0ba57d6660c34e0b7d06924609a63738dcf300cbd02288c0419c927841e06943058a8a2ee428709c8d146144f800b059582cf81e003e40fa37bcfd7123c83f4a3128249fd4cf0db00463068c1c30601cb3404d130b842e007341c9))) else (if page < 18 then (if page < 16 then 0xa1936106f81bd09dc2925d10921558d58f55a891273286f80b1c7b35c95ad038fce49342c6860a08f722a5d27c3d70a5e146491735341d4351ce304cd0e4b073990e497133e5bcc0e233f889f3584d5e3a5072d3a74e911b2893c1b2c2413574d1b25086ce1a806aa3ded8b73d7cc96 else (if page < 17 then 0x5ef160d292088c7044611354466d8469c9a53b8d0a1ffcbd1557db0d5e855643678f602e01df672fc2d94ce14f84d0c8bc0d6cd4e0b78bc206dd2541be4c1022d070a232470c2f0470724801d909e025b559556b7cb536b50e150652a94ab3d40e3b541d61e56e936c406943955a0da4 else 0x41b5cc938d5d7b7774de63ee0e3c72306a423788dd4bf069222e12e441c54ed4c50c593e11ba563d5b08225928b1d195e92e7956925f906719b0b8c69a88e400b88b755848e533748b529c2117745cc000a70d9f4bbce3638b19a62938d0920d09f82c800335578c0155706a569e1773)) else (if page < 19 then 0x75e87400e308533c45a066749a16679cef019bc22426419cd1f11901269c7694cd877a5c5da67108c3ef390476a101c69f360d4ea609082c07901151378eb51390a6e240131735402c33b447887390e5a6e487ab39fca830ddd61d0b2c19806642bb068858e15f0c026ecd7e0461da75 else (if page < 20 then 0x34ceb70ce46881b8c6db22b82711a0419c1b681ac071c08d22bc8c122a00db308046f669c8c009cc8c5022cc1f056c8016798ab50d2527968b5cc73da48b208ad9e3679022a08b09131bdd975651c8f208b433b30798db1b0ca586a3da3122d8a5327f59d127acb1249258e408988d8 else 0x212119f467a2fb927d38c88c7407c8ca10984292a7c3f51044bdb10a0414394cc09145533729a53332f4c3f3237cb730ce06850d5035d19f067e1a74e450ce86f239106e8672c0894a146821a8867b22fc8c41a719cc1a1c709)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x84d86dd1c661360a0cb9f84da13684da13684da13684da13684da13684d815184d8df484da13684da13684da13684d9ab184d87961a3213684d8bab84d90b71b7213619a822784d87cb080a13684da136233613667ec22467f99e409bc00139a0e6629a8d2a00009671de0c150794c2e else 0x342213684d8be6088c26e09c613660f470984da13684da13684d88bc84d804e1ba613639b4e48357c66c84da13684da13684da13684da136308566784da13684da13684da13684da13684d86da84d87cc84d822984da1363d8e13604121360f648ba1a00d1f5ba4db084d8e632346136) else (if page < 3 then 0x6c9213684da13684da13684d8e6e1a3613684d992884d867e84d87d01c603f12ea213684d8728102808936903dd84da13684da13622be1361fa613684da13684da13684da13684da12884da13684d8a7684da13684da13684da13684da13684d8d0a84da13684da13684d926e84da136 else (if page < 4 then 0x84da13684da13684da1361a6613684da13684d890084d8d25609613684d8ac084da136104a13684da13684da13684da13684da13684da1363d8613684da13684da13684d88d51a1213684da13684da13684da13684d86b284d8dbe84da13622ee13684da1361f347d184da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684d867884da13684da13684d86e43db613669521361a3899c84da13684da13684da13684da136696213684da13684da13684da13684da1361c98abf84da1363d8a13684da13684da136))) else (if page < 7 then (if page < 6 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136) else (if page < 8 then 0x2e4e13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else (if page < 9 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136) else (if page < 13 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else (if page < 14 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da1360fc213684da13684da13684da13684da13684da13684da13684da13684da136))) else (if page < 18 then (if page < 16 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684d8e4584da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else (if page < 17 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136)) else (if page < 19 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else (if page < 20 then 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136 else 0x84da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da13684da136)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12d08fcb423b2d08ced01880b401bb406202d012e202d0128037680c405a02bd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423b2908cf103480c4053880a404e009ce037013801f380dc05e027dc05e027003e701b80a404fb80a404e007dc05e029013e1010807c0338404201f00ec7c23b1f08cc7c223840be02100fdf00f805c01ff00d805c01f0807c03600f8e84663a111ba01d00a8036d80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403764032015004e402e015004d701b807c02fb807c02e007ae03700c805f700c805c00fb807c0320179e02f00f803e780bc01e007bc03e00f003de01f007802ef00f804401f0d084cd016807401b6807401a0059a02d006802e6807401a00bb403a00d005c9014806401324052009002d20190048016900c802400f48044012007,0xa450a2f0a190a0309d509a7097a094c091e08f108c3089608690853083d082707f907cc079e07700743071506e806bb068d065f06490633061d05ef05c1059505680552053c050e04e004b204850457042a03fd03cf03a303750348031a02ed02c0029202640237020a01dd01c70199016c013e011000e300b50087005a002d0000) else (0x1c40c2051026f1030814409f840a204f024e102f814409f4409e04b007d3423bb40a204d006ed028813408bb40a204d025cf026812c0174908fe102c8144093a40a2049004d1c21f54092045002d042774109bd0425f41096d042534108fd0423b4108cd0018004101f00f00700300107e03b01b807ff01d80dc05f3b08fcec23b7607b01d806eec0f603b015dd80ec05601bbb01f80ec05737097cdc25b37094cdc23f3708ecdc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017b701f80dc02f6e03f01b809edc07203700bf102080c405bc406202d014c101880b4053c4082031017f101880bc0530406202f014f101880bc05b0406202f016e202f01680a65e12d9784a65e11f9784765e119e206f01880bf780c405e00fc405e027007e202f015803e5a129,0x999096b093d090f08e108b3089d086f0841081307e507cf07a10773075d072f0719070306ed06d706c106ab0695067f061b05ee05c105ab059505660537050804d904c304ad04970481046b045503f103c2039303640335030602d702a9027b024d021f01f101c301950167013a0124010e00f800e200cc009e0070004300160000)) else (if page < 3 then (0xb8847ee211db88466040e2051018f10348144063c40da051018f103681a4063c40da069028f10378144063c40de069028f103781b40636f0b4dbc28b6f086f1037813c05fc40de067017db42bf0207d03881b7e81b409a02dfa07103680b7e81c40da04dfa0710368197e81b40d604dfa07103681aed210db48427881a4092029e206903280a7881a40ca049e206903380a6c2141b084dec212fb084b6c211fb08476c2119810308174043840ba051010e102e81640a3840be059028e102f81740b3840be04f00fe102f815c03f840be05b00fe102f816c09f0207d0308177e817409a01dfa05d02a8077e81840ba01dfa06102e8137e81840ba055fa05d02d8077e81840ba05bac8546b214bc20590248067081640aa019c205902a8127081640ae019c205902b8126a210fe20610288047881840a2049,0x9bc09a60990097a094b091d08ef08c1089308650837080907f307dd07c70799076b0755072606f806ca069c066e0640061205fc05e605b8058a055c052e0518050204ec04d604c004aa049404650437040903db03ad037f0351032302f502c60298026a023c020e01e001b20184016e0158012a00fc00ce00a00072005c002e0000) else (if page < 4 then (0xeb05d82bc157760af055822fac1760ad055dd82bc15a0abe705b82bc14f6e0af053821f9c16e0a9053db82a414e087c1050827c1334209f04c82468413a09b04aed82ec13a09bbb04f8274137ae0b704f825edc13e097043eb82dc132097cf057824411f9e09f048823ebc13e091047d0827412208dcd056827411b9a0ad04882373413a091046d6827412208dcd048823410b5a0910468216b412208d045d08264122089c90548244113520990488226a4122089043cc82441120878103e81840830207d0388186fe17dbf84eefe137be85c6fa161be8536fa141be84eefa137be84befa12dbe84a6fa11fbe8476fa119fa0750368176040fa075036fd03d81b40bbf40f607502efd03d81d40db0207d03d8177e81ec0b603bfa07b03580eff81f40f603bee06702b80dee2161b884dee212fb884b6e2129,0x9c4099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a004710442041303e403b503860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c020e01df01b101830155012600f800ca009c006e00580042002c00160000) else (0x2840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d89004c3801e1400b0107c83c41830107f83e41e3fe0fb06d82effc1f60eb05dc041f20f707afc83dc1ae0b7ff07c83dc16ffe0ef06782bfc41de0cf057f6839419a0ad8083e41e20e9f90748324153f20f107482a7e41d20e5054fc83a41ca0c9f9074839c153fe0df067827fe41b20c904cfc83641aa099f906c8354193f20d906b8267e41b20d7064f88344192091f10688334123a20cd0648247c41a20cf048e8833c19a091de068033c1940c6047013b3c19a0cb045ed833c19a0cbc105f02f01700b00500102000c105f02f01700b00207f82fc1760b7bf05d82dc13f7e0bb05b82bf0417e0bb05bfd02f81780bb05902a8135f60bb04d80efec1760ab01dfb02f81700b7059029812dee0b704b80dedc14e09701bf882c4152091f105882b4123820b10568246c415a0a9048e082c415a0a9f105882bc123820b10578246c415e0ad048f782c415e0ab,0xb360b210b0c0af70ae20acd0ab80aa30a8e0a790a640a4f0a3a0a2509f509c5099609670937090808d908aa087b084c081c07ed07be078f07600731070206d306a406750646061705e805b9058a055b052c04d604a70478042203cb039c036d033e030f02b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x7f02a013007e01400630015009802000a0031fc09e04c01f803c018c004f026008001e00c7f027013007e00e00630013809802000700315c09c04c00b8038018ac04e026005801c00c54027013002800e0063f81e009303f01c3f81c009303f0183f818009303f010380180060020004ff815c09303f00bbf815809303f00b3f815807e016004f00158040016004ff812607e011ff027812607e00f7f02780fc01e009e0027812604000f7f027012607e00e7f026012607e00c60026012604000c7f03c012007e0380043f81c009003f0180021fc0ce04801f809c010fe06602400fc04c0087f032012007e0240043f815c09003f00b8021fc0ac04801f8058010fe05402400fc0280087f02400fc0230087f027812007e00f0043f813009003f0060021fc09003f004c02101040fe81f7ec0f7f2079f703bfa81d7cc0e7e2071ef037f681b7a40d3ce067e5032ef817f740bbb605bd902ceb815f540aba2051cb025d880c6bc05f5a02dab015d480a69c04f4a025,0xba70b5e0b150acc0a830a3a09f109a8095f091608da089e0862082607ea07ae07720736070706cb068f0653061705db059f0556050d04c4047b043203e903a00357031b02d20289024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1fc0ac05401f8058028c005602a008002c0147803000e0040011f003000c0040011e002b808002e011ff02b00fc02c011e002b008002c011ff02a00fc028011e002a0080028011ff02780fc07300f7f038013c07e030007bf819c09e03f013803dfc0cc04f01f809801ec004f01cc08001ef006002780e004000f70030013c060020007b3018009e026010003d900c004f012008001ec0057027808002e00f7f02b013c07e016007b0015809e02000b003dfc0a804f01f805001ec0054027808002800f7f02780fc02300f60027808002300f7f03c013807e0380073f81c009c03f0180039fc0ce04e01f809c01cfe06602700fc04c00e7f032013807e0240073001380730200073c018009c0380100039c00c004e018008001cce060027009c04000e66030013804c02000732018009c0240100039fc0ae04e01f805c01cc0057027008002e00e7f02b013807e0160072b013807301600733015809c02600b0039800ac04e010005801cae056027005c02c00e7f02a013807e01400730015009c02000a00395c0a804e00b805001cfe04e01f804601cc004f027008001e00e7f03c013007e0380063f81c009803f0180031fc0ce04c01f809c018fe06602600fc04c00c7f032013007e0240063001300730200063c01800980380100031c00c004c0180080018ce060026009c04000c66030013004c0200063201800980240100031980ae04c013005c018c0057026008002e00c7f02b013007e01600633015809802600b0031800ac04c0100058018,0x117d113410eb10af107310370ffb0fbf0f830f470f0b0ec20e790e300df40dab0d620d190cd00c870c3e0bf50bac0b630b270aeb0aa20a590a1009c7097e094208f908b00867081e07d5078c074306fa06be0675062c05e3059a0551050804cc0483043a03f103a8035f031602da0291024801ff01b6016d012400db009200490000)) else (if page < 8 then (0x15402a005aa01d00af402a005aa01900ae402a005e806402bb009d40272c01e00bac01e00bd803c01758034017e00d005dc012007f004801e50068016a00d002d4012005d00480163005cc0171801e60078c00bd00e5bb08d5ffc0f003f01cc0e1fc0f007001f80e0060fe07803300fc0700267003000e60600207803801800700300103c019c0c00380138081c00ce060018009c040cc06001cc098040f006603000e004c0207003301800600260103c01900c00380120081c00c80600180090040cc06403000980480207f038015c07e03000bb0015c07302000bbc01800ae038010005dc00c0057018008002ece06002b809c04001766030015c04c02000bb201800ae024010005dfc0f005601f80e002cfe07002b00fc0600166002b00e604001678030015807002000b3801800ac03001000599c0c0056013808002ccc06002b009804001664030015804802000b30015c0ac02000b8059fc0f005401f80e0028fe07002a00fc0600147f033015007e02600a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051800ae054010005c028,0xd5d0d3c0d1b0cfc0cdb0cbc0c9d0c8b0c790c580c380c190bf90bdb0bbc0b9e0b7e0b5f0b400b220b0f0afd0aea0ad80ac50aad0a950a590a1009c7098b094208f908b00874082b07e207990750070706be0682063905f005a7055e051504cc0483044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 9 then (0xc105e82efe41720b7f405e02e01640a404a7a8257d414b4a095e50568297941520a5a90528216b41520a5d504e82567412a085d504c82566412a0859d04c8256541272e089043fd03a8157e81d40cbec0e7dc0e7d40e7bc0da06bee06f033f7034819f781a40cf9408a025e606be6067e6065b604b00df702f815fb81640af640ae047be05902bdd02c81579804ed804f9816eb804f9815ed815ea804f98156d8156880c402a01300900450027d01e80ef90148067901b8067901b80a6080e406fd402bd404b28057a80e7900ae50168096d0128017280a404b4809400b680a404b5808e7011ca023,0x7440722070006b706a2068d067806560634061205f005ce05ac058a056805460531050f04ee04cd04b904a504910470044f042e040d03ec03d803c403b0038f036e034d032c030b02ea02d602c202ae029a02860272025e024a023601df01be019e017e015e013d01290115010200ee00db00ba009a007900590039002600130000) else (0xd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b50581b4c57faa808604200180096e0ae04f017808203701800bc04001f00746013006102480e006e02000f80640297e03f81f40f407102f00f805fcc0d6064031c10d0007c83d81ca0c505c7f83c81de0e4067828a000c205e02c014007c02000f806801dfe0f206f835013e092ff07903c41de0e40517f83c81be0d4067824a7407a01f00f007602a00d54024c0510007c83d81e20e505c47809e03e010007c0340168f01780b603e01d808003e016de05f027c126091047df028013e0930475c0100071036018409e030017d782881240910478212e008003881a00c204f01800be3c05e01f008003e01a00b58010006102f01700a0020f006c83001320780380120081b20c004e02640f00480200073c81be0d4067827c1252e03700f806002f015009ac006102f01700b00500105c00fa07503881b80ba0500185c010007103601a00a0030f0060022810c08403801030417604101dd102481140860427c83d41abf20f5072f683ac157de0ed075f4839c14fda0e5062f683a41cbe40ea0730390145be0db065ef83741b7be0d906bec835412bba0d906af903681ac0d40496d824f5c127aa093bd05d8276f41760ad,0xe800e680e500e380e200e080df00dd80dc00da80d900d780d600d210c970c190bb50b790b2f0ae60a690a2009d7098e0937091508cb0874081007c7078b072706de067a062305cc0569050604bd0466040f03ab035402fe02cf02930271024f022d020b01e901c701a5016901470125010300e100bf0083006e0059004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xf406e01f00f007603001780a804c01a84012003001000480180090007f83c81c80d406782f816e0a204901fa3010804c00e005002000c80580280100030012b00d805e01f00ec06002d010007c03a0160067903981c80cd05e02ec1600ad052028bc81da0e606682b4145d00b805b82c01520a004c822006fc00d006002c013c09c0488238118020f907883b81d80d00587883a01700ad0548298123b80cd05e02741340859e04c02000c205e02c012408a03e01b808003e01a00cf0037c1b40d6067027b901a80cc06402d01580a80220097203501980c8022009002800c004b781c80d4066032008abe07203501980c8022e405a02b015004401200500180095903901680ac0540094340e405a02b01500250f011004801400600242404401200500180097d03a00f007003201200525a07401e00e006402400a4a40e803c01c00c80480148f81d007803801900900291903a00f007003201200528207401e00e006402400a4740e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040ba45a9051008ae8169c144022e046ed07001836d1abc1ac0d402b0153581a1c19c04ee5c70307303900cc064e58717073019b961c0c1c8064e2c6ed0720193811b641b405adb46b106a01536c1abc1a8054d606870660132c015541240900090042bf1554124012ed473f07903c00e4070eac72d07501aba01c5c1d406aaa808a0420028009550114086005001b441974190048ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07eeac72fe046db,0x11f41178112110960ffe0f670eea0ea10e310db40d6b0d150ccc0c1b0bd20b630af40aaa0a6009f109a7095d091308c90872081b07c4076d071606bf06680636060405d205a0056e053c050a04be048c0440040e03dc03aa03780346031402e202960264021801e601b401750136010400d200ad00970081006b0055003000180000) else (0x1c00de06002f813e09c04d026012c020e204d80be057020809a3009802c015c07003701000640296007002000fa06102f016004001d8c02600b003801b808003e01900a7e02000fa06c02a80f007602000f8077801b00c005e827813809904b00800314104e01f407803801900c005a02000e8017901680a8037011006402e00a0025f01f808003e81d00c205b01e00eef811c04e02000fa05b01e00ec04001d9700f806e03001780a801c007aa800a00300135883ce3806102a80ec03e01dee06f033c19a0c6047013a20090038818406001f00880380197c07e02000fa06c030816c07803baa8085005001aaa02100140060025e02c015a0aa05202323c09e02f00f807602000f807401dc80d406401b80bc04e0220090028009c406082ffc81c80cf064831c1760a204e8248122084e200ce5e0a804c01c80b405802b00e0060029013008804001900b0048015d00bb05c02b41520a4051024812208601642009003700f805c0200090027803a01800b805702b01520a605200c3ab1c0c0e206f03200beb810007103701a009a03e01800bc04c00eae04001c40dc06c02800f806002f013003b880ae03b00e006002f013008003e0160075f010007d03a01b00b803ca804c00e00600290130080032016002f5638181a80cc0649c02e011004802000f005001800936037819c07c03801b80c802dc80b4056011006402a012005001b8814105701ec06002f010007c01d7c04001f40f407103280f38813608f015c070026010007c035e80d803e01d80c005a02a012006a5807103280ec05e02d9702b80dc03701800bc05201f0077d03881b807c03b01800bc05a0290135d82b810007d03a01c40dc06c03400f8076030017803a300f907b03a017009803c01d407002000c805a320bb05702780dc03e01d80c005e02000f805801d5c08003e81d00e206b01f00ec06002f0076683241480990460217761abf8019a0be05c02b813c09c030010003fe20c105f02f01700a00204f02600bc05801f008003e01900b0038011d58e060e403501980c95007603400f806e03201800a404c02400b4e02000fa07402d80ec04001d00a4c0160088024010006802800c004d006682c01440a004c824812208e0085401d00d003c01c00c806002901300900296c03801b40d406402600b2a010007d03d01c40ca03c01c00c0052026,0x1acd1a501a061995192418b3183617b9172e16bf164e15d0156c153a152214d81482141113a0136e132f12e6127511f911d6114c1136105d0fd30f6f0ef20ea60e1c0d920d070cb00c330bf40b850b210ab20a4109ea0979090a08c0084f07d30722068a05e5055b051204fa047d0427039d035102c7025701e8016b00e1008a0000)) else (if page < 13 then (0x8e02700c205b01d808003a014afc09300e804401a0068003e81e80aa03b010007c03bc404e824fab1c0c38817f05401c40c802d01480923009802c00e00620290128080033d00e070007d03a01ac0760300168092000fa07402d80f807803b0150076c00e004001f40c2057010007402f2c05601f40ca03c01800b40552e05701c40ce03e01b80c005e02a8802400e2061018008002200e00478833c17c0af053024788093020f1025c07103580f806002f014cb00e206b01e00ec06002d0127883b81d80e806482bc122070b401e00e00690330190091f20e505e02dc15a093be04a015008003e81e80ca03c01c00c0052026e203d81c80be05802b41520930165f8056024c0597c04001f40e605c01e47807c037010007c034011003fb01f80f007703781a80c80560115f010007d03a01ac07803b016ce825807a01f00f00760300168090017c80d406401b80a404e0120050012f812c05d82000fa07101e00ec06002d00df1028208003e8194078030016cb00fa06b01e00ec06002d0127c83a817c0bc05b82bc15a093e202b814009f04982438813602c815c082026c004c010407c038018008003a019007801ef811c07e02ec13808003e81b009a03c01d808003b7c08e03f017609c04001f40b803c01d809404001de5c7030be03c81e00e607202000fa07a03300f25804d01e00c005a02a012554017807c01e004b003800fa07103081600a002000ed702780dc05e01f00c005e026010007c02c00ee202cf0008203e01e00e006002f015009804000eeac7030b802000e206c028011406002fff07903bc1c80af0514b807c03701800bc0540290076001d008203e01e00e00640300120074033de0eb05f02f0176093ed07582f81780bb049f0235783681ac0d4e2010407fd00dda06a0330193811ac7880c5022cb80dc03e01b80c005e02a014f602ec1600ad0510248118086ad051024812208d0435a604e0072d3026003174014409e011007bb817c0b005782a811ddc0be05782a814c08e,0x16f0168c164015dd15ba153a14c914b1144e13de136d13091298122711de11bb115710f3109010390ff00f580ee70eb50e6b0e070d970d330cb50c460bbb0b570af30a900a4609fc097208cd0828078e073706f8068705f005da055004d00487042303990350030702c802a50266024e022b01c70164011b00f600d1009200490000) else (if page < 14 then (0x12c03600f006002d01200329806c02e014009a0440065300d805c028013409400c8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d0050b802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d1c02e00f004001d00d00323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c02e00f004001d00d00523805c01e008003a0140067703041760af056823be41ec0e506c03241710007c83d81e80c905c6e02f013a09a04a023230058010006402c008c40520250118088042f402e01600a90530223a01700b005482901114a035013809804b0055180ac04e024011c00d46033013809004700376037019a0ca0620233701a00cd0650310119d80dc068033419408c8003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee05f7003641ac0d406402625006801800a404c008de05f027c1340960476802c012208e04602225806c01800b405400cd805c026412c0940444001fe0f6077037817d0007f83e81ec0de05f7402e01600a90530293f01e00ed0750390199d80bc05802b415408cec05e02c015a0a40467602f015a0aa0520233f01e00ed07503901591804c0094040019007801e3007502c00800320088f02780bc03b010007c02c00ee2030012607d010007f880c004981f40bc0208f827010007d02d80ec04001de2024c0400198c01840ae03701000640117e04001fc0f406102b80f806fc0c1e4023,0x137d132612cf1278122111ca1173111c10c5106e10170fc00f690f120ebb0e640e0d0db60d5f0d160ccd0c830c3a0bf00ba70b5e0b150acb0a810a3709ee09a5095c091208c8087f083507eb07a20759070f06c6067c063305ea05a00557050d04c3047a043103e8039f0356030d02b6026c020801be0174011000e0008900250000) else (0x11c016808003a01a002dc02b41520a60488223b01780ad0548244119ca0cd05e02b415408ce203fc1f40f9077037bfc1d60cf06682ec15bc4080030417009102073832416e0a90520222dc1600a9052026410f0007f83e41aa0b704cf101f20c905802a41334005d820008203b0104b007602f01680a4019cc0ae054029c10dbe09804b823e5c11e05b82b80dc03701800bc04001f00d003ab010004101d80e006002f016809004000cfc04001f40e8071037018409a03c0185841f808003e81e80b803c0100074035d80dc05d82c015a09d04600ec05801ce806c02e016e0a905002641100370147403601700b705802a413208801b80a2000fa07403881840bc04d01e0083000d804101d80e005e02d01200823c05e01f00dc04001f00d0067e81e80e206102f01340780208c012407002000c80580297c04001f40f405502280f2e008003881b00d004f0184600c205701b8080032014b002000c205c02b81400417c04001f40e805b01d8076c007d030813c09a04100fcb80dc03e01800bc04c00b8e017007802000e80500172c03881b007602f0168093e41ce0d8068033c192088be01f40f4074038818405b1c03e818404001d00a0033fc19e0be04f826812c08eaf01f80be05a02b013803d4803401600a004902200221c04e00f004001e00a00343809c02e008003c014006b401e00d206603201200516e03f01bc0d406602700baa007002881380980480085600f005902b0150090018be02000fa07a03a01b00797c04001f40f407402e00f2f807d03d01d00d805c01e5b80fc07003781a80cc04e9701b807c030017809801d0c026007002000d0050012c008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e005202601200225006801c00c00520260124b00d803c01800b40540249601b007802d01500900192c01e00c005a02a01200325006801c00c00520240044a00700300148098048008,0x164915ff15b6156d152414da1491144713fe13b5136b132112d7128d12511222118a1100108310050f880f0b0e8e0e1e0dae0d4a0ce80c910c3a0be30b8c0b350ade0a870a3009d90982092c08d5087e082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 18 then (if page < 16 then (0x2fa07a01f00f00760300168090017f20f106082f81780b805781037604600c205a01b8080032008e046af08c01840b40370100064011c401800bc05202000f80640173a035816c07c03c01d802eaa022810c0848f01840ae03e01b808003e01ae046af02d01580a9c08d860d502d015b811abc1ae05a02a6ec0e205040c205a01f008003e01d00d7e03c01d40e405e02c015a0aa0524600b003701000740320168e00f004001d00d006401974015c0980170088031d041fc09303f7c83d01780ad054824e5804d01e00bc05a02a014ca015006801b80bc05a0299401c40ce03701800a40491802c00dc04001f00c80528203b01800b404001d005df010007d03d019407802dbe03f010007d03d015403b7c04001f40d806102a80f38812e038819c07c02f016c700fa05501d808003e01de202b805e02d00f80740231c03e815407802000e806a5c04f01f00c005e02a0134a006e03001780b40520089401c40ca03801800a404df20c905482981480880146082f81760a904c82440812c03e81c407602f01680a65003701800b40520260047583341780bb05802b41197c04001f40e807103580ef0417c0bb05482801220408003fc1f20e505b82a40f12c01e00c005a02a00e80165004901c00c005202601247013805c02080740340199b81d80dc068033811804d2903b01b80d0067023009a5e07a03701b00d604a0154b40ec05e02c015c08c016be81e80dc06c03581280551903d01b80d806b02500aa3207402e01600aa04400a4740f405e02e016c09401a8e81d00b805802a81100291d02500a803400e006002e3e07603701a00ce04601347c0e806c0340194088024a081e80bc05c02d81280354103a01700b005502200523805c01d808003e01d00a4700fa05b01d808003a014be02000fa074030813405b760b0056829012208be201fc0fa07101780b65806c01e00c005a023,0x1596152514c2145c13e91385132e12fc12981259121a11db115b10eb1094103d0ff10fbf0f760f1f0ec80e710e1a0dc30d6c0d150cbe0c670c100bb90b620b0b0ab40a5d0a0709b1095a090308ad0856080007a9075206fb06a4064d05f6059f054804f1049a044303ec0395033e02e70290023901e2018b013400dd0094004a0000) else (if page < 17 then (0xf406e03601aa0cd042d5507f038014409203f0182d415541fc09c04901f80395541fc0a204c02480fc018f906a833419209da083f81f807e035019807803801900b40272e02780f807603001780b404dc08d5e013ed4703f907903c41d40e90517703b01b60d0067833418808e0274a00d003801b80c005e0290125d0057026005c018a082000c205e02a80f00700320120083b501c80d406603201680ac054e203e41d00c90548264129f20e80680334192099042eb102d01580a97e01e20e806682ec1700a204900b00517c09602000fa06b01e00ec06002dba00a204f024803df20f607403541920b8e2028e3805c01e00ec04001f00e8033880c10580264122040ff06f034019e0ca057824409dc407f83e41820910207102f811c04e02000fa06c030810403a0198f01840b603e01d808003e00eb704b80fc070035019807c03001780a804dc40a082000fa0610100074019c08d5e0e0030817c0a801fe2047415006801800a40400190045f010007d03881ac0b803be046af08c01840b40370100074032016b002000fa06102a81400920208e02700c205b01d808003a0198003e81840b605001f00ec04001f00b4600c205501b808003e0198f01840b603e01d808003e016e046af070017c0b405400fc780bc03e01d808003e01d00b4001840b805702800f806e02000f806a5007103280e006002900471023c03e017808003e019005f100dc03e01800bc04001f00c8038017bb00b405602a6b106b81680a9bb01b40d606a63706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276db07001836d83680b5970180040c680ae01768606401235883581a805602a5fa05602a0058028,0x13ac1363130a12b11258121c1191112d110810f010a710370fd30f940f160eb00e590e030dd10d510ce00ca10c580c420bde0b940b310ae70a5c09f8096d090908b0083f07e80768070406a0062305cc0568050f04ab042e03d7037302f502c30291025f023a021501f001cb01a60181015c0137011200ed00c800a3007e003f0000) else (0xe203801800ae04f02000e206002000c3341780b005682a8149c407c832415a0a904c80a3e41ca0cd06482b7e41e80e706c03241700b7aaa0c0054028812404001455506002b814409202000bafc03e41ce0b805b82c015a0a90147a83c81cc0e406682ec1600ad0514641e00c005d81f40f4074038017008003c01c00c806202000e8053c018009c04001f40e807002d810007602000cc001f40d806102e015c0a003c01b80800335541c00c005102480c00540204001840b805702800dc04001900a70235787101e40f0070027010007d03d01c00ca06102a008003a019aaa0c806002881240480205c010007d03881940a00490187903981c80de068033c19a0af051023809d5541e40f0060028812407002055506403001440920240100045d00dda07d036819805bc407c835c17c0a604ced833417609d04a0233811abc12774014409800c5f010007d03981b0079c08d5e16007002000fa05a02a008003a017fe07903800fc06a03301900c136033815c07c03801b80c804c01fd620f203501980c805a02a5d2051027813801e00e5f02e00f907b036017008003e81c40dc06b01d80c2aa004f000fa06102d814008203e018008003ff20f205d82dc13e09d04c824ac008003081540a004d0100067a001c80b405602a004801400600258010006102a814004001d00cf6a2d382880b405602a58010007d03081540a002000cf6a02d01580a80238e01f40b603b0100074033c407e030010007d02a810404001de7c6edec05d82c015a0aa054fe02000fa06c03081780b605001d8082ec0b805001f00ec06e02f014808003a0110070032fc07101f20f2078833014409201600a2aa83301800a20260103880f907903c41980ad05482880515541fc0a805101f8051c407903c41d00b805782a41440920485d0051027012401c94012407003701800bc052024aaa0c0051026012404000c55506002881380920200072aa830014409e049010003dabc1e407203501980c80220050018009abc1c006002d01580a9f808003e81d00c205e02d8140076020d5e0e006a01800b405602a71025e0fc04e02000fa07402e00e004001d00a7c83c81b40d904c824b880e406a032018a084,0x191c189e185517fe17c2176c171316ba164715d714fe146713dd13771307122c11d3116f10e5107f10190fcd0f830f3a0f150ee30e990e0c0da90d380cdf0c930bee0bd60b590af60a920a1f09bb096f090b08cc0875080407ec07a307260682060205b6054504f9047b043c03d8037f032602cd024d02010184012b0093004a0000))) else (if page < 19 then (0x7101f20f106082b6e8071015e09d0488088032017b0054018008003781b40c205e02e013008203e01e0080032010007eae0e203e41e409d0488130031ac0ba21c407c83c81e20920488130059c407c83c819a09d04c8247c81ac0cd05d828013a092048f101e40cd04f8274123c407c83c81e20cd0568248123ac038812e0760300148091037013008003e01671026c11803b00f8052025010006402c0148c0190098037016009404402000c8050024010006802bab1c0c38817f06e030413209103881b00c804001e00b805a02400e7101f20f205782a4132092048f101e40e60668300130091046010005802800c7903b01cc0dc068033c19a0c905102332f07101b80cd04c82481220400160073880f206e02e0132091026010005802800e0063880c10568264122040d5c1c406e024812204c00e0063ab18d8ba21c4078030416209104001fc0fbf20f206d035016e0a004c825012574814409e048007802174814409804800600212e03881b807c03701780a8053c4079030017009c048813008002c014007003174814409c04800700210007d03d01d00b803b010007c03a014c6c5d105702a006e027de06e034019e0cd0648288124091047023011204ef906e03601aa0d006783341920a20490244111e00cc06002600fa06d0200062aa009c01a00a004d5408e00ec05a02b0100074034006ba00a204902400218d015c0ac01d80aebf02400217c08e02000fa05b01d808003bc40be81d00ca06102e0154078019e820f207803000e0040bf012807882ec15406d03280e006002c0137401e00e006403001680a804801400663406082c405c02cba40a204e0260038018f907282e01600a90537f03e81c40ca05001d80c0053c407f03e41e40c1057828813e099ba40a204f026003c0188003e81e80ca03c01800b4055f808003e81e80aa03c01c00c804801deac7030e203f81f808003f81f40c803001780b401dac41c0060e2046406002d012008003a0190067030e203c80fa03001680a404001900b0050011d58e061c403e80c005a029010006402c01400446410207d01e00e0064024010007402800cfa05501e00e0064024010006402c008fe07e03e41800a2008e340e203f01e00b803880c40230007d03601840aa05002480f0041c407c83301900c505e0267e41e40da06a0264128092044021fe41e40cf06482f816e0b005782a814409904900df880f206682e01600ad0548288132092,0x1bd31b961b301a5719f11971191a18b7186d1809176f16e41632155714f3145b13de135e12c6127c12161189111910cd1081101d0f850f390ebc0e700dcc0d350cd20c930c200be10ba20b7d0b190aa80a5c09cf0953091408c8087f081d07ac076006fd068005d905b4054304a9040f0384030802bf025901e901920122007e0000) else (if page < 20 then (0x1c08d5e1c407c83800fa06102e00f8052026010007c032014002f102f80b005682300fa07403080af8807d03080c005e02a010007c03a014007702357871025a06101f008003e01900a70235795503880e004f01f40c203001780b405402000f807402bd00e046af2aa07101c00ac03e818406002f01680a804001f00c8057811abcaa81c403081700b403c01780b404e02000e8067811abc38811f03e818406002d012008003e01900a002fa01c08d5e5540e203800fa06101800b4052027010007c032014e046af0e203800fa06c03080e006002d012008003e01900a0023a01c08d5e5540e203800fa06101800b405202000f806402bc08d5e1c403080c0052026012008003e0190047403811abcaa81c407002b00fa06101800b405202000f8074011d00dda5540e202b00fa05e01800b4052027010007c03a004e8070235795503880ac03e818406002d014808003a019e046af2aa07101c009e04c018406002f014808003e019e046af0e203800fa06101f008003e01d00cf02357871013806101800a404c02000e806400bc407c83c81c207d0107101fc0fc07c83c815a09003f0104062010e203e41e40f105782b4124090aa81c409604a023c11804f00f807803801800b405202000f80665811e04f00f807803b01800b404802000f805801755038812e096047823004101e00c005e02d010007c03355038812e08f010406002f010007c032004e203e41e40e104881f40412801c00dc060029012006400ffc0ac05402600fc0410188063880fe07902bc15a092048f101fc0f9079027813a07e03800b005001ee204b823c04101800bc05202000f806401d7c04001f40d805502680f3c81cc0cd05e02b41520a2048fc839c16e0b00548293b51abc38814104001f40cc030016fd02d80f807602a01000740335503880a004e82440fa07a03600c005202400c8054015c407c83c815e0a90490247880fe07903c015e0ad0490246aa02000fa07a03600f006e030014809003201500555403881b007803701680a404001d00d006402c00ae206c02e013407802d014808003a01aaa807103600f007603801680a805202000e806402dc405782b4124091047f1015e0ad055029012409104771026c06702b80f804c019aa80ac01f00f006e03001780b405402000f80740340160057c03001780a804c02000f806802c00ee201fc0fa020d005802bc1440a004c824812208c8e82f015a0aa04881f40f405c01e00e006402500a7100fa05501c009004001f00ef101f20f2078833415a0a90494001f20f2078833415e0a2048d540e204701f20f207302b4152092048817009a03c010007403374014409c00e65e0e2030013804000e7101e409f04e8248123c407903b81a80d0060027c124091027013009004000e7c835418009e04e813009004000f5f010007d038816c09a03bbc05682a8152091046702357955023006102d015006e02000c803c015c409404600b004901800a4040019,0x21b520e720761feb1f6b1e9d1dc21d0e1c5a1b8c1abe19fd1963189517d41720166c15df154514fb1470140c133e129911e511581101109d103a0fe30f580ecd0e760e130dca0d570cf50c410bea0b860adf0a3809bc091508cb08670810074f06d406a40634058f052b04c7046303950363031702cd021b01ab0154010b00710000) else (0x2aa04b82380c005d82600b804101f00f007603801b80c005e025010007403601900a7102820e805c02c015209802b810406002000e8064029bb0aa81c404c01f408203001780a404001d00c8053880fe07c83c81e009203e80c00417c04001f40f406102a80f2fc07101f20f206682f015a0910145041b80bc04e82300c205701f00dc04001f00cdf80e204b815c0a904e82440e206701f00c005f6004001840b8057010007c0337403880f204e824803c010e205041fc0f207002b813a09804901f80c20410170080021c40a083f81f20f207802b813809904901f40c2028010007b880fe07c83c813809904901f803c01c0085f80e203e41e409904900a003c010e205041fc0ae04e02600fa06102080b8041da838814104e02400fa0610208098040010e203f81f20f2057026412407e01700780217004001c40ce05001800bc053c407f03e41e409203e8100041c083880e005601f40e206c03080c004001f00e8047880c10578264122040e203f81c00a804f02000fa07403081500a003e014008003bc407c83c01820ae04f82641280900207101fc0e005702b013c09804901f80c203001600a4041c407f038015c0a804f026012409003f018406002000c8042000fa06c03081540a003c0100066aa83f814409e04901f803dc404f01840ae02000f806402800e80030815c0a0037010007c032014e202000fa07402e00c005e02900d803b811abc38811e07002780c205a02a008003e00eaa81c404001840b805701e00bc05a02000e8064029c407002000fa06102a814004001d00c8052aa071015807d03080c005e02d010007c03a014e806ed0e201f40e203001780b4053c08d5e0e004f02000c205a02a014007602000f806402c00efe070027013007e0300057a01bb438807d03880e006002f01680a7f815809c04c01f8058015e203e41e409d04c8248123c08d5e5540e201f40b8054016808003e01d00b8012f807d03d01d00d806101e7403811abcaa81c407c83a01c007d03081700b403101780b404001f00c80538811903e81700aa038016808003a014aa81c407c83a01c007d030815c06202f016808003a01900a7403811abcaa81c408f01f40e806102f01680a802d013008003e019e201f40e806102f00c405a02b010007c033c08d5e1c407002b413c09103e818407003101780ac04001f00e8053880f9079027c132092048f0235784600c205a01b808003e01900a7d030816c07c03b015008003e016,0x1c161b071a5519ae193d18e6187317db174116dd168415c51506147b1408137d12f012651201119d10f610ac0fed0f6f0ebd0dfe0d8e0d350cc40c540bd60b3c0a950a0a097008fd083c07e60766071006b9061205bb04c60448038702ac0221014600ef006f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1331 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8481 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400010000000000000000000000108000000010000000000000010000002598180212a100000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8482 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8482 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8482 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8482 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8482 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8482 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8482 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8482 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8482 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8482 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8482 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8482 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8482 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8482 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8482 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8482 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8482 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8482 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8482 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8482 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 51, refAt (1280+i.val)<8482 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1331) : refAt i<8482 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8482, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1331) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8482, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1331
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ff0089c22cc022708410089c0644022701150089c1774022708bd0089c00dc022708470089c1c440227078f0089c007c022700e90089c1c84022700ef0089c044c0e4503ff80d780ffe0a1603ff821180ffe0b9a03ff822e80ffe14ba03ff82d780ffe0c5e03ff81ff818e608120546830fc13b40c3f04f1030fc13d40c3f04f9030fc13f40c3f01bf030fc185c0c3f050b030fc108c0c3f0507030fc106c0c3f050d030fc12a40c3f00d1030fc050c0c3f00df030fc21bc0c3f0613030fc17340c3f0129030fc231c0c3f063b030fc26ec0c3f0711030fc046c12ed055f81a38157e14be055f85208157e0c2e055f82858157e0846055f82838157e0836055f82868157e0952055f80688157e01ba055f806d8157e01ae055f80698157e056a055f84298157e121a055f84cf8157e0a0a055f84378157e13b6055f843e8157e0a6e055f81d88157e059a055f818e8157e0b2e055f84c68157e09fa055f81b58157e09f2055f80108157e13a2055f84e78157e09ea055f81fb8157e09e2055f83708157e000a069e81a3c297c068f0a4101a3c185c068f050b01a3c108c068f050701a3c106c068f050d01a3c12a4068f00d101a3c06bc068f00d301a3c0354068f02b501a3c214c068f090d01a3c267c068f050501a3c21bc068f061301a3c13fc068f04fb01a3c13dc068f04f301a3c13bc068f09db01a3c187c068f01bf01a3c2924068f0a6501a3c0d1c0abf02bb02afc252c0abf093502afc0fd40abf0745031c40d1e14ca0347852080d1e037e0347852f80d1e0c2e0347828580d1e08460347828380d1e08360347828680d1e09520347806880d1e035e0347806e80d1e01b60347806a80d1e133e0347828280d1e056a0347842980d1e0abe034782f680d1e0bba034782f580d1e082e0347815280d1e13220347819480d1e09da0347810880d1e09e20347827a80d1e09f20347827e80d1e0f520347819980d1e00d2034784dd80d1e0c620347802d80d1e068e085b82598216e046e085b8153815b20f53085303d4c25bc1139055f85208157e0c2e055f82858157e0846055f82838157e0836055f82868157e0952055f80688157e037e055f82af81ea60ad607a9853281ea614be07a9806981ea6133e07a9828281ea60a1207a9823e81ea610a607a982e681ea60c7207a9830481ea6065207a9845981ea6042207a9812681ea608ba07a9808681ea607f207a9837281ea60a8e07a9813581ea6050206cc831cc06fc0c730617031cc142c0c730423031cc141c0c73041b031cc14340c7304a9031cc03440c7301af031cc03740c7300d5031cc21bc0c7302b5031cc17340c73011d031cc22ac0c7303f5031cc19440c7307a9031cc1fbc0c73073b031cc14440c7303f3031cc030c0c7304fd031cc13e40c7304f5031cc13c40c73069f031cc17c40c7308b7031cc18e40bd1069f840881a7e049a069f828481a7e08fa069f842981a7e0a1a069f842d822820ad701af02b5c03540ad7099f02b5c142c0ad702f702b5c24d41439055f85328157e14be055f85208157e0c2e055f82858157e0846055f82838157e0836055f82868157e0952055f80688157e01a6055f82848157e08fa055f84cf8157e0abe056b8141815ae00b2056b82b581a7e0e8a069f834281a7e07ea069f813581a7e0652069f810881a7e049a06ce82b5c267c0ad7050502b5c21bc0ad7061302b5c13fc0ad704fb02b5c13dc0ad704f302b5c14240ad7047d02b5c142c0ad7042302b5c214c0ad705cd02b5c0bfc0ad702f702b5c233c0ad7087902b5c08440ad7024d02b5c15ac0d3f069f0533c150414cf046f0533c1f4c14cf05f102ec4299614820a6580df829960c2e0a6582858299608460a6582838299608360a6582868299609520a65806882996035e0a6580708299601b20a65806a82996133e0a6582828299610de0a6583098299609fe0a65827d8299609ee0a6582798299609de0a65815a8299610a60a658029829960abe0a6585318299603220a6582f6829960bd60a65820b8299606460a6584948299613960a658380829960a760a6580028299610f60a6582f38299600de0a65801c8134214c7099f0531c141414c70a410531c0ad414c708530531c142c14c7050d0531c12a414c7090d0531c185c14c704230531c141c14c7041b0531c034414c70a470531c06fc14c70a5f0531c06bc14c701430531c21bc14c706130531c173414c70a1d0531c298414c701190531c117414c7010d0531c0fe414c708ab0531c22c414c707cd0531c151c14c7078d0531c264414c704070531c03c412ed0a6180df829860c2e0a6182858298608460a6182838298608360a6182868298609520a61806882986035e0a61806c8298601aa0a61815a8298610a60a61845982986115e0a61830482986023a0a6181fa829860ca20a61831a829860f520a61839d8298613960a6183808298607e60a6180028156a143b050b050ec1434143b04a9050ec267c143b0505050ec0ad4143b0853050ec0bdc143b0607050ec22ac1165055f84cf8157e0a0a055f85208157e056a055f84298157e0a16055f82868157e0952055f84868157e0c2e055f82118157e0a0e055f820d8157e01a2055f85238157e037e055f852f8157e0552055f80d78157e0286055f806f8157e01ba055f806d8157e10de055f83098157e09fe055f827d8157e09ee055f82798157e09de055f84ed8157e085e055f831d8157e0bfa055f82fc8157e0e22055f84c88157e0646055f84948157e0236055f84d28157e12ee055f83218157e10b2055f80348157e0abe0844830fc185c0c3f050b030fc108c0c3f0507030fc106c0c3f050d030fc12a40c3f00d1030fc03740c3f00d5030fc0ad40c3f0853030fc24340c3f099f030fc14140c3f086f030fc14240c3f047d030fc17340c3f087d030fc14dc0c3f03b1030fc0b340c3f034b030fc0c740c3f0a1d030fc22b40c3f0a61030fc0e3c0c3f0211030fc09340c3f0a63030fc208c0c3f045d030fc047c0c3f07c5030fc29940c3d) (ReplayFast.packedGroup 3 0x5fd00b4c105402d3000900b4c1c4402d3086900b4c0a6c02d3011b00b4c18e402d3064300b4c216402d3006900b4c196c02d301690422418e6131a06398286818e6090606398282818e610de06398309818e610a606398283818e6146e063984bb818e603a20639852c8215a022703470089c2634022705070089c267c022709db0089c2904022702b50089c214c0227050b0089c1434022704a90089c2434022706170089c108c0227041b0089c03440227055f0089c2944022700530089c06fc02270a5f0089c0aa4022701af0089c050c022700d70089c14140227086f0089c0ac4022708cf0089c181c022708790089c0bec022704ed0089c13c4022704f50089c13e4022704fd0089c187c0227))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99f00b4c276c02d30a4100b4c0ad402d3085300b4c142c02d3050d00b4c12a402d3090d00b4c185c02d3042300b4c106c02d300d100b4c0d1c02d3055f00b4c294402d3005300b4c06fc02d30a5f00b4c0aa402d301af00b4c050c02d300df00b4c037402d300db00b4c036402d300d300b4c0ac402d3074500b4c1a1402d3010900b4c269402d3) (ReplayFast.packedGroup 0 0x2d3011300b4c141c02d3))))
def a0 : List (Nat × Nat) := [(137,0x1c407f03e41e40ae04c024812207d01800a4040018), (180,0x1c407f03e41e40ae04c024812207d02b80c0052020), (419,0x7101fc0f907902b813809804901f4060020), (511,0xaa81c40a082b810007d030815407003001780a404001f), (687,0x7101fc0f907902b813009203e8180060020), (693,0x7102820fe04e026010007d02b0104040018), (783,0x3b517443880f907903c412409103e81840ae041018009804001f), (847,0x2fc07101f20f20788248058028), (980,0x1c407c83c81e20ad0548248122028), (1328,0xed41c404e01f40c205a02b01500820300148098040019), (1329,0x7101fc0f9079027013009203e81840b405601800a404c020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070078c106c01e3050d0078c12a401e300d10078c06bc01e300e10078c037401e300d70078c034c01e3099f0078c0ad401e3098d0078c03c401f300f900a9c044c02a7006900a9c054c02bf087300afc12cc02bf02a700afc057c02cb019100b2c177402cb04d100b2c0a9402cb015b00b2c00dc02cb036700b2c0d5402cb023700b2c08440ad9015f81538057e0a16015f85208057e0c2e015f82118057e0a0e015f820d8057e0a1a015f82548057e01a2015f806d8057e037e015f80d78057e133e015f80698057e01ae015f852f8057e131a015f80898057e10b2015f83218057e01be015f815a8057e10a6015f84868057e0a0a015f81588057e0b9a015f80af8059610660165801080596115e0165805980596055e064c80afc263402bf050500afc21bc02bf050b00afc108c02bf0a5300afc0d5402bf036900afc13b402bf021100afc08cc02bf04f100afc15b402bf04f500afc0a9402bf04f900afc1f3402bf07ef027e4054e0a160153830b8054e0846015382838054e0836015382868054e0952015380688054e01b6015380d78054e10b20153806e8054e01ae015380698054e133e015382828054e056a015384298054e0b9a015382018054e00b60153843a8054e13760153827e8054e09f20153827a8054e09e2015382768054e10ae0153829c8054e13a2015382748147a022702a90089c14140227086f0089c142c022705070089c27140227069f0089c20cc022700210089c13c4022708310089c13d4022707ef0089c13f409f100f984c6803e6148200f980df803e604f600f9852f803e6055200f9830b803e60a1600f98211803e60a0e00f9820d803e60a1a00f98254803e601a200f980d7803e601be00f9806e803e601b600f9806b803e601a600f9815a803e610a600f98486803e6133e00f98218803e6085e00f983a2803e60d0a00f9820a803e607ee00f98135803e601f2011383218044e10b2011380348044e0c62011383828044e0226015384398054e0966015383138054e134a0153838c8054e07ce015380b281c52022705090089c11f4022705070089c0a0c022704030089c174c022708270089c0d54022702110089c09340d9d00f98520803e60c2e00f98285803e6084600f98283803e6083600f98286803e6095200f98068803e601a600f983a2803e607ee00f98218803e6131a00f980df803e614be00f98154803e6028600f9806e803e601ae00f984cf803e60a0a00f98437803e60c2600f98429803e6138a00f984e7803e614aa00f9844d803e60a3e00f9808d803e60f5200f98274803e612ee00f981ba814e201e30a5f0078c290401e306170078c142c01e304230078c141c01e3041b0078c143401e304a90078c034401e300dd0078c267c01e305050078c214c01e302ff0078c233c01e308790078c0bec01e302110078c1ea401e304ed0078c0c1401e304f10078c01a401e304f50078c13e401e304fd0078c26ec01e3005b0078c21cc01e304b30078c189c01e3031b0078c0a9c01e3062f0078c08cc01e3040d0078c15b401e302a503a8400e6133e003984ed800e614820039815a800e610a600398285800e60a1a00398254800e6121a0039830b800e6084600398283800e6083600398068800e6068e003982af800e614a2003980df800e604f60039852f800e60552003980d7800e601c20039806e800e601b60039806c800e60a0a00398437800e60c260039827f800e609f60039827b800e609e600398277800e6050a00398029800e602260039815d800e6126e0039815c800e6057e0039851a800e60e4600398274800e60a760039813e800e603ce00398161800e609d600398290800e602a600398078800e60322003982f6800e6082e003984e5800e60e0200398002800e60bce00398037800e6007204d08078c06bc01e301430078c267c01e3050b0078c108c01e308530078c173401e308b30078c046401e3045d0078c043401e303f90078c22c401e307cd0078c297401e307110078c1e3401e305470078c063c01e300f90078c1cbc01e3044b0078c03c402bf015f02c14054e037e015382868054e0906015380a18054e01be015380698054e133e015382838054e0e8a015380848054e0bfa015381398054e0e220153814d8054e02360153836a8054e03ae02c88089c141c0227099f0089c276c02270a410089c0ad4022708530089c142c0227050d0089c12a40227090d0089c185c022704230089c106c022700d10089c0d1c0227055f0089c2944022700530089c0a14022701bf0089c120c0227027b0089c297c022702a90089c06bc022700dd0089c036c022700d90089c035c022700d30089c14140227086f0089c184c0227098d0089c044c02a7016900a9c1c8c02a70a3700a9c074402a7096f00a9c083c02a7063900a9c10cc02a7019100a9c17b402a705dd00a9c144402a7065700a9c106402a702a500a9c08e402a7069b00a9c1a6402a704fd00a9c148c02a701fb00a9c11cc02a7059700a9c054c0a330519029541c8e0a0e0723802981c8e050a0723828581c8e08460723842c81c8e00d2072383e081c8e0fb2072383b381c8e0fb60723843981c8e0c420723830781c8e000a072381f381c8e0e2a0723822681c8e02ca0718831cc26340c7301bf031cc185c0c73050b031cc108c0c730507031cc106c0c73050d031cc12a40c7300d1031cc06bc0c730143031cc03740c7300d9031cc035c0c7300d3031cc184c0c7301d1031cc25bc0c73020f031cc18e40e4702390391c13f40e4705230391c1fbc0e47011b0391c27040e4708b90391c11740e47010d0391c03c40f1902398283808e6083602398429808e609f20239827a808e609e202398276808e610ae02398010808e6138602398271808e60dc202398137808e6100a02398135808e6047206a8831cc083c0c730507031cc014c0c730617031cc106c0c730415031cc10640c7303f9031cc1c040c7309fd031cc1fbc0c73026b031cc18840c7307c3031cc09bc0c73080f031cc08cc0d51) (ReplayFast.packedGroup 3 0x5cd001cc0d1c00730483001cc157c007301bf001cc2944007300390078c03c4020b02bb0082c24ec020b02b90082c0afc020b02c10082c13b4020b053b0082c13c4020b04eb0082c13d4020b05210082c13e4020b04fd0082c0f34020b00f90082c0b0c020b00690082c26ec020b005b0082c2694020b09d10082c21cc020b04b30082c189c020b09530082c0b2c020b05b30082c09bc020b02230082c079c020b02750082c008c020b06ab0082c0a74020b04b50082c1294020b07ed0082c11ac020b047b0082c0644020b01150082c1774020b02810082c1924020b015b0082c1cac020b010504bd403e610a600f984cb8227201e30a410078c06fc01e30a5f0078c185c01e3050b0078c108c01e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x617001cc142c00730423001cc141c0073041b001cc1434007304a9001cc0344007301af001cc050c007300e1001cc037c007300dd001cc036c007300d7001cc034c007302b5001cc214c0073090d001cc267c00730505001cc21bc00730613001cc13fc007304fb001cc13dc007304f3001cc13bc007309db001cc14240073047d001cc18a40073) (ReplayFast.packedGroup 0 0x730a5f001cc29040073))))
def a1 : List (Nat × Nat) := [(28,0x3880fe07c83c815c09804901f4060020), (124,0xe203e41e40f105682a4124028), (137,0x38811e08c03f81f20f2078827813a09203f01840ac03e01600a0040019), (913,0x1c40be04b825812804001f80fa07001f00c005e02d0148070032010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15380a98079e005201e780948079e050601e784168079e065201e781088079e049a01e780e281b3a003b050b000ec2904003b0617000ec108c003b0507000ec106c003b050d000ec12a4003b00d1000ec036c003b00f1000ec06fc003b01af000ec075c003b0859000ec00e4003b0105000ec01a4003b0289000ec19ac003b0a05000ec03bc003b0a5f000ec0374003b00d5000ec0ad4003b0853000ec2434003b099f000ec1414003b086f000ec184c003b0509000ec11f4003b05cd000ec2934003b0351000ec0db4003b0355000ec0b64003b0a31000ec292c003b011d000ec210c003b07d3000ec17c4003b0211000ec0934003b01c5000ec13c4003b0635000ec004c003b05e7000ec174c003b076b000ec1d54003b06cd000ec13d4003b0709000ec0d9c003b05e9000ec007403cf04b300f3c220c03cf024100f3c11bc03cf047100f3c13e403cf02a500f3c08dc03cf026f00f3c14cc03cf02a700f3c220410d501d7801c8075e140a01d780778075e148201d780788075e037e01d7852f8075e0c2e01d782858075e084601d782838075e083601d782868075e095201d780688075e035e01d780a18075e01ae01d7806a8075e133e01d782828075e10de01d784ed8075e056a01d7834f8075e09e201d7827a8075e09f201d7827e8075e02be01d780b48075e126a01d784558075e119601d78417820b202d3032900b4c1ea40665015f81aa8057e0f5203588077c290401df00f10077c06fc01df00390077c185c01df050b0077c108c01df05070077c106c01df050d0077c12a401df00d10077c036401df02b50077c214c01df090d0077c267c01df05050077c21bc01df06130077c13fc01df04fb0077c13dc01df04f30077c13bc01df09db0077c142401df047d0077c173401df02850077c03bc02bf0a1700afc22ec02bf046300afc24ec02bf02b900afc0afc02bf02c500afc0af402bf04ed00afc251c02bf053b00afc13c402bf04eb00afc13d402bf052100afc13e402bf03ff00afc13f402bf084100afc139402bf062f00afc102402bf089500afc21a402bf070100afc0b1c02bf02a300afc09ac02bf03dd00afc090c02bf054700afc1a9402bf02ad00afc08540d7500ef8078803be007200ef813b803be14be00ef8154803be148200ef830b803be0a1600ef8211803be0a0e00ef820d803be0a1a00ef8254803be01a200ef806e803be01b600ef806c803be056a00ef8429803be121a00ef84cf803be0a0a00ef8158803be020a00ef8029803be029a00ef80778291a029b028500a6c142c029b042300a6c141c029b028900a6c101c029b006900a6c1f04029b07d900a6c1d9c029b066b00a6c2254029b062100a6c183c029b03db00a6c0f8c029b044d00a6c15f4029b014d032d403be0a0e00ef8520803be0c2e00ef8285803be084600ef820d803be0a1a00ef8254803be01a200ef801c803be01e200ef8082803be00a600ef80a9803be037e00ef852f803be035e00ef806a803be133e00ef8282803be10de00ef8309803be056a00ef8429803be02be00ef80b4803be032200ef808a803be0bba00ef82f5803be117a00ef8093803be006e00ef84c8803be0f1e00ef8077825da02d301bf00b4c185c02d3050b00b4c108c02d3050700b4c106c02d3050d00b4c12a402d300d100b4c267c02d3050500b4c21bc02d3061300b4c13fc02d304fb00b4c13dc02d304f300b4c13bc02d3085300b4c059402d3060900b4c0c8c02d308b300b4c14ec02d3087b01ff40596037e0165830b805960a1601658211805960a0e0165820d805960a1a016582548059601a2016580d78059601aa0165815a8059610a60165808e805961156016583c5805961166016581f8805960832016581fd8059609d20165838e805960a3e01658317816ba02bf050700afc290402bf061700afc142c02bf042300afc106c02bf050d00afc12a402bf00d100afc00e402bf00f100afc041402bf005300afc054c02bf0a0500afc06fc02bf027700afc297c02bf01af00afc050c02bf00d900afc035402bf02b500afc214c02bf090d00afc267c02bf050500afc21bc02bf061300afc0ac402bf0a4d00afc0db402bf085700afc0b6402bf011d00afc210c02bf093500afc22ac02bf097700afc18d402bf055900afc18dc02bf00f300afc225402bf072103874054e1482015380788054e037e0153801c8054e14be0153830b8054e0a16015382118054e0a0e0153820d8054e0a1a015382548054e01a2015380a18054e01be0153815a8054e10a6015384868054e133e015382828054e13b60153831d8054e0bfa015382fc8054e13220153830f82932020b0a410082c06fc020b01af0082c035c020b00d50082c0ad4020b08530082c142c020b050d0082c12a4020b090d0082c185c020b099f0082c1414020b086f0082c141c020b08070082c0cdc020b0a450082c13d4020b09350082c22ac020b002f0082c13e4020b07f10082c1fbc09f900f1801c803c614be00f18520803c60c2e00f18285803c6084600f18283803c6083600f18286803c6095200f18068803c6056a00f18429803c6121a00f184cf803c60a0a00f18437803c613b600f182e6803c610fa00f1829b803c6076200f18166803c60b2e00f1850b803c6140a00f1827e803c6069600f181b5803c609f200f18017803c609ea00f18278803c601e2010581c7804160d3e010583d4804160fa6010582f88041600d2010582f380416004e09a28078c267c01e305050078c21bc01e305370078c165c01e304fd0078c13e401e304f50078c13c401e3050b0078c185c01e304230078c141c01e3041b0078c143401e304a90078c034401e300d50078c1f2401e3002f0078c0ec401e301af0078c038401e300df0078c037401e300d90078c035c01e305090078c014c01e305ab0078c208c01e301910078c1e2401e301170078c134401e304150078c106401e303fb0078c1c6c01e302870078c01a401e300710078c21a401e3062f0078c24bc01e308c90078c11340ec1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26f00b2c0594041f03290107c0d24041f02110107c0934041f01c50107c08cc041f06cd0107c1aa4041f02810107c09b40ebd016580df805960c2e0165828580596084601658283805960836016582868059609520165806880596035e0165806a80596126a016480f3c185c03cf050b00f3c108c03cf050700f3c106c03cf050d00f3c12a403cf00d100f3c035c03cf099f00f3c141403cf050900f3c11f403cf028300f3c02b403cf083100f3c059403cf032900f3c084403cf024d00f3c07140d9d0153800e8054e01de015380788054e00720153852f8054e14820153830b8054e0a16015382118054e0a0e0153820d8054e0a1a015382548054e01a20153806b8054e0a120153823e8054e133e) (ReplayFast.packedGroup 2 0x3b0a41000ec185c003b050b000ec108c003b0507000ec106c003b050d000ec12a4003b00d1000ec00e4003b00f1000ec0414003b00ef000ec06fc003b0a5f000ec0374003b099f000ec1414003b0509000ec11f4003b01d7000ec0a24003b0069000ec007402a7015300b2c079c02cb087300b2c189c02cb))))
def a2 : List (Nat × Nat) := [(14,0x7101fc0f907902b813809204881f4060020), (119,0x3880fe07c83c815c09203e80c0052020), (120,0x3880fe07c83c815c09203e8180060020), (130,0x1c40a083f81f20f2057027013209203e818405c020), (166,0x71025c12c09401f40f007001f00e006002f01680a4030010), (175,0xe203f81f20f2078827812409103f00b005001e), (180,0xe203f81f20f2078827012409103f00b005001c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af00b2c216402cb064300b2c034c02cb050700b2c015c02cb064700b2c26ec02cb061500b2c0f6c02cb07fb04bc4054e052a015384c68054e142e015380d78054e01a60153827f8054e09f60153827b8054e09e6015382778054e10a6015382868054e0a0e015385298054e1242015382768054e0e8a015383428054e09e20153820c8054e04e6015380048054e09ea015383c38054e0a260153827c8054e0a460153843b8054e03a6015384698122a01f30505007cc21bc01f30613007cc13fc01f304fb007cc13dc01f304f3007cc214c01f3050b007cc141c01f30305007cc150401f30375007cc0b8401f30813007cc0d6401f3097d007cc14e401f304f1007cc20cc01f30831007cc13a401f304f5007cc147c01f304f9007cc13f401f307ef007cc28a401f307f1007cc00d4130500ef84cf803be0a1600ef8211803be10a600ef843e803be071e00ef81d0803be063a00ef84ea80daa0073001d001cc271c007309b5001cc290400730617001cc142c00730423001cc141c0073041b001cc1434007304a9001cc0344007301af001cc050c007300df001cc03540073099f001cc14140073086f001cc276c007302b5001cc214c007305cd001cc00e401df01bf0077c03bc01f30811007cc226c01f3037f007cc0ca401f304f1007cc24d401f308ab007cc1f4c01f305f1007cc13d401f305e7007cc13e401f304fd007cc26ec01f308cb007cc1fbc01f3005d007cc062c016500ef8520803be007200ef80df803be003a00ef84e3803be14be00ef830b803be0a1600ef8211803be0a0e00ef820d803be0a1a00ef8254803be01a200ef806f803be01b200ef815a803be10a600ef8486803be133e00ef8282803be10de00ef8280803be0a1200ef823e803be0b9a00ef8077803e6140a00f98078803e6080e00f9807c8054e1322015385268054e09da015382788054e09ea0153827c8054e09fa015384dd8054e00ae015383db8054e0f56015383858054e118e015381358054e068a015381518054e089e015381218054e01660153813a8054e0d4a015381398054e08f2015382338054e0a8e0153835d8054e08ba0153812d814d201f30617007cc142c01f30423007cc141c01f3041b007cc143401f304a9007cc034401f301bf007cc190c01f300db007cc101c01f30641007cc281401f30207007cc06bc01f300d9007cc035401f3086f007cc276c01f302b5007cc214c01f305cd007cc047401f30843007cc24d401f308ab007cc1f4c01f305f1007cc194401f3026d007cc004c01f300dd007cc1fbc01f30863007cc13f401f30815007cc015c01f30995007cc08dc01f307ab007cc094401f3056f007cc201401f3085f0260403c6037e00f180d7803c601ae00f1806a803c60c2e00f18285803c60a1a00f18254803c6133e00f18282803c610de00f1815a803c60a0e00f18199803c6102600f181ac803c6126a00f18455803c609e200f18017803c609ea00f183f8803c609f200f183f7813f201df0a410077c06fc01df06170077c142c01df04230077c141c01df041b0077c143401df04a90077c034401df00e10077c037c01df00db0077c036401df099f0077c141401df086f0077c184c01df04ff0077c13ec01df04f70077c13cc01df04ef0077c276c01df08530077c010c01df04070077c03bc01e309910078c0c8c01e309290078c13b401e3053b0078c272c01e304f10078c21ec01e304f50078c13e401e304fd0078c26ec01e300570078c269401e307b70078c298c01e300050078c064401e3064902f3403be0c2e00ef8285803be084600ef8283803be083600ef8286803be095200ef8068803be037e00ef8321803be01b600ef8203803be0c8200ef80d7803be01aa00ef84cf803be0a0a00ef815a803be0b9a00ef808e803be126a00ef8455803be0fa600ef82f8803be0ca200ef806e803be0ad600ef8530803be00ae0862806ec06bc01bb050b006ec108c01bb01bf006ec047401bb0651006ec050c01bb00df006ec141c01bb0431006ec191c01bb063b006ec17f40bf1004380df8010e01a60043806a8010e0a16004382868010e0952004384cf8010e0a0a004384378010e056a004382838010e060a0043850c8010e0666004384098010e115a004383a28010e1156004382788010e0fde0043827a8010e09fa04f8801cc0074007309c7001cc26d400730a41001cc185c0073050b001cc108c00730507001cc106c0073050d001cc12a4007300d1001cc0364007300d7001cc276c0073099f001cc214c007305cd001cc21f40073038f001cc0e840073034b001cc101c007307d3001cc17c4007305e7001cc0154007309cb001cc1edc0073031d001cc0f8c007303e5001cc28140073036b001cc00bc0dd5001d852f800761482001d830b800760a16001d8211800760a0e001d820d800760a1a001d82548007601a2001d80708007601be001d806e80076056a001d842980076121a001d84cf800760a0a001d8437800760c26001d827f8007609f6001d827b8007609e6001d8277800760b9a001d8284800760072001d807880076037e001d807780076003a0043850b8010e11760043849b8010e12760043815c8010e057e004381628010e05820043815e8010e09d2004382768010e0a760043807c8010e09e2004382758010e05860043827a8010e0a42004380348010e09f20043827e8010e13760043802d8010e118e004382598010e0c4e004382d98010e0c5e004380228010e0086015382068054e10ca015382688054e032208b2800ec03bc003b00f1000ec00e4003b0a5f000ec2904003b0617000ec142c003b0423000ec141c003b041b000ec1434003b04a9000ec0344003b02b5000ec214c003b090d000ec267c003b0505000ec21bc003b0613000ec13fc003b04fb000ec13dc003b04f3000ec13bc003b05cd000ec0414003b001d00a9c0ae402a702bf00a9c252c02a70a4700a9c0b0402a7053b00a9c016402a700f900a9c13ac02a702c300a9c148402a707d300a9c17c40bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1e784298079e0a1601e782868079e095201e784868079e084601e780688079e007201e7850b8079e131a01e784ed8079e01a601e7806b8079e01b201e7806d8079e003a01e784da8079e138e01e780778079e037e01e7807c8079e03ae01e782828079e14be01e781548079e02ca01e782038079e035e01e7842c8079e0a1201e781108079e028601e782e68079e050601e780568079e00ae01e783328079e106201e7843a8079e137601e784078079e0e7e01e780958079e12f201e784328079e13aa01e784598079e09d2051e80ebc101c03af00e100ebc037c03af00db00ebc036403af050500ebc21bc03af061300ebc13fc03af04fb00ebc13dc03af04f300ebc13bc03af050b00ebc108c03af085300ebc173403af050700ebc294c03af092100ebc28c403af04ed00ebc272c03af04f100ebc13d403af04f900ebc13f403af09bb00ebc015c03af07b700ebc1c2c03af000500ebc113c03af05e700ebc02cc03af006b00ebc192403af002b00ebc1c2403af019502a340596080e016582858059608460165832180596131a0165813d8059601be0165806d8059601b20165806b8059610de01658309805960562016582e6805960a1a016582838059608620165821780596085a016580a9805960052016583f88059613a601658061805960e0a016583188059602ca01d783db8075e0f5601d783858075e118e01d781ed8075e0cb601d780a781c5202cb051100b2c142c02cb00db00b2c108c02cb) (ReplayFast.packedGroup 0 0x1e784cf8079e0a0e01e785208079e083601e7830b8079e056a))))
def a3 : List (Nat × Nat) := [(14,0x1c407f03e41e40ae04901f4060020), (28,0x3880fe07c83c813809204881f4060020), (33,0x7102820fe056027013007d0308104058020), (110,0x38814107001f40d4064030815c0820290100074014004), (119,0x38812c09404782300fe07002b015009e04c02480fa06001f00e0060020), (120,0x7102820fe056027813807d0308104058020), (124,0x1c408f04601fc0e005782b013c09d04c024812207e03080f8058020), (169,0x6b00e205041f20f204e824812208003e81840ae02d014808003c010), (178,0x3b507102820f9079027412409104001f40e006102b80f807003001680a4040010), (235,0x38814107f03c813c09d04c024810007e03e80f807003001680a403c010), (243,0x7101fc0f9079024812207d01800a404e020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d84e2801760a16005d82868017613b6005d801c80176037e005d83b480176035e005d80a18017601a6005d850b801760906005d8146801760a0a005d821180176056a005d8429801760a12005d82838017603a2005d802e803460f5200d18236803460ef600d181e580346063e00d1828e80346137a00d18152803460ae600d1841980346115200d182ee80346078e00d184118034602360a54802ec267c00bb0a41002ec007400bb009f002ec010c00bb009b002ec263400bb0097002ec271400bb050b002ec143400bb09db002ec00e400bb01bf002ec1da400bb0143002ec035c00bb00d3002ec285c00bb0617002ec0bfc00bb0391002ec25bc00bb0113002ec0e3400bb011b052a400e60072005d84da80176138e00d08021c007400870a410021c276c0087099f0021c142c008704230021c14340087005d0021c26d4008709c70021c0344008701bf0021c1da4008700d50021c06bc00870043006cc028401b30329006cc047401b30843006cc01e401b305bb006cc1adc01b30419006cc031c0dbd004382858010e1482004382868010e133e004384ed8010e003a0043802e8010e136a004384e38010e01a2004380df8010e0ed20043802180366140a00f08068c0e3c01a300a101d040176003a005d85208017613b6005d84cf801760072005d802e80346012e00d1852080346003a00d184cf8034613b600d1801c8034600ba00d1804d803460a1600d1828680346037e00d183b480346035e00d1806a803460c2e00d1825480346084600d1815a8034601a200d985028036601e200d9806c8036e02d200db84b78036e0f5200db80af8036e023a00db84218036e115600db81c68036e0f1600db831b8036e01e600db820c828ea01b30a41006cc007401b3005d006cc026c01b3009f006cc142c01b3050d006cc06fc01b30769006cc06bc01b300d5006cc185c01b3099f006cc141401b3034d006cc0f2c01b30a4f006cc24d401b3051d006cc00bc01b308a903f440346148200d1800e80346133e00d184ed80346007200d1802e80346013600d1804f803460a1600d1828680346037e00d183b480346035e00d180a18034601aa00d1814680346095200d182828034610de00d1821180346056a00d180218034601a200d980b4803660d3e00d984b7803660f5200d9808e80366108600d9849a80366115600d9827880366071a00d9827a803660c6e00d980798036609f200d983a1803660fde04fc8068c143401a304810068c142c01a301bf0068c1da401a301af0068c035401a3099f0068c0d3401a303910068c0c7c01a308430068c11b401a308490068c09b401a302a5034c401760a16005d8520801760a1a005d80df801760ed2005d80828292200730853001cc0ec40073009f001cc025c0073009b001cc0f24007303a1001cc0e3c0073096f044e40076056a001d8429800760a16001d8286800761482001d825480076121a001d830b800760a0e001d820d80076133e001d82828007610de001d83098007609fe001d827d8007609ee001d82798007609de001d84ed800760a12001d823e800760846001d80688007614be001d800e800e60072005d8166801761276005d815c80176057e005d84eb80176037e005d8276801760a82005d829d8017609e2005d82758017609ea005d82908017609f2005d827e801761376005d802e8036601b200db829f8036e049a0898806cc037c01b300d9006dc0ad401b70853006dc142c01b7050d006dc12a401b7090d006dc185c01b70507006dc106c01b70505006dc21bc01b70613006dc13fc01b704fb006dc13dc01b704f3006dc13bc01b70509006dc11f401b705cd006dc101c01b70057006dc1edc01b707ab006dc1c2c01b7026b006dc0b1c01b7044f006dc02cc01b70275006dc00ac01b70951006dc118c01b702430352400ae07ca002b8203800ae01c2002b806d800ae0c2e002b8283800ae0836002b8285800ae0846002b82e6800ae000a002b8015803be0bce00ef82a3803be00d600ef8324803be032a0708802ec185c00bb050b002ec108c00bb0507002ec106c00bb050d002ec12a400bb00d1002ec21bc00bb0613002ec13fc00bb04fb002ec13dc00bb04f3002ec13bc00bb0853002ec173400bb094b002ec291c00bb07d3002ec17c400bb005d0077c176c0bb10039800e800e614820039830b800e60a1600398211800e60a0e0039820d800e60a1a00398254800e601a20039806d800e601b20039806b800e601a6003984cf800e60a0a00398437800e60c260039827f800e609f60039827b800e609e6003984ed800e610a6003984da800e6138e0039801c803be142e00ef84c6803be01de00f7807c803de01ee015b84088056e0a7e015b844d8056e06e2015b817f8056e06aa015b82788056e12fa015b84198056e09ea015b84188056e09f2015b827e8056e1452015b85018056e1306015b820a8274a01ef050b007bc290401ef0617007bc108c01ef0507007bc106c01ef050d007bc12a401ef00d1007bc036c01ef09db007bc034c01ef00d7007bc036401ef001d007bc26d401ef09c7007bc00e401ef0a17007bc263401ef00ef007bc06fc01ef01af007bc267c01ef00f9007bc216401ef0643007bc297c01ef02a9007bc050c01ef00e1007bc0ad401ef0853007bc243401ef0505007bc0ac401ef0407007bc059401ef01d7007bc079c01ef07ab007bc1c2c01ef020f007bc109c01ef0191007bc045401ef05dd007bc211c01ef08bd007bc049c01ef0831007bc00dc01ef0649007bc1c4401ef015b007bc1e3c01ef0021007bc1c8401ef00f70108c04440d95020f81518083e037e020f806f8083e01a6020f830b8083e0a0e020f820d8083e133e020f82828083e0b9a020f8107808460042021184198084601660211822b80846089e08628107c0aa4041f01af0107c267c041f05050107c142c041f04230107c214c041f05cd0107c181c041f03170107c22cc041f07cd0107c2194041f02a50107c04ac041f065d0107c09540635) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b844d8026e1066009b80108026e09e2009b84188026e09ea009b827c8026e09fa009b83f78026e1452009b83f88026e07d60982802ec142c00bb0a41002ec143400bb099f002ec276c00bb001d002ec00e400bb01bf002ec1da400bb00d7002ec034c00bb0043002ec263400bb0a17002ec185c00bb0505002ec21bc00bb0613002ec13fc00bb04fb002ec13dc00bb04f3002ec214c00bb0507002ec027c00bb0097002ec026c00bb09c5002ec017401a303050068c0e8c01a305410068c0dd401a302e10068c008401a301130068c14e401a307450068c04a401a304e90068c0fdc01a3068f0068c147c0c5d005d84cf801761482005d800e80176013e005d8021801760136005d84c680176012e) (ReplayFast.packedGroup 2 0x10e003a0043815a8010e10a6004382858010e0a1a004385208010e0952004384868010e0c2e004384cf8010e0a0a004384378010e13b6004382838010e0086005d850b80176131a005d801c80176037e005d83b48017601a6005d806b8017600ba009b85288026e136a009b84e38026e1392009b807c8026e0142009b81aa8026e1022))))
def a4 : List (Nat × Nat) := [(14,0xe203f81f20f204901f4060020), (21,0x155038814103e810406002d014806402e009), (28,0x7101fc0f9079038012409103f0180082031), (33,0xe203f81f20f204902440fa020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1819f80346013e00d181fa80346102200d1828380346083e00d181d580346019a00d181e2803460a1e00d184048034609f200d1827e803460b2e00d1829b803460a1a00d18112803460b9a00d1805280346073600d1849c80346137200d180698034601a200d5801280356004600d58445803560bce00d5822e80356002200d58206824b201a7007b0069c022c01a705a70069c170c096500d180ac8034613b600d1818880346067e00d181fa803460a0e00d1820f80346078a00d18287803460a0600d1828580346019a00d184048034609f200d1827e803460b2e00d1829b803460a1200d180008034604b200d1823e80346056200d1821180346056a00d18370803460fca00d183a58034604d600d1814b80346076a00d18127803460db200d1835c803460b3e00d1835d80346056e00d1823b80346110a00d182dd803460ee200d183e580346034e00d182d3814c2014b03f50052c2464014b04ff0052c13ec014b053d0052c13c4014b08110052c141c014b041f0052c0b9c014b03790052c214c014b04ed0052c14e4014b04e90052c147c014b05090052c11f4014b06290052c1434014b04810052c11b4014b020b0052c296c014b09bd0052c1e14014b03b90052c264c014b003f0052c0284014b02750052c008c014b02170052c07c40a2900a18370802860e9600a1813580286076a00a1812781b32013f03f5004fc2464013f04ff004fc13ec013f053d004fc13c4013f0811004fc141c013f041f004fc1424013f047d004fc0a0c013f00ad004fc026c013f073b004fc00fc013f06e1004fc1f94013f074b004fc09ac013f0297004fc0ed4013f024f004fc1ef4013f0477035d4026e0756009b82838026e00b2009b81418026e1232009b827f8026e09f6009b829e8026e0a1a009b82858026e0bce009b804b8026e0736009b849c8026e0022009b83d68026e00fa06dc804bc11b4012f020b004bc1df4012f0785004bc070c0a29003d8283800f60622003d820f800f605ce003d81bc800f610a6003d848c800f609fe003d827d800f60a7a003d8278800f609da003d829c800f609d2003d828f800f60a16003d81d5800f6019a003d81e2800f60a1e003d8404800f609f2003d827e800f60b2e003d829b800f60a1a003d8142800f600a6003d801e8025e067e009785298025e0042009783fb8025e0b72009783178025e0bce0097802e8025e082a009784e58025e00ce009780488025e0dd60097806181ba2009305090024c09640093050d0024c08940093047d0024c214c009302630024c1334009304d50024c1a8c009306b10024c097c009302610024c21b4009306bf0024c1ae4009304a50024c12440915003d8283800f600a6003d81fa800f6083e003d8285800f6019a003d82cb800f60a6e003d8211800f60092003d801e8025e00ba009782f38025e00de0097800b8025e13720097808f8222a00bb0507002ec014c00bb041f002ec142c00bb00cd002ec000c00bb0023002ec1b8400bb0063002ec022c00bb07bf002ec1ab400bb0661002ec05140b6d004982838012600a6004981fa80126083e0049828580126019a004982e680126004a00498021801260bf60049800e80126087e004980188012600de0049805980126016e0049805f801260fc6004981f381ba2008705070021c014c0087041f0021c142c008700cd0021c018c0087008b0021c02d4008707bf0021c1984008709a502db400f607ea003d8283800f6083e003d8285800f60846003d82e6800f60812003d8002800f60e02003d8032800f60a9a003d83c4800f608ba088a800ec0a14003b05b9000ec1b84003b000302f34005e0a0e001780298005e0a16001780668005e00de0017839d8005e00ca001780468005e0f7e001783348005e0cc205b68000c276c000305090000c11f40003099f0000c142c000304230000c0ad4000308530000c1434000305050000c21bc0003001d0000c0b74000306630000c1a1c000306790000c0bac000302d50000c2344000302e90000c0b4c0003011d0000c13f4000305d10000c11fc000304f90000c13d4000304f10000c13b4000305390000c13a4000300430000c24dc00030001000bc1ff4002f0923000bc0bb4002f02db000bc242c002f0017001ec0a24007b0159051f4005e0516001782788005e0a1a0017823f8005e0ba2001782858005e0a12001783298005e1256001780fc8005e0c7e0017830d8005e0c3a0017834d8005e0db6001781368005e04de001784288005e007a05de8000c267c000302dd0000c214c000305050000c21bc000308d10000c13f4000304f90000c13d4000304f10000c13b4000305390000c13a4000306870000c0b4c000300430000c24dc000306630000c0ba4000306790000c0b54000302e50000c0004002f07c7000bc0b6c002f01ef031e40006133e000181728000605ba00018429800060a0a000184378000611a20001827e8000609f20001827a8000609e200018276800060a7200018274800060d0e000181698000600860001849b800060a1a000183318000605d20001823f800060ba20001833c8000605aa0001808e8000608c2000182848000608fa0001815a800060ca6000184bf800060cb200018176800061472000184858000605b6000180008005e099e001783ee8005e0412001781138005e04ba06548000c24dc000300170000c142c0003002f0000c040c000305070000c03340003050d0000c228c0003067d0000c00040093064f0024c01240ccd004383318010e05d2004382e88010e090a004382438010e09120043840f8010e0fbe004382848010e08fa004382868010e0ee60043851e8010e12b6004384278010e0f76004381328010e05ca004381718010e051a004382678010e144202ec800ec1424003b047d000ec267c003b02b5000ec214c003b050d000ec142c003b0a41000ec12a4003b090d000ec007400870043002ec276400bb02c3002ec029400bb0097002ec028400bb02cf002ec0b1400bb02c1002ec09341131) (ReplayFast.packedGroup 3 0x271004fc0124013f03c3004fc00f4013f02e7004fc0de4013f0853004fc2464013f04ff004fc13ec013f053d004fc13c4013f04ed004fc14e4013f04e9004fc147c013f0507004fc142c013f03ab004fc0334013f0509004fc0964013f0423004fc027c01a300d1006ac00c401ab006f006ac1cec01ab004d006ac023401ab00c9006ac209c01ab073d006ac1f0c01ab04d1006ac0d8401ab02a7006ac0efc01ab02b3006ac09140eed00d1828580346084600d184ed803460a1200d180008034604b200d184258034605ce00d181bc8034610a600d1848c8034609fe00d1827d803460a7a00d182788034609da00d1829c8034609d200d1828f80346062200d1813880346009200d181e180346007a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1820f80346123200d1827f8034609f600d1829e80346075600d182848034608fa00d18158803460b9a00d18286803460a1600d181418034600b200d1804b803460bce00d181cd80346127200d1800880346081a00d1849680346122e00d182cf803460e9600d1812780ed2013f0001004fc212c013f09db004fc0c44013f033f004fc0fd4013f) (ReplayFast.packedGroup 0 0x346062200d181fa803460a0e))))
def a5 : List (Nat × Nat) := [(0,0x3880fe07c83c80fa020), (11,0x1d58e061c405701c40b803c01c00c005e029010007402800b), (14,0x2aa046013003801800a404c02000c805802800a), (30,0x7101e40e006002b813009203e81c40c004001800a4040010), (33,0xeac7030e204640e205701800bc052019), (36,0x3880ff07c83c81e2092), (46,0x1d58e061c403880c005e0290100064028007), (75,0x55405d82e015a0a90530244014006), (77,0xaa81c407003001700ae05482440c005c02000f0060027010007402800a), (79,0x3880f907902b813809804902440fa06002e0100060020), (80,0x4601f20e006002e01600a90520180080038010006402c014), (82,0x7101f20f607903801800be056824812206002e0100078028010007403200a), (104,0x15503880f907b03801800ae054826012206002000f0060027010007402c00a), (105,0x1d58e0611903880f807603001780b4054026)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd82f3800360812000d8002800360dc2000d848780036007e000d803180036033e000d833f800361052000d841e82312001700010005c212c001700490005c276c001705090005c11f4001702b50005c214c0017050d0005c2464001703ab0005c0f0c001704ff0005c13ec0017053d0005c13c40017000b0006c0a34001b009d0006c0264001b08110006c0e6c001b08f10006c1204001b046d0006c026c001b009f0006c125c001b033f0006c07ec001b000d0050c2614014303110050c1dbc0c15009b82368026e0a12009b823e8026e10a6009b82868026e124e009b81258026e03e205c88006c141c001b041f0006c0004001b00490006c212c001b09db0006c0f0c001b050d0006c0264001b039b0006c1204001b009d0006c2464001b04ff0006c13ec001b053d0006c13c4001b0a5b0006c0ee4001b01570006c2044001b046d0006c1424001b047d0006c0a34001b08f10006c0224001b02e70006c0de4001b08530006c13b4001b05390006c13a4001b051f0006c142c001b00cd0006c2024001b04f90006c13f4001b02590006c0894001b04230006c0fd4001b01210006c264c001b00a50006c00fc001b008d0006c03d4001b01a10006c01bc001b000d004dc0284013709b9004dc02b401370025004dc1bd40137088b004dc0fbc013709c1004dc05e40df5000b84ed8002e0002000b84258002e05ce000b81bc8002e10a6000b848c8002e09fe000b827d8002e0a7a000b82788002e09da000b829c8002e09d2000b828f8002e078a000b82878002e0092000b81e18002e0756000b84048002e09f2000b827e8002e0b2e000b829b8002e0a1a000b82848002e044a000b823e8002e0562000b84cf8002e0a16000b82118002e0016009b850b8026e140a009b819f8026e11fe009b81b08026e056e009b80ae8026e0b2a009b80178026e0eda009b81dc8026e0242009b805e8026e1022009b83d78026e0af6009b81df8026e02c6009b800f8026e013600d780378035e001a00d780768035e0f2a06e6804dc141c0137050b004dc0eac013700cd004dc108c01370031004dc1e2c0137009b006bc02340e2d00318283800c607f6003180188035e00b205e6805ec0484017b050b005ec108c017b0507005ec014c017b003d005ec1e2c017b0851005ec00340061003d8283800f600a6003d820e800f60a16003d8066800f600ca003d8046800f60f7e003d8330800f60b86003d82db800f60b4a003d83eb800f60812062e8018c142c0063002f0018c141c006300cd0018c108c0063050d0018c1064006303fb0018c179c0063062f0018c009c006306eb0018c2684006301a30018c03140e35000b84ed8002e0002000b84258002e05ce000b81bc8002e10a6000b848c8002e09fe000b827d8002e0a7a000b82788002e09da000b829c8002e09d2000b828f8002e0a0e000b82858002e0756000b80668002e078a000b82878002e0092000b81e18002e1012000b827c8002e09fa000b82cb8002e0a6e000b81388002e0a12000b812c8002e0562000b82118002e056a000b82868002e0622000b820f8002e007a000b84088002e0016003184c6800c614a60031847f800c600420031815b800c602ba003183d7800c6013e003181cd800c612720031800c800c6006200bd806b802f601a200bd80c9802f6081a00bd8207802f60bce00bd8317802f60b8600bd802c802f60afe00bd82ce802f6017a00d9801b803660dc600d9821c8222a00330507000cc142c003300cd000cc209c00330019006cc01fc01b30825006cc169c0b8500d782858035e000200d784258035e13b600d7848c8035e09fe00d7827d8035e0a7a00d7815a8035e009200d782788035e04e200d781e18035e007a00d780058035e056200d782848035e102200d784c68035e11fe00d7815b8035e0f5e00d7804f8035e127200d781cd8035e02ba00d782838035e062200d782768035e14a600d780108035e05ce00d781bc8035e10a600d7829c8035e09d200d7828f8035e075600d780668035e04b200d782118035e0a1a00d780188035e01a200d7820b8035e081a00d782f38035e0c5e00d7802c8035e134200d782f48035e018e00d780d481c6a01a305070068c107c01a305090068c11f401a305cd0068c142c01a307390068c01ec01a3054f0068c1b8c01a302ad0068c0a5c0d79009f82868027e0906009f84088027e03a2009f82368027e0416009f852d8027e0bae009f83bd8027e03f6069c8018c09c4006309190018c13fc006304fb0018c14f4006304f10018c13b400630a530018c0b9c006303790018c214c006305390018c13a40063051f0018c141c0063050b0018c0eac006300cd0018c0f0c006304150018c0fdc006305e70018c18bc006302690018c00c4013f039b004fc24e4013f0739004fc024c0bd100318286800c6090600318408800c610a6003180e8800c608da00318105800c614b600318306800c60bae003180fd81a72001700010005c212c001709db0005c2464001704ff0005c13ec0017053d0005c13c4001702710005c0124001703c30005c00f4001708110005c0c44001702e70005c0de4001708530005c13b4001705390005c13a40017051f0005c2024001704f90005c13f4001705090005c09640017050b0005c108c001705070005c0cfc001703f50005c027c0017011f0005c0484001701170005c222c001703b90005c0094001700d50005c0e6c001709390005c0564001700bd0005c0344001700310005c002c01af07e3006bc01f40d4d00bd8283802f613b600bd8188802f6004a00bd820f802f60a1600bd81d5802f6019a00bd81e2802f60a1e00bd8404802f609f200bd827e802f60b2e00bd829b802f60a1200bd8000802f604b200bd823e802f6056200bd8211802f60b9a00bd8069802f60bf600bd83a5802f6052e00bd821f802f6076a00bd8059802f6049e00bd805e8035e017e00d780d58035e0d7200d782cf8035e0b4e00d783348035e056e00d78325816da01ab050d006ac120414b5) (ReplayFast.packedGroup 3 0x4968052c02dc014b003f0052c141c014b041d0052c142c014b04230052c1734014b05090052c02a4014b00ad0052c02bc014b00570052c25ac014b05b70052c116c0a89000d81fa80036023a000d80de800360a0e000d820e800360a16000d8211800360b9a000d800680296014200a5801280296004600a582f380296081200a58002802960e0200a58032802960a9a00a5833f8029608ba085c8050c0fd4014305070050c1074014302850050c142c014304230050c0ad40143050d0050c16e40143001d0050c179c0143003f0050c018c0143019f0050c18d41395000d81fa80036023a000d80de800360a0e000d820e800360a16000d8211800360b9a000d828480036015a000d802b8003600aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa581fa802960a7a00a5827d8029609fe00a5830980296001a00a5839d8029600ca00a580d080296107a00a58052802a60f7e00a982db802a6054200a980a2802a60fae00a9841f802a6050200a9820b802a6080e00a98004802a60b7600a981c9802a6103600a98152802a602ae00a98240802a6102e00a980ea802a611f200a9834b802a603f6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa5828380296083a00a5814280296000200a58425802960a1600a582118029610a600a5828680296075e00a5847980296066a00a5818380296100e00a5828780296023a) (ReplayFast.packedGroup 0 0xa5800580296037a))))))
def a6 : List (Nat × Nat) := [(5,0x3880f907902b812409103e8180080020), (6,0x1ac4aa81c4079027013007d0388184060029010007403200a), (12,0x1d58e061c403880c005e02d010007c03200b), (24,0x2aa07100fa06c02e00c005e02000f807402a00a), (30,0x1d58e065540e2047415c07101800bc05201f), (77,0x1c407c83941600ad054824812202c), (79,0x17e03880fc07c83c81e00e40568274122028), (80,0x155038809c04c02000fa05c01800a404c02000e806402c00a), (82,0x7101f20f2057027013009204881f40e204001800b8052020), (104,0x38810007c83d80e206c01e00bc05a024010006402c014), (106,0x2fc07101f20f206682b4122028)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115007bc217401ef004303a2403d60a1600f58037803d6131e00f5827d803d609fe00f58309803d6068600f58287803d60a0e00f58066803d6037a00f58211803d6056a00f58429803d60a1a00f58079803d6082e00f58203803d6081600f5806b803d6065a00f582e1803d6054200f580a2803d60cd200f583ae803d6030a00f5819d803d6148600f5825f803d6020200f5819e803d6067200f583ba803d611f204968079c142c01e7006f0079c141c01e700cd0079c107401e704230079c173401e700f3007ac024401eb054d007ac198401eb0669007ac116c0b6d00f38283803ce00a600f38285803ce019a00f3820e803ce0f7e00f383eb803ce0b8600f382db803ce0e7a00f380d4820f201e3098f0078c13ec01e304ff0078c184c01e303430078c143c01e302f50078c141c01e300530078c142c01e300cd0078c06f401e3041d0078c0a1401e305090078c000401e302590078c11f401e304230078c214c01e305cd0078c143401e304090078c16e401e300050078c009401e307010078c018c01e301810078c020401e300910078c069401e3054d0078c1b9401e307b90078c198401e302ad0078c116c01e3045d0078c0a5c01e3010f0078c0cb401e305b70078c217401e306bb0078c0ce401e302a10078c051401e309870078c092401e304970078c12fc01e3033b0078c1dd4067900ed8000803b6109600ed84c7803b609f600ed827f803b60c2600ed81a1803b60a1e00ed8429803b6112200ed8283803b600a600ed8285803b6019a00ed8005803b6037a00ed840e803b609e600ed8277803b6082a00ed820c803b607f200ed81fb803b601b600ed814d803b6023600ed808a803b6067600ed842e803b6008600ed8342803b604d600ed8004803b6000600ed819c803b60bce00ed811a803b600de00ed83fb803b6118600ed8076803c6012200f1839e803c60f8600f18153803c6067a00f184c5803be047e09428076c141c01db00530076c142c01db00cd0076c107401db07bf0076c1f5c01db05c30076c16dc01db073d0076c06a40f6500db820c8036e082a00db82838036e0a1600db80668036e084600db82868036e01ae00db83eb8036e012200db80d28036e0cd200db806281c72015305070054c0294015300530054c142c015300cd0054c002c015301bd0054c1074015300010054c212c015309db0054c267c015304230054c0474015300a9006dc0f5c01b703d9006dc01bc01b700ed006dc036c01df073b0077c038401df07f70077c26e401df00650077c023401df01390077c068401df07bf0077c198401df07c30077c19a401df06510077c157401df05630077c1cbc01df010d0388403b60a0e00ed8285803b6019a00ed8429803b6082a00ed820c803b607ea00ed818a803b6119e00ed8287803b609da00ed8278803b60a7a00ed827d803b609fe00ed8309803b601ae00ed83eb803b6012206688054c002c0153011d0054c141c015300a50054c014c0153050b0054c0334015301bd0054c1074015300010054c212c015308090054c13e4015304fd0054c09c4015305090054c09640153050d0054c0894015309db0054c11f4015304230054c214c015300a90076c224c01db03f50076c038401db00ed0077c00fc01df00650077c023401df01a10077c1efc01df06610077c194401df050f0077c03bc01e304010078c105c01e304090078c1c7401e300c50078c19a401e306210078c1a4c111900ef8283803be0a1600ef8066803be011a00ef8330803be00a600ef820e803be00ca00ef83df803be101200ef827c803be09fa00ef8284803be08fa00ef8211803be10a600ef82e6803be0a8a00ef844a803be10d200ef83eb803be055a00ef822e803be11c200ef8151803be0b6e00ef842a803be0d7600ef8280803be047605348076c0fd401db011d0076c141c01db00530076c142c01db00cd0076c06f401db041d0076c108c01db02b50076c143401db078b0076c19fc01db06df0076c0fcc01db00c30076c03b401df04010077c105c01df04090077c18d401df08850077c28ac01df019f0077c1f0c01df06930077c15540e5500ed8285803b60a1a00ed8211803b60dbe00ed8063803b60a0e00ed820e803b6056a00ed82e6803b6123a00ed806f803b60fde00ed82878036201c303f50070c173401c305070070c1d1401c301090070c009401c300b50070c04dc01c305f90070c1104016500df822a8037e0aa206508054c0474015305070054c014c015301bd0054c1074015308090054c13e4015304fd0054c142c015304230054c02a401bf00db006fc028401bf0023006fc179c01bf09dd006fc102401bf0005006fc1c0401bf0065006fc069401bf00d9006fc19440a1d00db82838036e00a600db82858036e019a00db820e8036e084600db84298036e0b9a00db82868036e062a00db84678036e0a1e00db82768036e09e200db829e8036e09f600db827f8036e0c2600db806c8036e00ca00db803e8036e011a00db83df8036e0f7200db83308036e0b8600db81808036e0b6e00db83078036e090200db83eb8036e050e00db80628266a01b30507006cc014c01b3050b006cc033401b3041d006cc0a1401b30423006cc0ad401b3050d006cc1b7c01b300c3006cc031c01b30581006cc170c01b3060f006cc024401b301a9006cc20f401b30635006cc1f5c0b6d00a98142802a610a600a98314802a60a1200a98283802a6082a00a9820c802a607fa00a981fa802a607f600a9818a802a6119e00a982f3802a60a1e00a98276802a604d200a98278802a60a7a00a9827d802a609fe00a98309802a601ae00a98150802a60fae00a983b2802a6042e00a98032802a604ea00a8806bc141c01af0053006bc142c01af00cd006bc107401af0423006bc02f401af05bb006bc069401af01a9006bc1efc01af066102db402f602a200bd80aa816da015305070054c014c0153050b0054c0334015302850054c1734015301450054c1f5c0153058d0054c06940153018b0054c24d410b9) (ReplayFast.packedGroup 3 0xf1801a803c601da00f18025803c600ce00f180bf803c6034600f183eb803c60bda00f1805e803c60f6600f1842e803c60b7600f182db803c6021200f1808d803c6029200f184c0803c60f2200f18378803c60e8e00f18308803c60e4a00f180b38109201db050b0076c141c01db00cf0076c1fc401db0831042e402a607f200a9820a802a60a0e00a98010802a60a1600a98067802a6083a00a98001802a6139600a98031802a600ce00a98342802a61062085c8052c002c014b00010052c212c014b08530052c141c014b00a50054c02a401db03430076c263c01db08910076c0bd401db050f0076c13ec01db04ff0076c184c01db00ed0078c017401e300f1007bc179c01ef00f5007bc046401ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x210078c06f401e3041d0078c0a1401e3050b0078c108c01e305cd0078c143401e305b90078c001401e300570078c1b8401e3090f0078c02f401e3004b0078c067c01e306b70078c031c01d900a98309802a60a0e00a98010802a6037a00a984cf802a60a1600a98211802a6056a00a9820a802a6083200a981fc802a607ee00a98054803c60bce) (ReplayFast.packedGroup 0 0x1e306130078c141c01e3))))
def a7 : List (Nat × Nat) := [(82,0x3880f907902b813809804902440fa07102000c0052020), (84,0xeac6b12aa07100fa07103080c005c029010007c032015), (94,0xeac70303e81c40da066), (107,0x3ab1c0c38808003e81d00e206602e00c005e029), (108,0x1d58e061c408e027010007d038817006002f014808003a014), (109,0x3ab1c0c3880ae04001f40e205c01800bc052015), (111,0x8003e81cc0b803c01c00c8048014), (112,0xe2038010007d030815c07c038013008003a019), (118,0x6b10e204780c2054010007c034016), (119,0x3e41b80d5068033c19a0c90510248122088), (120,0x3ab1ac438809803e81c40c205c01800a404802000f8064028005), (121,0xeac7030e202b810007d038817006002f014809002800b), (122,0x3880ff07c83c81800ae04e01f40e206102e010006002f014807002800b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16782e18059e10ee016780c78059e00e2016783308059e0f46016783158059e0916016781478059e003e016781308059e03d20167835a8059e09a6030e80b2c000402cb084b00b2c214c02cb08cf00b2c13b402cb04f100b2c14f402cb04fb00b2c13fc02cb061300b2c0c5402cb050f00b2c141c02cb005300b2c142c02cb00cd00b2c143402cb048300b2c06f402cb016500b3c0a0402cf041700b3c101c02cf040900b3c102c02cf00d700b3c0c0402cf062f00b3c170c02cf02a100b3c051402cf01d100b3c170402cf05a100b3c1c5c02cf030d00b3c0a9402cf018500b3c1a5c02cf0a4300b3c07ec02cf010100b3c125c02cf08f901854059610a6016584678059609da01658278805960a7a0165827d8059609fe0165830980596062a0165828780596037a0165828380596083a01658285805960846016582e68059602ca016780ad8059e08ba016782a68059e0fae00d680b2c214c02cb08cf00b2c13b402cb04f100b2c14f402cb04fb00b2c13fc02cb061300b2c141c02cb005300b2c142c02cb00cd00b2c143402cb048300b2c06f402cb041d00b2c0a1402cb042300b2c064402cb012700b2c00dc02cb058100b2c1d3402cb05c300b2c0c3402cb05a300b2c15fc02cb01d300b2c0c0402cb028700b2c01c402cb077900b2c16dc02cb052d00b2c051402cb07d700b2c146c02cb018100b2c1dd402cb04bf01874058e0a16016382118058e037a016382838058e083a016380298058e050a016380c88058e0b02016380668058e1062016385008058e00ce016380388058e0fae05b680adc184c02b7050700adc014c02b7050b00adc033402b7041d00adc173402b7085d00adc056c02c700bb00b1c069402c708c700824056e0c26015b82838056e00a6015b82858056e019a015b820e8056e0fae015b83df8056e020a015b84628056e035206608016c141c005b01510016c014c005b00a50016c2634005b041d0016c002c005b00010016c212c005b09db0016c0fc4005b04150016c09cc005b015b0016c0fe4005b03f70016c00b402c7029b00b1c046c02c7011500b1c059402c7016300b3c143c02cf045700b3c0d9402cf002100b3c18bc0b79016582838059600a6016584c6805960a1a016582418059610120165827c8059609fa01658429805960a3e0165844780596113e016582748059603a601658469805960daa016584058059604f2016580b28059e09fe0167827d8059e0a7a016782788059e09da0167829c8059e0d02016783f58059e13d2016782458059e00120167843b8238202cb050700b2c107402cb085300b2c050c02cb052700b2c225402cb087704704058e0a0e016382858058e019a016384c68058e0a1a016382418058e083a016384048058e09f2016381388058e10a6016380ae8058e02c60165827f805960a460165827d8059603a60165829e805960daa016582788059604f2016582768059610ae01658010805960fee01658317805960bce016583758059600ce09ca80b1c263402c7050d00b1c141c02c7085d00b1c208402c7010900b1c009402c7004300b1c1b4c02c7000900b1c000c02c705e700b1c1fdc02c7035f00b1c262402c701d300b1c234c0915002d80ad800b607f2002d8139800b60832002d820a800b60a0e002d80a8800b600a6002d8285800b6019a002d8052800b6131a002d8005800b6037a002d820e800b60002002d8425800b61012002d827c800b609fa002d8138800b613b6002d8211800b610a6002d8286800b602be002d8287800b601b6002d80ae800b6111e002d8010800b613d2002d8420800b60012002d80168058e0ea6016384708058e0e220163844f8058e10ee0163809d8058e03a6016384698058e0a4a01638418814a202bf050b00afc108c02bf05cd00afc141c02bf045700afc194402bf036500afc06ac02bf00210059405761012015d827c8057609fa015d83098057613c2015d827f8057614a6015d827d8057609da015d829e813c202b7027300adc105402b7050700adc054402b7005300adc029402b7098d00adc143402b7048300adc002c02b701bd00adc107402b7000100adc212c02b7085300adc0c5402b708cf00adc0be402b7050f00adc13b402b704f100adc14f402b704fb00adc13fc02b7061300adc036c02b7029b00adc046c02b7011900adc045402b7030d00adc217402b7082100adc074c02b708d300adc00a402b706d500adc122c02b7027900adc21dc02b700ed00adc0c2c02b7006703d540546014a015184c6805460a1a01518241805460016015180de805460a0e0151820e80546000201518425805460a16015182118054610a6015181d78054611e60151818380546100e015181ad805460a1e0151829e8054609f60151827f805460c26015180548054602060151807880546006a0151808980546020a0151815080546028a0151802b80546028601518356805460e16015180048054605020151820b80546080e015181d2805460b76015181c980546054a015180ab8054603a20151834b80546074e015180fd8054611f2049680a1c141c0287002100a1c018c0287006700a1c20cc01d9011382838044e0042011380cf8044e034601138419803b2020b00bd0082c108c020b083d0082c16ec020b045b02db403c60c2600f18283803c6004200f180de803c601ee00f08081c201c0207053d0081c13ec020704ff0081c141c020700210081c142c020700cf0081c06f4020700010081c14340207029b0081c046c020701190081c0454020703a70081c2174020708210081c1d1402070a2d0081c04a40207004b0081c0404020700fd0081c12f4020703a50081c0ea4020702790081c21dc020704d30081c122c020702610081c08ac0d6900f78283803de083a00f78285803de082e00f78204803de081600f782f3803de00aa00f78001803de003a00f78031803de033e00f78356803de0f6600f780a2816da01e305070078c008401e3041d0078c03c401ef05e7007bc015401ef09cb007bc018c0039) (ReplayFast.packedGroup 3 0xbb814d802ee023600bb808c802ee022a00bb8186802ee10ba00bb8014802ee025200bb805d8059e0812016782058059e0c5e016782e1818aa01770853005dc233c017704ed005dc13c40177053d005dc13ec017704ff005dc2174017702f9005dc141c01770053005dc142c017700cd005dc107401770423005dc173401770167005dc0244017700bb00b4c153402d3066100b4c231c02d3045b04624059e05f2016782838059e10a6016784678059e09da016782788059e0a7a0167827d8059e09fe0167842e8059e0052016784108059e0c260167818a8059e0a1e016780298059e0a16016780668059e083a016780008059e0a1a0167844a8059e0fae016783df8059e06160167805e8059e118a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb8005802ee000200bb8425802ee10a600bb818a802ee112600bb8467802ee05f200bb8287802ee09da00bb8278802ee0a7a00bb827d802ee09fe00bb8309802ee02ca) (ReplayFast.packedGroup 0 0xbb8016802ee0a0e00bb80a8802ee00a600bb8285802ee019a00bb8052802ee131a))))
def a8 : List (Nat × Nat) := [(22,0x3880f907902b813009204881f40e204001800a4040015), (93,0x3880f907902b813009204881f40e204001800a4040018), (120,0x3ab1ac4aa81c404c01f40e206102e00c005202000f806402800a), (123,0x3ab1c0caa81c404c02000fa07101800a404a02000c805802800a), (129,0x1c407c83c81800ae04e82480fa071030817408002e010007c032014), (130,0x75638185f010007d03881980b803b), (137,0x35887102fa061010007c034019), (161,0x3588710252061010007c034019), (168,0x3880f907902b813009204881f40e204001800b8052020), (173,0x1d58d621c407902000fa07102e01680a803001780a404801f), (174,0xe045540e203c81c00c004f0274130092030810006002f0148080032010), (175,0xe2030013c08003e81cc0b804001f00e004c019), (177,0xeac7030e201f40e206102d80c005e029012008003e016)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb8058802ee01da00bb83f8802ee004e00bb842e802ee0bce00bb8337802ee07da08468058c142c016305070058c019c016301a30058c1f5c020900a5830980296037a00a58285802960a1200a5828380296015a00a5802b8029601da00a580d180412005b000b0016c06f4005b05070016c1074005b02850016c0004005b084b0016c2024005b04f90016c13f4005b02710016c276c005b08530016c1434005b050b0016c0294005b098d0016c0544005b00cd0016c014c005b002d0058c02ec016300b100afc0a6c02bf011b00afc046402bf011500afc059c02bf050f00afc057c02d3087100b4c057402d307ef00b4c223c02d3074500b4c009402d30a2d00b4c28bc02d3012900b4c1fdc02d3004b00b4c018c02d3008b00b4c02d402d305b900b4c006c02d304bd00b4c1efc02d3066100b4c269402d300c300b4c158402d3060f00b4c100402d3016d04344059e0a0e016780298059e0a16016780668059e131a0167820e8059e050a016780058059e0002016784258059e10120167827c8059e0846016784298059e0b9a016782228059e0892016782238059e08ae016781b28059e077a016784628059e0042016780e98059e0b72016780598059e0b7a0167805a8059e03560167800f8059e0c5e016782718059e0faa016783708059e119a016782998059e11c20167814b8059e04d6016781528059e04620167839b8258202bf068100afc045402bf011900afc046c02bf050700afc014c02bf050b00afc033402bf098d00afc143402bf048300afc06f402bf041d00afc0a1402bf080900afc13e402bf04fd00afc108c02bf085300afc017402bf004300afc217402bf04ff00afc148c02bf04fb00afc074c02bf053d00afc13c402bf04ed00afc14e402bf085700afc13a402bf002100afc1fdc02bf05b900afc179c02bf051f00afc0fcc02bf043700afc057c02cf028100b3c101c02cf040b00b3c170c02cf016700b4c223402d3018f00b4c01c40afd0167827f8059e09f60167829e8059e09e2016784098059e10120167827c8059e0a46016782838059e00a6016782858059e019a016782118059e10a6016781508059e028a016782b98059e0d2e016784b68059e050e016780c28059e0afe016780cc81bc202bf050700afc014c02bf050b00afc033402bf01bd00afc107402bf042300afc04bc02bf045b00afc065c02bf019d00afc170c02bf057f00afc01c402bf05b700afc051402bf07d700afc06040de1012f8283804be0042012f82e6804be0a92012f82a5804be0faa012f8096812f2016300bb0058c00b4016305070058c0544016300530058c142c016300cd0058c02940163098d0058c002c016301bd0058c1074016300010058c212c016308090058c13e4016304fd0058c09c4016305090058c0964016302b10058c267c016305cd0058c057c016300b10097c0a04025f04010097c105c025f04070097c1024025f040b0097c04bc02cf002100b3c058c02cf016900b3c280c02cf008b00b3c02d402cf013700b3c198402cf00b300b3c295402cf064d00b3c059c0fdd01698285805a6037a01698283805a6019a0169820b805a6050201698203805a6081201698205805a6025e01698010805a602c6016983fb805a6080201698000805a610960169820e805a6131a01698029805a602be01698287805a60a1a01698241805a608460169815a805a610a60169802e805a601ae016982e1805a601ee01698150805a60eba0169844f805a603a601698021805a602ce0169842e805a60ab60169816f805a60ae60169834b805a612da016980fd805a601160169824b805a609c60169847c8238202cf050b00b3c06f402cf050700b3c033402cf002100b3c058c02cf07f700b3c014c02cf041d00b3c0a1402cf042300b3c143402cf042b00b3c043402cf083300b3c1e6c02cf05cb00b3c067c02cf074900b3c0314129d016382118058e056a016384188058e034605ec8021c141c0087004303a2404be0002012f8425804be0a0e012f820e804be037a012f84c6804be0a16012f8066804be00a6012f80af804be0a1e012f8286804be0906012f8138804be13b6012f8211804be056a012f8429804be14a6012f8447804be06ae012f8276804be02ba012f80e8804be09e2012f802e804be01ae012f82e1804be0a7a012f82f3804be0542012f83ae804be09f6012f839e804be102e012f80c2804be0ae6012f8521804be0d2e012f8080804be03f6012f840d804be11f204968058c141c0163041d0058c06f40163050b0058c0334016300530058c057c0163050f0058c2024016304f90058c13f4016309db0058c214c016300b10097c0084025f01650097c04bc02c7061300b1c21c402c7015d00b1c13fc02c7051f00b1c13ec02c704e900b1c14f402c704f100b1c13b402c7053900b1c101402c70a0100b1c280c02c707ef00b1c04dc14a9012f8283804be083a012f80b2804be050a012f8029804be0042012f82dc804be0fee012f8285804be019a012f80de804be0a12012f8000804be04b2012f8429804be0d02012f802e804be02c6012f82f3804be02b6012f827f804be09f6012f829e804be09e2012f8276804be0a72012f8274804be0a3e012f81f9804be02ce012f8031804be00ce012f80c0804be034a012f83ea804be0e9e012f8082804be025e0a4280b3c141c02cf041d00b3c142402cf047d00b3c0ac402cf050b00b3c21a402cf07d700b3c0a8c02cf00d700b3c041402cf019f02cf405960a1601658211805960b9a016582838059608ba016582a4820ca016305070058c1074016301bd0058c142c016300cd0058c014c0163015f0058c143c016302850058c108c016308530058c1734016305090058c223c0163015d0058c0174016300f30058c179c016305b90058c0014016300b100b2c009402cb070100b2c018c02cb018100b2c024402cb01a500b2c153402cb069100b2c041402cb010f00b2c058402cb014500b2c1c5c02cb07a500b2c12fc02cb06c900b2c03940e55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa0500a8c285c02a3000b00a8c06f402a3000100a8c212c02a3050b00a8c108c02a3085300a8c143402a3050700a8c0ebc02a308f300a8c0cd402a3080700a8c0d6c02a3050f00a8c047402a3053d00a8c033c02a3002f00a8c13ec02a304ff00a8c184c02a300bb00a8c1e2c02a3004d00a8c019402a3013900a8c068402a307f100a8c041402a302a100a8c1f5c02a3028100a8c105c02a3040700a8c162c02a305bb00a8c0e4c02a3085d00a8c0a9402a3015700a8c120402a303a700a8c075402a3069700a8c07ec02a3049700a8c23e402a303a500a8c0404107100bb8309802ee0a1600bb8017802ee0a0e00bb8067802ee023a00bb80de802ee084600bb820a802ee083200bb81fe802ee07f6) (ReplayFast.packedGroup 2 0x57e082a015f81f88057e0a0e015f80298057e0a16015f80668057e083a015f82118057e0b9a015f83408057e01b6015f82878057e08ae015f822c8057e0686015f83288057e06ca015f81fd8057e034a015f80d58057e035a015f80178057e112a015f83808057e0166015f82688057e0b8e015f80138057e00de055280a8c00b402a3))))
def a9 : List (Nat × Nat) := [(22,0x1c407c83c815c09804902440fa07102000c0052020), (33,0x3ab1c0c388071030815c06002f0148080032014), (82,0x75635887100fa07103081700a8029013808003e01a), (88,0x1d58e061c408f82000fa07102e00c0052024), (93,0x756358955038807d0388184060029010007c03a015), (151,0x1c403a01840ba03e01e00e004802000f8068032014), (168,0x1c407c83c815c09204881f40e204001800b8052020), (175,0x7030e203c81800ae04f027010007d038817008003001780a402a010), (177,0x10007d03a01840b603e01d808003e016), (178,0x38807d0308154070024010007c032014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f8211805fe0a1a017f83a2805fe007e017f8045805fe016a017f80cf805fe0dbe017f84d2805fe0186017f8063805fe0c2a017f8307805fe08a60a1280bcc141c02f3005300bcc142c02f300cd00bcc107402f303cd00bcc143402f3050900bcc000402f3022500bcc276c02f302b500bcc038402f3058b00bcc221402f307ed00bcc135c02f3017900bfc09d402ff002300bfc17fc02ff05e700bfc086c02ff073d00bfc0a9c0eed01798285805e6084601798283805e601420179841d805e6007e073a80b4c24c402d3067300b4c184c02d304ff00b4c13ec02d3053d00b4c13c402d304ed00b4c214c02d308db00b4c202402d304f900b4c13f402d3027100b4c285c02d3098d00b4c294c02d309e101894024600020091842580246009200918498802460ce6009183098024609fe00918283802460a16009180668024610a60091846d80246083a009184048024609f20091827e802460a120091812c8024613b60091821180246068200918048805a606c6016984ef805a6133201698189805a61082016980bc805a602d2078a80bcc0d8c02f3050700bcc014c02f3050b00bcc033402f3041d00bcc142402f3047d00bcc0ac402f3042300bcc143402f3041900bcc0fec02f3062f00bcc175402f3006700bcc023c02f301a300bcc225402f3086900bcc1ba402f304b900bcc0a8c02f300c500bcc1ae402f302b7038e40246000200918024802461096009181a080246126200918339802460a0e00918029802460a16009180668024610a60091846d80246083a009184048024609f20091827e80246079a009182848024604b20091828680246044a009184ed80246084600918502802460626009181fa8024613ba00918048805e601b20179815b805e602a2017983a2805e61076017983f6805e604ea0179826b805e60bfe0179810d81a8202a303f500a8c107402a3003f00a8c018c02a3073b00a8c272c0bcd00d981fa803660a1600d9821180366056a00d982e6803660a1a00d98070803660fde00d9822e80366123a00d982a280366018e06de8048c141c0123050b0048c03340123041d0048c26e4012308ad0048c01bc012300650048c272c0bcd002d8283800b6083a002d8005800b60002002d8425800b60a12002d812c800b608fa002d8158800b610a6002d8285800b6037a002d801680246142e009185028024602a2009180668024600a60091806c80246023a0091808c80246022a009181a180246131e00918448802460642009182878024609f60091827f802460c260091842e802460052009180948024602f2009182e1802460c5600918317802460812009180af80246118a0091833080246030a00918048805fe0352017f844a805fe096e08c080bcc06f402f3050700bcc107402f3028500bcc142c02f3042300bcc143402f3058100bcc1efc02f300c700bcc019c01d901718283805c60a1601718066805c60cc2017180d481eca02bf028500afc173402bf050700afc051402bf018b02c64036602a200d9801680366140a00d9850b80366001600d980de80366000200d9842580366101200d9827c8036609fa00d98138803660a1200d9812c8036613b600d9828580366084600d98429803660a1a00d980af8036601b201718309805c610e20171827f805c609f60171829e805c6131e01718278805c609da0171842b805c60f16017180b4805c608020171820b805c608120171829c805c6129201718274805c6018a0171828f805c60c5e09fa80b4c019402d3050700b4c107402d3050900b4c11f402d305cd00b4c151402d3089500b4c21a402d302ad00b4c144c02d302a300b4c090c0d7500d984ed8036604e200d9800080366109600d9800580366005a00d9850b80366140a00d980a88036602be00d980de803660a1600d9806c805a602d20171820b805c6081201718205805c602e2017982e1805e60a1e0179822c805e61292034280b8c141c02e3005300b8c142c02e300cd00b8c06f402e3000100b8c214c02e3017100bcc224402f300f500bcc18bc02f305e700bcc28ac02f3071700bcc009c02f3008f0375405c60a0e01718285805c6019a0171820e805c6056a01718286805c6110a017184a4805c6018a094e80a0c17340283050700a0c04a4028308c700a0c062c0283014100b8c1e9c02e3043d0388405a60a0e01698029805a6142e016980de805a6083a01698142805a6000201698425805a60a1601698211805a60b9a0169806f805a60a1e01698058805a602ce016983c5805a6131e0169827d805a609fe016980b4805c602b60171822e805c601ae017180a28161202d3050700b4c014c02d3050b00b4c033402d30a0500b4c285c02d3027700b4c06f402d3041d00b4c0a1402d3000100b4c212c02d309db00b4c108c02d3050d00b4c0a6402d3019100b4c049c02d3083100b4c00dc02d3084700b4c220c02d3058100b4c1d3402d3027500b4c007c02d305f300b4c170c02d3033b00b4c0cf402d305a300b4c15fc02d3032d00b4c0a1c02d3007100b4c075402d3077500b4c1de402d3051b02964059e0a16016782838059e00ca016780d08059e0fae0104806cc141c01b3050b006cc033401b3081d006cc13cc01b304ef006cc108c01b30853006cc143401b308c3006cc0d9401b3050f006cc036402cf006500b3c023402cf01a100b3c041402cf07d700b3c19a402cf041700b3c03140e39015f82838057e0a16015f80668057e037a015f84048057e09f2015f827e8057e0846015f84298057e07e2015f820a8057e0832015f80af8059e0c260167827f8059e09f60167829e8059e131e016782788059e07fa016781fd8059e09da0167842b8059e1082016783a98059e02ce01698013805a60052016983f7805a60e8201698337805a6034201698202805a600d201698037805a60b12085080b3c142c02cf002f00b3c141c02cf00cd00b3c06f402cf041d00b3c108c02cf016300b3c20b402cf07ef00b3c019c02cf01a300b3c20ac02cf086900b3c05c40b75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36300bfc1e2c02ff062f00bfc27ec02ff028700bfc0314133501798000805e6109601798024805e613b6017980b4805e6012201798203805e6073a01798205805e608120179820b805e6082a017981a0805e6126201798339805e60a0e01798285805e6019a01798429805e611b60179820e805e610120179827c805e609fa017982cb805e6079a01798284805e604b201798286805e6044a01798502805e60626017980bc805fe056e017f80bf806560326019583f68065609ae0195835080656043601958130806560bfe019580f28122a0327050d00c9c12040327041500c9c142c0327042300c9c17340327019100c9c26e4032708ad00c9c0a1c1335017f8283805fe00a6017f8285805fe019a) (ReplayFast.packedGroup 2 0x16c002c005b00010016c212c005b00490016c276c005b002d0048c0eb4012301690048c0d040123011d0048c0004012300490048c212c012309db0048c05a4012303410048c214c012308db0048c141c0123041d0048c142c012304230048c17340123050d0048c024402f3041500bcc101c02f3040900bcc0e7402f3048100bcc05e402ff))))
def a10 : List (Nat × Nat) := [(22,0x7101f20f2057024812207d02000c0052020), (108,0x3811abc3880e004001f40c205c02d00f8070026012008003a019), (160,0x1c404001b80d006703081700ae03e01c009804001f), (168,0x2aa04640b803c01b80c00520240100074032004), (175,0x388071033815c07c0300148098048016), (179,0x1d58e061c408e82000fa07102e00c0052024), (184,0x1c404001f40e807103580c005e029), (201,0xe202b412207d02e016c07c038012808003a019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13f823e804fe0a16013f8211804fe082a013f8139804fe03de013f80f3804fe140a013f809f8089e0342022780d18089e036a022780d98089e034e022780f28089e042a022781118089e07fa022782788089e04420227829e8089e09fe04fa8111c09c4044708530111c14340447050b0111c1424044708110111c292c044708130111c07140447017f0111c2144044704810111c11b40447020b0111c0354044709070111c09b4044707850111c1dbc044706d1025340886000202218425808860c26022183408083a042b01bd010ac0c9c042b094d010ac0cb4042b01c5010ac055c042b00ff010ac11b4042b020b010ac1b34042b02a302564083e04e6020f820c8083e07e2020f80de8083e0a0e020f82858083e019a020f81388083e0846020f82868083e07f6020f81078085610ba02158019808560cde0215837380856050e021580378085604da021581088085601da0215809380856004e021583a981622042303530108c0d5c0423048104c24083e0a16020f82838083e0e86020f80808083e0412020f801781fc2041303530104c05fc06b901558283805560a1601558066805560b9a0155802d80556031600b2809fc1064027f0411009fc06f4027f0001009fc212c027f0809009fc13e4027f09db009fc1424027f047d009fc142c027f0423009fc0ad4027f050d009fc20f4027f05bb009fc1c74027f05ed009fc055c027f0159009fc0554027f00c5009fc2534027f03fd009fc02fc027f04ff009fc148c027f04fb009fc14f4027f04f1009fc0354102500bf80de802fe0a0e00bf8285802fe019a00bf82e6802fe118a00bf842e802fe00b600bf8334802fe031600bf809f802fe017e02098336802ca03df041900f7c105403df01bd00f7c214c03df050d00f7c142c03df050900f7c0fd403df03f900f7c0d0c03df098f00f7c0c9c03df050f00f7c13ec03df04ff00f7c184c03df01e900f7c06d403df01a700f7c06c403df01e500f7c0cb403df048100f7c11b403df020b00f7c026c03df09bd00f7c125c03df057500f7c07ec03df081700f7c261403df015700f7c03fc03df026d00f7c18940df901e98309807a6037a01e98283807a60a1601e98066807a6084601e9815a807a60a1a01e98082807a60e3a01e982f6807a600b601e98062807a610ba01e984d2807a6017e066880f3c09cc03cf041900f3c105403cf01bd00f3c207403cf04f300f3c142403cf047d00f3c214c03cf062900f3c143403cf050b00f3c0c5403cf08cf00f3c0bf403cf050f00f3c13b403cf04f100f3c14f403cf04fb00f3c13fc03cf061300f3c06fc03cf01b500f3c069c03cf01b100f3c079403cf054100f3c120403cf046d00f3c082c03cf009b00f3c11ec03cf09bd00f3c125c03cf08ef00f3c07ec03cf030d00f3c250403cf098500f3c03fc03cf026d00f3c18940df901e580ac81ce2037f085300dfc233c037f04ed00dfc13c4037f053d00dfc13ec037f04ff00dfc184c037f031500dfc143c037f081d00dfc13cc037f050b00dfc108c037f010500dfc16ec037f02a100dfc0564037f094100dfc1504037f01d504b1405a6005a01698005805a6000201698425805a6103a01698138805a6009201698285805a6084601698286805a60a0e016981d6805a60a8601698403805a609da0169829e805a609f60169827f805a60332016980b4806fe053601bf808e806fe023601bf808c806fe022a01bf819a806fe074e01bf842e806fe090601bf850b806fe14a601bf80e9806fe01aa01bf8014806fe10ce01bf8081806fe102601bf820a806fe083201bf8139806fe0daa01bf813c806fe022601bf8076806fe0e6a01bf803f806fe018a070880b4c000402d3084b00b4c00b402d3004900b4c0eb402d3019900b4c201c02d3053d00b4c13ec02d304ff00b4c207402d3054300b4c13b402d3000b00b4c06f402d3027100b4c142c02d3042300b4c141c02d3016900dfc285c037f0a5300dfc219c037f00cf00dfc0084037f017900dfc06bc037f003700dfc2174037f07cd00dfc067c106500378285800de08460037815a800de006e01bf808981772035f074500d7c04dc14a9019d82a8816ea02f3042300bcc106402f303f900bcc16ec02f3016300bcc06cc02f30a55042e405a6000201698425805a6005a01698024805a6075a016980cc805a6100e0169829e805a609f60169827f805a6103a016982a1805a609da01698005805a6037a01698429805a611e601698138805a60a1601698211805a60a0e016984c8805a6032a01698433805a6083e016981fa805a602d2017980bc80676082e019d82c5806760b76019d842e806760342019d80cf80676021a019d8399806760e76019d83718067607c2019d80118179a032b080700cac14f4032b04fb00cac13fc032b000100cac0124032b03ad00cac06f4032b081d00cac150c032b038100cac142c032b042300cac0ad4032b050700cac292c032b00cf00cac00bc032b019500cec17d4033b078b00cec0134033b01a100cec1fc4033b05dd042e40666103a019982a18066602ae019980ac80666074e0199806a80e4a032b050b00cac00bc032b050700cac033c032b080700cac14f4032b04fb00cac13fc032b01bd00cac0ad4032b041900cac09cc032b03fd00cac05fc032b03a500cac0404032b082b00cac2174032b01270444405fe049e086080bcc000402f3084b00bcc201c02f3053d00bcc13ec02f304ff00bcc06f402f3081d00bcc150c02f3050b00bcc108c02f302b500bcc024402f3045d00bcc05a402f3085d00bcc22b402f301a100bcc177402f3098700bcc056402f303a700bcc03540725016981fa805a6037a01698000805a610960169840e805a60a8601698285805a6084601698286805a60a0e016983a2805a611ca0169801f805a600f6016980cf805a601fe0169836f805a6074e01698322805a601aa03928048c0fd4012305070048c107c0123050b0048c108c012305cd0048c1434012305450048c1544012306df0048c031c0e39) (ReplayFast.packedGroup 3 0x1ef804d807be130a01ef84de807be03f60496805fc214c017f08cf005fc13b4017f04f1005fc14f4017f04fb005fc13fc017f0613005fc0c54017f050f005fc0bf4017f081d005fc13cc017f04ef005fc24a4017f01bd005fc142c017f0423005fc0ad4017f083d005fc06fc017f0105005fc104c017f045b005fc1174017f02a1005fc0584017f01ef005fc089c017f0301005fc01a4017f0159005fc1774017d022784298089e0a1a02278240826fa03df085300f7c207403df04f300f7c13bc03df092900f7c06f403df050b00f7c108c03df02b500f7c143403df030d00f7c250403df00ff00f7c18dc03df017d0376404fe02d2013f8016804fe0016013f8000804fe1096013f8024804fe0a12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8cf005fc24a4017f02fd005fc143c017f04ed005fc13c4017f053d005fc13ec017f04ff005fc184c017f00bf0119c0684046701a70119c06a4046707330119c1b7c0467073b0119c09b4046700c30119c07bc046705a70119c1eb4046705c30119c179c046700590259407be10a601ef8286807be0a1201ef8180807be090201ef8236807be0416) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x169005fc0334017f002d005fc002c017f0001005fc212c017f081d005fc13cc017f04ef005fc0124017f09db005fc108c017f0853005fc1434017f0315005fc224c017f) (ReplayFast.packedGroup 0 0x5fc04fc017f0507005fc142c017f))))))
def a11 : List (Nat × Nat) := [(27,0xd621c404001f40d806102d808003e019), (72,0x1c404001f40e805c012008003a019), (95,0x7101f20f2057027013009204881f40e205c02000c0040018), (159,0x3880f907902b813809204881f40e205c02000c0040015), (170,0x71026c06702b80e005e016), (180,0x7101f20f2057024812207d02000c005c020), (188,0x6b104001f40d806102e00f807602000f806402c015), (191,0x3880f906482a4132094), (202,0x1c407c83c81800ae04c82480fa06c030817008002e014008003a010), (204,0xe203e41e40c005702440fa071036810005c028), (206,0x10007d03a01b00b803c01c00c8048014), (215,0x8003081700ae037010007c032014), (223,0x7102f80f2078030013009104001f40e807102e0100050018), (242,0x4b00fa07101d80bc05a024), (243,0x3880f907903c018009804902440fa071030817008003001780a0030015), (244,0xeac6b10e205f015c07d03a01c40c205c02a00c005e019), (247,0xe203e41e40c005482601240910460100058018), (260,0x3880f90600278132094024010005001e), (263,0x1ac438816008f04701f20c004f026412207d03881840b805402000bc058028011008003a015), (264,0x1800bb055027812208c02000b005001e), (266,0x1c40b803c81800b804e026412207d038818408003001600a0038018), (272,0xd621c40b004782380f9079027813209103e81c40c205c02a010005e02c014008003a015), (273,0x17e038811c07c83c813209404902440b803c01600a004001d), (275,0x7101e40e606682b4152091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd82788077609da01dd84088077610ae01dd80ee8084e0e620213813a8084e0426024183a5809060b8a024181278144a04770507011dc1d140477041f011dc142c047700cd011dc142404770613011dc217404770429011dc04340477050f011dc1b8c047705c3011dc02b40965023380d0808ce0e6602338136808ce000202338425808ce04e2023384ed808ce10a602338286808ce0a120233810a808ce09fe0233827d808ce0a7a02338278808ce102202338409808ce090202338236808ce04160233804d808ce130a023384de808ce03f60496810ac142c042b050d010ac108c042b01a1010ac1b7c042b00c7010ac0fcc042b073b010ac1ccc042b08ad010ac141c042b019f010ac1d14042b041f010ac06f4042b02b5010ac1734042b0613010ac2174042b0681010ac1174042b0a25010ac2474042b0933010ac03fc12d10189802280626027e0189800580626037a01898283806260a16018980b480626019a01898016806260002018984258062608460189815a806260ca201898287806260312021584c780856064e0215827d8085609fe0215830980856020a021581508085600b6021580f98085606760215811380856065a021580348085602b202158069808560f9a021582ee808560e8a085c80f9c06f403e7050b00f9c108c03e7050700f9c055c03e700ff00f9c270403e7098700f9c239410b90189809f806260016018980de8062602d2018982858062608460189828680626031201f380ac807ce0b7601f3835b807ce082e01f38063807ce03ca01f3803e81b7a0313050b00c4c108c0313000b00c4c06f40313065100c4c143c0313083d00c4c01140313013f00c4c141c0313016900c4c03340313002d00c4c00040313084b00c4c2024031304f900c4c13f4031302b500c4c14340313018900f9c13fc03e704fb00f9c14f403e704f100f9c204403e7081300f9c035403e7020b00f9c026c03e7052300f9c055c03e700ff00f9c270403e7098700f9c16ec03e706b700f9c18dc03e708e500f9c116c03e700c500f9c023403e707ef00f9c19a40b1d01898285806260846018980de806260ca201898287806260a0e0189820f80626019a01898000806261096018982848062604b2018984ed8062608fa01898286806260c26018980828062605420189802d8062602c20189807080626016e01898046806260272018980be806260cd20189814380626018a0189852e806260e3a0189835b8062610ba0189815680626054a018980ab80626017e0189808880626047e0189849c806260a7a018980928062602020189840d80626049e0189842a806260d760189811d8200a024b01bd0092c1bbc024b062d0092c0a8c024b0297035d4044610a60111828680446070a011181be80446070e011180ea804460902011183bc804460eea0496805fc03f4017f0125025d402de0a1600b78211802de056a00b782e6802de0a1a00b782f5802de0dbe00b7831a802de10ba00b7806382472008b013f0022c002c008b01bd0022c141c008b050b0022c05a4008b00cd0022c00b4008b00010022c212c008b05090022c11f4008b08530022c02fc008b0a050022c0114016f01a1005bc06d4016f01a7005bc06a4016f00b70088c0d0c0223098f0088c2244022303210088c08540223050f0088c13ec022300690088c0564022307cb0088c1a9c022305a70088c0794022304ff0088c105c022303e10088c184c0223062f0088c166c0b6d00b78502802de0a0e00b78285802de019a00b78000802de109600b78138802de084600b78429802de0a1a00b783c5802de0dbe00b7839d802de149600b78447802de06ca00b781a9802de018600b78278802de0a1e00b780e2802de0a7a00b7827d802de09fe00b78309802de016e011182d3804460f5a011182e1804460bce0111802c812ca016f0001005bc212c016f050b005bc1e2c016f0353005bc214c016f0857005bc2074016f04f3005bc1424016f047d005bc1504016f0233005bc07cc0ef90045805f80116027e0045800580116037a00458283801160a16004580b480116019a0045801680116000200458425801160a120045823e80116084600458328801160a1e00458022802de131e00b7827d802de09fe00b78309802de020a00b7805b8044602b2011183e5804460b760111804980446082e01e4805bc263c016f04fb005bc13fc016f01bd005bc142c016f0423005bc0854016f094d005bc0624016f0157005bc03fc016f09c1005bc261c016f0743042e401160016004580de8011602d2004582858011608460045828680116008a00b780ac802de0b7600b7835b802de082e00b78063802de03ca00b7803e81b7a008b0a050022c002c008b01bd0022c00b4008b00010022c212c008b08090022c13e4008b02710022c1424008b047d0022c142c008b0045005bc13fc016f04fb005bc14f4016f04f1005bc2044016f0a4b005bc204c016f00d5005bc0714016f078b005bc11b4016f020b005bc148c016f017d005bc1b34016f0157005bc03fc016f02a30256401160a1600458211801160016004580de801160ca20045828780116107a004582838011602d20045806680116005a00458000801161096004584ed801160562004582e6801160a1a0045830980116020a004581508011600b6004580b08011604660045802680116011a0045805b8011602720045839e801160cd20045838b80116050e0045806180116018a0045852e801160e3a0045835b801160826004581528011602ae0045811c80116047e004581ab80116118e0045800f8011601da0045842e80116008a011182fc804460976011183cc804460202011183658044602220720811fc082c114d02398429808e60a1a023981a9808e6070a023981be808e6003e02398240808e603aa023981c3808e60ef2023983ba8125a046700010119c212c046708530119c14340467050b0119c1e2c046707330119c0d4c046703570119c09b40467020b0119c026c046702110119c07ec092d) (ReplayFast.packedGroup 3 0x3430109c143c042701bd0109c214c0427050d0109c14240427032d0109c12040427046d0109c082c0427009b0109c26f4042704970109c15d4042701fb0109c0cec042709850109c055c042700ff0109c09b404270625037e40776031201dd80d480776034e01dd80da80776033e01dd80d0807760a0e01dd802280776083e01dd809f80776001601dd80de8077602d201dd801680776000201dd842580776101201dd827c80776009201dd8286807760a1201dd81128077608fa01dd828580776084601dd842980776115a01dd83c5807760dbe01dd813c80776018601dd811980776051201dd80ac807760b4e01dd80f280776098601dd814080776047601dd827f807760a6601dd827d807760a7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5980d3801660352005980d6801660362005980ee801660686005984c780166112200598193801660a1e0059827d8016609fe00598309801660426005980348016602b2005983e5801660d4e005982d38016603ca0059811d801660b86005982db8016607c200598259801660fea0059802c8179a0427098f0109c13ec042704ff0109c184c0427) (ReplayFast.packedGroup 1 0x1160a0e004582858011602d20045806680116005a00458005801160002004584258011608460045842980116027e00458022801660312005980cf80166036a))))
def a12 : List (Nat × Nat) := [(34,0x1c407c83c815c09c04902440fa07102e0100060020), (91,0x6b10e205f023809c04001f40b805601c008003a014), (95,0xb002000e206102e016c09e020), (136,0x1c407f83c81cc0c005502a012204e0260100058028), (146,0x5c02c00f907b03d01c00b803e81c40dc06102800c004001d), (249,0x1ac438817c03e81c40c205c0268080032014), (266,0x1ac438817d07903800fa071030817005802000e8064028010), (281,0x1c40be83e41e409204881f40e206102e01000580280100074032014), (284,0x7101fe0f207303001540a804f024409804001780b005000f), (285,0x1ac438812e08c03c80e2064030816806002f0150080032014), (287,0x1d80bb05682a8152091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e782768079e03ce0239850b808e614a602398189808e600420239820f808e6013e02398144808e600d2023984fa808e61402023984fc808e6140602398335808e601160239805a808e6033e02398109808e60c2a0239846b808e6031e02398320808e6082e0a128109c141c0427050b0109c0334042705cd0109c016c042705b302594027e1262009f83398027e0c26009f827f8027e09f6009f829e8027e09e2009f81c58027e073a009f81058027e0136009e80f3c000403cf084b00f3c012403cf004500f3c24c403cf067300f3c00b403cf038b00f3c214c03cf08db00f3c141c03cf050b00f3c05a403cf00cd00f3c002c03cf080900f3c13e403cf04fd00f3c142403cf025900f3c143403cf022500f3c276c03cf047d00f3c108c03cf034100f3c079c042703130109c107c042703f50109c277c042703630109c078c042701f10109c01a4042709b90109c27cc042702410109c1ba4042702390109c0adc042700d90109c084c0487040d0121c06840487019f0121c1cec0487069302f34090607ea0241804680906011602418049809060e760241841d809060f5a024180118179a04730069011cc21cc047304b3011cc0f04047302a7011cc09140d45021382858084e0846021382838084e019a021380348084e1372021384f98084e07ea0213820f8084e079a021380008084e13b60213815a8084e144e0213806c8084e0fde021383f68084e082e021383e78084e09ae021384428084e0566021383bb8084e054e04b280f8c214c03e3050d00f8c142403e3039d00f8c120403e3046d00f8c082c03e3009b00f8c182c03e309bd00f8c183403e3049700f8c1284130901e383148078e0a1201e380f1807c603e2021680f3c000403cf084b00f3c012403cf093100f3c19cc03cf061300f3c13fc03cf04fb00f3c14f403cf04f100f3c214c03cf08db00f3c05a403cf002d00f3c002c03cf080900f3c13e403cf04fd00f3c09c403cf09db00f3c142c03cf0a0500f3c292c03cf005900f3c204c03cf093900f3c27dc1445005981c580166038a00598498801660ce6005983098016609fe0059827d801660a7a005982788016610a600598286801660a12005982408016608da005981058016611f60059806a801660f0a005983b780166120e00598255801660c160059823281b42008b05070022c142c008b01690022c0334008b002d0022c002c008b00010022c212c008b08090022c13e4008b00490022c1424008b02590022c1434008b02250022c11f4008b02b50022c214c008b01bd0022c011400b30a17002cc263400b3005900f3c067c03cf01a300f3c06d403cf01b300f3c069c03cf01a900f3c058403cf041f00f3c079c042700690109c0564042701e50109c169c042707cb0109c130c042702810109c105404270213011cc13fc04730533011cc13ec0473053d011cc13c4047304ed011cc204404730857011cc0084047305f7011cc138c047306e1011cc0a5c04730513011cc09ac047306d9011cc093c04730771011cc125c047304db011cc21540473025f011cc134c0d65021380d68084e0352021380cf8084e0a0e021382858084e019a021382118084e0c260213811d8084e0866021380c88084e0a1e021382688084e0b86021382db8084e0886079e80f3c141c03cf01dd00f3c20cc03cf01b100f3c13fc03cf04fb00f3c14f403cf04f100f3c204403cf081300f3c027c03cf020b004d40776131a01dd82848077606a601dd81ab8077608da01dd810580776137a01be80d8c142c0363050700d8c008403630a5500d8c20c410b9016184c680586142e01618283805860a16016180668058610a60161818a805861126016184678058605fa0161817c805860a1e0161827680586027e016182788058603ca016182d3805860f960161829e80586082e016182068058609f6016183178058609fe016182cd805860b6e0612802cc011400b30a17002cc002c00b301bd002cc141c00b3050b002cc05a400b300cd002cc00b400b30001002cc212c00b30809002cc13e400b304fd002cc012400b30423002cc0ad400b30651002cc143c00b3005900b0c062402c3016100d8c01a40363015900d8c16ec036307cd00d8c17740363041700d8c07940363007b00d8c024c0363074500d8c19a40363010503f740586008a01618016805860002016184258058600920161815a8058602c201b1827f806c609f601b1829e806c609e201b18408806c6102601b1804f806c60416009a80b0c141c02c3000100b0c012402c3084b00b0c00b402c3016900b0c002c02c301bd00b0c011402c3018900b0c107c02c30a1700b0c016402c3050b00b0c108c02c3065100b0c143c02c3098d00b0c033402c3050900b0c096402c3047d00b0c0ac402c3061300b0c041402c302a100b0c0584036301bf00d8c0d5c0363002100d8c06bc036301b100eec217403bb01e900eec20c403bb083500eec012c03bb010100eec167c03bb024f01ca406fe0a1a01bf8241806fe10a601bf8236806fe041601bf804d806fe03a201bf82eb806fe03f6049680b0c142c02c301bd00b0c108c02c3065100b0c143c02c3061300b0c041402c3016100dfc141c037f005b00dfc0a84037f01f300dfc0334037f035300dfc0084037f01af00dfc06c4037f085d00dfc049c037f0a0100dfc18ac037f0287011c406c6037a01b18283806c60a1601b18066806c6084601b18286806c614ba01b18419806c6018a01b18045819a20313050b00c4c108c0313065100c4c143c03130a1700c4c141c031300cd00c4c214c031308cf00c4c0bf4031301bf00c4c13b40313041700c4c13c40313053d00c4c13ec031304ff00c4c184c0313010500c4c04fc031307cb00c4c024c03c9013f850b804fe0602013f80e8807ba00b3050b002cc108c00b301bd002cc194400b3050f002cc202400b304f9002cc106400b301e7002cc16ec00b303f9002cc055c00b30159002cc07a400b304ff002cc148c00b304fb002cc14f400b304f1002cc03541025) (ReplayFast.packedGroup 3 0x24380808090e01fa024381378090e0c5e0243840d8090e1032024381338090e11f20243843b8090e09b6024382698090e0b9e05e08120c120c048302730120c0fdc048308d30120c1b540483062f0120c122c048302790120c1364048308770120c0404103502398284808e6064e0239819d808e6065a02398113808e608da02398105826f203cf050900f3c11f403cf094d00f3c257403cf013f017e401160a0e004582858011602d20045806680116005a00458005801160002004584258011610120045827c8011609fa004582cb8011604e2004580248011613b60045821180116056a0045842980116008a01e7846d8079e126201e783398079e0c2601e7827f8079e09f601e7829e8079e09e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x24384088090e11ea024381be8090e070a024382788090e03a20243829e8090e09f60243827f8090e10ba024384108090e0212024380948090e0482024385168090e145e) (ReplayFast.packedGroup 0 0x24384258090e03ba024384c68090e0a0e024382858090e019a024384298090e0a1a))))
def a13 : List (Nat × Nat) := [(34,0x7101f20f2057024812207d02e0100060020), (44,0xe203e41e40f006002b413209204881c0080028), (79,0x1c407e03e41e40f006002741240910380100058028), (159,0x7101f20f206002a413a0920488100058018), (176,0x38812e09603e41e40c0057027412409104001f40e204001800bc050018), (196,0x1c40be03e41e40f0060027412409104001f40e205c02000bc050018), (216,0x35887102c011e04001840b805401f008003e019), (223,0x3880f9079039815a0a904e824812202c), (238,0x7101f20f2060027412409102000b005001e), (241,0x7101ec0be05c02a413e087), (243,0x1c407c83c81b80c0049024409804001600a0038018), (248,0xe203e41e40f006002a412409104301c008002c), (265,0x1c409b04b80ce03801800bc054016), (284,0x7101f20f2060027012204c02000b005001c), (288,0xcbe55407c83c81b80d606682ec13a09204602000e206102f016007c02f010007c032015), (289,0x1c407f83e41e40dc054027412409104001c40c205a02a013008002f01600a0040019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1983a2800660cd60019805a80066033e001980aa8006610b20614800ac002c002b0045000ac0454002b0119000ac046c002b011d000ac048c002b029b000ac141c002b050b000ac05a4002b00cd000ac00b4002b0271000ac0004002b0049000ac0ac4002b01e7000ac01a4002b0159000ac022c002b0a17000ac092c002b041f000ac0954002b0021000ac00540033019f000cc068c003301b5000cc069c003301a9000cc209c003301e5000cc169c003306a7000cc1f2c00330415000cc103400330715000cc1b8c0033074b000cc053c00330131000cc1c9c0959001582838005600420015820f8005602b20015808a8005602320015808d80056023a00158091800560a1600158066800560002001584258005610120015827c8005609fa00158138800560a120015812c8005608fa00158211800560a1a00158466800560a1e001582818005604820015827f800560a460015827d800560a7a001582788005610220015800a8006600f60019803f800660306001980498006609860019852b800660a6600198118800660032001b84fc8006e0dc6001b83a58006e0dc2001b814b8006e025a001b82898006e04d6001b836c8006e0e6e001b825e8006e018e0632800cc141c0033050b000cc033400330827000cc00840033050d000cc0fc400330419000cc1cd4003300c7000cc1fc4003306eb000cc1fbc0033001b000cc1a040b6100158285800560846001580ac80056119a001582838005600420015820f8005600d200158066800560a1a001580f2800560d4e0015832280056082a001582068005604a2001583f780056003200158121800560e2a0015802d80056002a025b82ab8096e01a6025b81e9815e204a307f10128c012c0e8902418283809060042024183098090610ba024181208094604a2025b803d81d1204ab098d012ac141c04ab050b012ac033404ab0001012ac212c04ab0271012ac143404ab0a53012ac0d9404ab035f012ac13b404ab050f012ac074c04ab04f1012ac14f404ab04fb012ac13fc04ab0613012ac217404ab0821012ac094404ab007b012ac060c04ab0093012ac1d1404ab07cb012ac105404ab0419012ac09cc04ab0671012ac234c04ab08c5012ac122c04ab0989012ac040411bd02518128809560a1602558034809560a0e025580668095603ca0255812180956082a0255802d8095601a607448125c002c049701690125c0114049700010125c00b40497029b0125c048c0497011d0125c046c049701190125c0454049701e70125c022c0497098d0125c285c049701590125c212c049708530125c141c049708cf0125c0c34049702f90125c13b4049701d30125c13c40497053d0125c13ec049704ff0125c2174049708210125c00a4049702550125c0584049701a901254095610a6025584678095609da02558278809560a7a0255827d8095609fe025582868095609060255803f809560306025580768095609860255813c80956061e0255836a8095608d6025582458095609a60255813080956045606b48125c002c049701690125c0114049700010125c00b40497029b0125c048c0497011d0125c046c049701190125c0454049701e70125c022c0497098d0125c285c0497084b0125c0be4049705070125c214c049708cf0125c13b4049704f10125c14f4049704fb0125c13fc0497085d0125c00a40497050b0125c108c0497050d0125c0584049706450125c023c01d9008b808a8022e0232008b808e8022e0246008b80008022e1096008b840e8022e09e6008b82778022e0a16008b82118022e10a6008b82868022e0a0e008b84c78022e09f6008b827f8022e10ba008b81258022e1252008b80128022e04a2008b804580956064202558120809560e8a025580258095600f602558322803b204a3050b0128c141c04a3019f0128c069c04a307450128c105403c9008b84c78022e09f6008b827f8022e10ba008b83098022e0686008b82878022e0a0e008b82858022e019a008b80008022e048a008b83a28022e00f6008b8045809460f9602428122c263c048b04fb0122c13fc048b01590122c141c048b050b0122c0334048b08530122c1054048b04190122c0794048b06710122c1cd4048b01830122c024c048b02b30122c130c048b07cb0122c0cf4048b08c50122c091404a3029f0128c136c0eed024b808a8092e0232024b808e8092e0002024b84258092e131e024b827d8092e09fe024b842e8092e0686024b82878092e10a6024b84488092e0a0e024b82858092e019a024b82848092e04b2024b85028092e0642024b80148092e0252024b8125809460346025180d3809460df2025180f280946081a062e8125c0454049701190125c04740497098f0125c13ec049704ff0125c2174049705070125c00a4049701230125c142c049700cd0125c108c0497050d0125c092c04a307cb0128c023c04a300930128c191401d9024b808a8092e0232024b808e8092e131e024b827d8092e09fe024b842e8092e0a0e024b80148092e0c26024b80918092e0a12024b823e8092e0562024b82858092e0846024b82868092e0486024b803f8092e0306024b80768092e018e024b82d68092e0e6a024b82e18092e0b6e024b82578092e1182024b8080812da048704230121c169c0487085902db409060a1a0241828580906082a0241820c8090603ca0241803f80906034e0241807680906018e073480f3c141c03cf050b00f3c033403cf084b00f3c207403cf04f300f3c214c03cf050d00f3c079c048302390120c0774048300210120c090c0483020b0120c0dcc048305410120c204c048303970120c14e4048304f10120c074c048304e90120c14f4048304fb0120c13fc0483085d0120c2084048301090120c04a4048302410125c1d1404970a2d0125c012c049701010125c03f4049700ed0125c0e54049703990125c09e4049708770125c134c0497048b0125c09840497022b035a4090607e20241828f80902041705090105c11b40417020b0125c26f4037d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b82858006e0846001b815a8006e0bea001b84cc8006e054a001b80ab8006e0502001b834c8006e03aa03a6800cc142c00330507000cc033c00330061000cc107400330613000cc06f4003300a5000cc21740033082b000cc1fc40033016f000cc068c00330141008240056001600158000800561096001584048005609f20015827e800560b2e001580248005613b6001582858005608460015815a8005610a60015828380056005a001580b480056019a001580228005602460015808e8005602320015808a80056002a0019846d800661262001981a0800660ce60019850b80066131a0019804f800660fde001981898006606c6001981448006600d20019801480066083e001984fa8006613f2) (ReplayFast.packedGroup 2 0x370507000dc107400370807000dc14f4003704fb000dc13fc00370335000dc06f40037028d000dc142c00370423000dc0ad40037035b000dc033c0037002f000dc006c005b00190016c0644005b06890016c049c005b08470016c1d6c005b074d0016c12ec005b026f0016c0e9c005b02910016c07540add001b82868006e0902))))
def a14 : List (Nat × Nat) := [(10,0x3880f907902b812409103e8100060020), (12,0xeac6b10e201f40e206102e01680a8031014808003e01a), (13,0xeac1c4070030015c0ad04f027012207d03881840b804001880b8052020), (243,0x7101fe0f9079037012409104001c40c205a02a013008002f01600a004001c), (261,0x1c407c83c815a0a904e824812202c), (289,0x3ab1c0c2f812c04001f40e206601d80c005e02d), (290,0xe205f01fe0f9079030013e09c04001f40e206102d015008003001780b4038015), (296,0x6102b80f806e02000f8068032014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1778403805de0a7a0177827d805de09fe017780be805de03a2017680bec142c02fb050700bec033c02fb019f00bec068c02fb01b300bec20cc036101778403805de0a7a0177827d805de09fe01778309805de0a1601778283805de019e01778010805de075e01778287805de037a01778429805de020a01778150805de02d201778152805de0ae6017780bc805de03e603a680b7c002c02df01bd00b7c005402df000100b7c212c02df081d00b7c142c02df042300b7c09c402df05cd00b7c141c02df001b00b7c028c02df015900b7c026402df080700b7c150c02df037700b7c0cd402df053d00b7c13b402df019500b7c13ec02df07e100b7c13fc02df041f00b7c0fd402df013100b7c1f3402df045d00b7c068402df019d00b7c01d40db9013181fa804c60a1601318283804c60262016f80d0805be033e016f83c4805be0e8a085c8098c0fd40263050b0098c108c026302b50098c1434026305070098c1adc026305dd0098c031c0263085d0098c1b7c0263003f03a2404b60116012d82f28143a022305e50088c1a040c2500ff81e8803fe07b200ff81ea8179a011704470045c10cc011704290045c1124011704450045c0aac118900338218800ce08560033821a8217200370015000dc002c00370001000dc212c0037001b0019c04740067011b0019c0cd40067009d011c4006e0016001b80de8006e002a001b81468006e0002001b84258006e0a12001b812c8006e0a1a001b81128006e0a16001b82118006e056a001b84298006e0a0e001b800d800ce013a003380198022e011600ff84c7803fe064e00ff8196803fe047200ff827d803fe08da00ff804d803fe137a00ff80ab803fe01fe0111827f80446092e011184748044614660111812f8044603f60111842e80446114e0111845280446093e0111814e81aca011705070045c002c011700150045c006c011700330045c107c011700890045c02740117050b0045c0334011701bd0045c00040117084b0045c276c011704230045c0fd4011702330045c19440117008b0088c143c0223014f0088c184c022301050088c016c022300e10088c02dc022301390088c0444025b085d0096c1f34025b0175045a404460a16011180de80446084601118328804460a1e01118000804461096011180a7804460c2601118082804460542011182848044604b2011184ed8044608fa0111815a804460a1a011184dc804460bda011182ee80446017e0111814380446055a011181528044602ea01118088804b6047e012d8316804b61272012d814b804b6021e012d829e804b60d76012d81278206a0067009d0019c0a34006700010019c212c0067081d0019c13cc006704ef0019c14240067047d0019c214c0067050d0019c00cc025b03270096c0cb4025b09290096c11b4025b09010096c0714025b076b0096c1204025b07850096c1dbc025b09070096c129c025b060b0096c11940da100338044800ce013a00338283800ce0a1600338066800ce037a00338146800ce000200338425800ce08460033815a800ce0066012d813e804b6005e012d8096804c60262016f80ab805be0116016f82fa805be0342016f80d1805be0366016f83c5805be04e6016f8110805be0446016f827f805be09e2016f827d814f20263027d0098c0274026300010098c212c0263050b0098c053c026306130098c1a040263013100b7c068402df01a300b7c06cc02df078b00b7c178c041d01318000804c610960131804e804c6029e01318309804c60a1601318017804c6037a01318211804c6056a01318328804c60a1e01318082804c60542013180b7804c60262017780c8805de024e017782ee805de0eb6017780ba812ea02df01bd00b7c0a3402df000100b7c212c02df050b00b7c108c02df02b500b7c17d402df05e300b7c0a9402df017500b7c04e402df083900b7c05bc02ef016900bbc075402ef038500bbc1dac0765016f81be805be0ed6039480b4c214c02d3050d00b4c120402d3069b00b4c1a6402d301fb00b4c11cc092d014f84048053e09f2014f827f8053e0a46014f827d8053e0a7a014f82788053e01aa08128098c0224026305070098c142c026300cd0098c06f4026306130098c2174026301050098c20ac026301290098c1fc40263018b0098c016c026301770098c04ec026307930098c10f40e21012d8000804b61096012d8285804b60846012d8016804b6014a012d8045804b604da012d80d081b9a006701bd0019c00040067084b0019c09c4006705090019c0964006709db0019c11f40067050b0019c108c0067050d0019c0114006701570019c03fc0067008b0019c0684006701b50019c06cc006706f30019c18b4006707430019c0a8c006702970019c1aec006704790019c0ab4006700930019c13c40067053d0019c13ec006704ff0019c04b40067085d0019c00cc0263066f0098c1b9c026302870098c09b4026302110098c28140149012d8000804b61096012d8285804b60846012d81fe804b61212012d8399804b604da012d8052804b6140a02088052c07bc05f9009384298024e09da009385258233a011700ff0045c055c011701bd0045c1424011700010045c0964011709db0045c11f40117050b0045c108c011702b50045c1434011705bb0045c18dc011702ad0045c04e40117017d0045c18b4011706f30045c0a5c011702a3035d401160a120045823e8011610a60045801680116140a004581a98011606ae0045848080d7a005b03010016c0bf4005b01ef0016c07540619001b800a8006e051a001b80058006e0002001b84258006e04e2001b84ed8006e075e001b81c98006e066a001b82878006e005a001b81838006e140a001b800d80116033201948016c201c005b053d0016c13ec005b04ff0016c184c005b050d0016c0e4c005b04810016c0ebc005b050f0016c06f4005b02710016c214c005b050b0016c0fd4005b02150016c0414005b01f30016c0a84005b03a70016c15cc005b01d50016c1ed4005b06990016c11cc092d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b829e8016e09f6005b827f8016e02fa005b80de8016e0a16005b82118016e0a0e005b83288016e0a1e005b802d805ce0f9a01738086805ce1066017380ba805ce026e070e8044c204c0113020b04084016e0a0e005b80108016e083e005b80448016e0a16005b80668016e037a005b83098016e020a005b802d805ce0282017380bc805ce006e017380d782172028301bd00a0c142c0283017300a0c05d40283014100cac20d410b9018b850b8062e027e02fc80bbc06f402ef050b00bbc108c02ef050700bbc201c02ef030700bbc0d6c02ef053d00bbc008402ef00cf00bbc13ec02ef04ff00bbc05f402ef017700c5c0e4c0317015900c5c05e40317003700c5c1f34031701af042e405de037a) (ReplayFast.packedGroup 2 0x37000b000dc016c0037011d000dc005400370001000dc212c0037001b00b7c02640669005b80058016e037a005b800a8016e051a005b80008016e1096005b80b78016e142e005b84c68016e02ee005b804c8016e013a005b80ee8016e0316005b80448016e09e2))))
def a15 : List (Nat × Nat) := [(13,0x7101f20f2057027012409103e81c4080020), (22,0xe203e41e40c004c024812204c02000b0050018), (25,0xd62013), (34,0x1c407c83c81800b0049024409804001600a003c018), (45,0x7101f20f2057024812207d0388170080020), (68,0x5f80e203e41e409d0490244058028), (69,0xd62073), (73,0x5f80e203e41e40920140078030010), (82,0xe203e41e40c004c024812208c02000b0050018), (127,0xaa8023), (136,0xd62023), (150,0xeae6b1), (152,0x1ac438808003e81b00c205c02a008003a019), (160,0x6b10e201f40e206e036819c0c205c02a00f8070031013008003e016), (167,0xd601c407c83c81800910260100058028), (180,0x7101e40ec07302c015a08c), (190,0x6b10e205f410006102e008003e019), (197,0x7101f20f2060027412409102000b0050018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa780958029e003e00a7807d8029e0dee00a780268029e019600a7809d8029e0f8a00a782688029e096200a780c88029e020e07ee8041c142c0107002f0041c01a4010705070041c0334010704230041c0ad4010705090041c020c014f05f50053c1174014f07c90053c0ff4014f010b0053c01dc014f004d0053c1e5c014f09990053c038c014f00a7006cc18bc0dd5008382858020e005e008382838020e019a008382118020e0a12008384208020e01b2008383f78020e0cde008385008020e0826008380568020a01b307f1006cc041c01b3013b0388402360002008d802480236012a008d81c5802360a16008d8034802360682008d828380236019a008d8498802360ce6008d81e78023610a6008d846d802361012008d827c8023609fa008d81e6802360a1a008d828480236044a008d812c802360846008d8158802360626008d820f8023607ea008d84ef802361372008d81b18023613e6008d804680366056e00d983d78036601b2017383f7805ce0fda01738086805ce141e0173826b805ce0dc601738350805ce04ea0173810d817fa01b303f5006cc141c01b3041f006cc025401b3038b006cc142c01b300cd006cc202401b304f9006cc13f401b30597006cc108c01b305cd006cc143401b30745006cc283401b3003f006cc02d401b30247006cc1b7c01b309a5006cc031c01b3052f006cc23b401b3045b02954023607ea008d828380236083e008d8285802360846008d806c80236082e008d803b8023600ea008d82dd80236034206dc8037c000400df00490037c006c00df084b0037c0d0400df05070037c142c00df03ad0037c033400df09310037c19cc00df00150037c002c00df08090037c13e400df04fd0037c143400df05090037c089400df02590037c273400df047d0037c0e7400df008d0037c0c4c00df09df0037c0d8c00df006f00b9c0e2c02e701e300f8401be0002006f8024801be1096006f84e6801be1262006f8339801be0a0e006f8285801be019a006f81a0801be1012006f827c801be09fa006f8189801be13be006f81b1801be07ea006f820f801be0a1a006f8240801be10a6006f846d801be051a006f8284801be044a006f812c801be056a006f823e801be00a6006f8037805ce056e01738081805ce02de0173823b805ce094601738252805ce09ae01738350805ce04320173812f81f9a02df06bd00b7c1b5c02df029700b7c0edc02df000903724040e07ea010382838040e083e010382858040e0846010382848040e08fa010382e68040e0a1a0103801f8040e00c60103836f8040e018e010384768040e082e010381568040e0d7e0103836b8040e0546010381db8040e0012070c8037c141c00df00530037c000400df084b0037c0c4c00df041f0037c0d0400df050b0037c033400df09310037c19cc00df028d0037c202400df04f90037c13f400df09cd0037c108c00df02b50037c143400df006f0081c109c0207010d0081c0364020706750081c00fc0207019f031a401be139a006f8283801be083e006f8029801be0a16006f8066801be0002006f8425801be0682006f8070801be07ea006f8498801be0ce6006f8404801be09f2006f827e801be0b2e006f8284801be04b2006f8211801be056a006f823e801be0fde006f84dc801be0322006f841b801be0326006f8475801be00e2006f80378040e11c60103801f8040e00ca010380d08040e055a0103830a8040e0bba010381508040e054a010380b48040e039a010380e58040e0a2e010380028040e0e1a010383728040e05460103814b81aea011b00010046c0124011b001b0046c212c011b03410046c141c011b050b0046c0eb4011b00cd0046c24c4011b06730046c214c011b08db0046c0054011b028d0046c002c011b08090046c13e4011b04fd0046c1434011b05090046c0894011b02590046c2734011b04230046c2814011b00590046c0d8c011b02850046c1074011b00530046c00bc011b01030046c0adc011b016f0046c1f24011b09990046c0ff4011b008d00b9c032402e7040900b9c281c02e7062f00b9c134402e706f500b9c0acc02e702a70358405be0a12016f8000805be0eda016f8285805be005e016f8280805be0a0e016f8066805be0a1a016f8112805be04b2016f8292805be02e6016f83f7805be02de017780d181fc202e7050900b9c11f402e7042d00b9c0a6402e7053500b9c220c02e708d500b9c1ae402e706bd00b9c127402e7047900b9c1d9402e701c10482405be0a16016f8017805be0a0e016f8066805be0a1a016f8284805be044a016f8211805be0fde016f8294805be0fe2016f8130805be009a016f8047805be0d62016f836f805be0dce016f8153805be0832016f81fd805be04da016f8317805be13fa06f48081c142c0207002f0081c141c020700530081c1074020700cd0081c1434020705090081c0894020702b50081c020c0207045d0081c1f24020709990081c0ff40207067b0081c22140207004d0081c102402070a070081c0acc0207062f0081c1bdc020706f50081c0a74020702a703594020e0a16008380178020e0a0e008380668020e0846008384208020e00b6008383f78020e0322008383448020e0dee008383178020e0106010381fd8040e09a20103806481e2a00b705cd002dc141c00b70029002dc1fc400b700b9002dc04ec00b700b3002dc10fc0e21001b800a8006e0016001b80008006e037a001b802d8006e0536001b808d8006e023a001b808c8006e022a001b800d8040e01320103804e8079a0037050d000dc006c020704830081c263402070a170081c002c0207005b0081c0454020701190081c046c0207029b0081c06f4020700010081c212c0207050b0081c141c020708070081c0c1c0207035b0081c0e9c0207053d0081c040c02df00cf00b7c074c02df04fb00b7c09cc02df04ff00b7c234c02df06d500b7c217402df082100b7c09e402df010900b7c1fc402df012900b7c122c02df013b00b7c21dc02df071300b7c04040749) (ReplayFast.packedGroup 3 0x8d815a802361082008d8041802361402008d826480236050e008d80d1802360d36008d815281772010705070041c1fbc010701af0041c2954010703f70041c04ec0107062f0514401be0002006f8425801be0092006f800d801be1262006f8339801be0c26006f827f801be09f6006f829e801be09e2006f8283801be0a16006f81d6801be019a006f8429801be11b6006f800a801be051a006f8005801be1012006f827c801be09fa006f8286801be0a12006f8112801be133e006f84e6801be0846006f8138801be0562006f81a0801be00de008380348020e012a008381c58020e011a008385258020e0ed6008380178020e076e008380418029e056e00a783d78029e0eda00a782bd8029e0782))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x778211801de011a007781ce801de127200778500801de010600778419801de07f2007780b2801de033e0077803b81f32011b05070046c107c011b050d0046c120c011b050b0046c108c011b01d10046c0234014f08330053c0fe4014f01650053c067c014f02810053c1f34014f02a5034c402360a0e008d8010802360a16008d8066802360846) (ReplayFast.packedGroup 1 0x778283801de083e00778010801de0c260077827f801de09f60077829e801de0a16007781d6801de019a00778146801de10120077827c801de09fa))))
def a16 : List (Nat × Nat) := [(13,0x3880f907902b812409103e81c4080020), (45,0xe202000c205e02e015c07c038013008003e01a), (55,0x7101f20f2057027012409103e8170080020), (59,0x38115503880f0070030015c09e04e824410007d03801840b8040018808003e019), (65,0x1c08d5e5540e2038013c08003081700b4054017808003e019), (129,0x1c408c84001f20f607803000fa07002e0100062029013008003a019), (183,0x4602000f907b03d01e00c005c01c00800380148080032014)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd828480036044a000d8285800360846000d828380036001a0077839d801de007e0077809c801de02ce007783a2801de082e007783a0801de0e3a0077842e801de056600778086801de144a007782fc801de01fa0077814e801de10320077812b81aca00df08090037c13e400df04fd0037c165c00df050b0037c108c00df08530037c143400df05070037c246400df02e70037c0f1400df03790037c14dc00df03890037c0c4400df033f0037c13fc00df050f0037c108400df03f50037c13ec00df053d0037c13c400df04ed0037c14e400df04e90037c147c00df039b0037c056400df001f0037c1b7c00df06dd0037c1cec00df00c30037c004400df05e70037c008c1355001f82038007e0146001f82858007e0846001f82e68007e0a0e001f80328007e00fa001f82a28007e0fae001f832f8007e08b605b6800dc143400370509000dc089400370853000dc26a4003701f9000dc080c003709a7000dc180c003704730311400560d1600158343800560d1a0015816b8005605a20015814e8005603da0015826381312001700010005c212c001708090005c13e4001704fd0005c165c001709cd0005c142c001704230005c0ad4001702710005c1434001705090005c141c001700490005c002c002b0015000dc0a340037001b000fc24c4003f03ad000fc19cc003f00cd000fc184c003f04ff000fc13ec003f053d000fc13c4003f04ed000fc01bc003f029b000fc046c003f011d000fc048c003f0119000fc0454003f03bb000fc0d04003f07ef000fc1fac003f0971000fc074c003f0975000fc120c003f0a53000fc00a4003f0313000fc107c003f0077000fc01a4003f0095000fc0e2c003f0085000fc280c003f0a2f000fc0944003f0a2d000fc02d4003f019f000fc09bc003f001f0043c021c011b02790046c031c011b02910046c0554011b07d10046c1aa4011b03c10046c1b54011b08d70046c1854011b01c30046c071c011b04750046c11ac011b079d0046c26f4011b04d30046c0a3c011b04df011740216000200858024802161262008583398021610120085827c8021609fa008583f780216062600858084802160a0e0085820f80216025200858014802160a1a00858241802160fd60085828580216019a008584298021611b6008582cb8021608460085820a802160832008581398021607ee0085836a8021611a6008583178021604f200858245802160d1e0085850f802160b220085843b802160172008580d180216076e008580aa802160c96008582b38021601ce0085846b802160f220614803bc012400ef084b003bc0d0400ef0975003bc0c4c00ef0109003bc09c400ef0931003bc19cc00ef0613003bc13fc00ef04fb003bc14f400ef04f1003bc13b400ef0a53003bc04a400ef0507003bc00a400ef050d003bc120c00ef01d3003bc25c400ef050b003bc033400ef0853003bc236c00ef0509003bc089400ef0259003bc0e7400ef009f003bc1d6400ef0253003bc01dc010b0a2f0042c0944010b001f0042c09e4010b03c10042c1b54010b04db0042c11d4010b046b0042c23f4010b04d30042c08640d6500778189801de04e6007781fb801de11a600778317801de0916007782c8801de10ee0077800480eda00df00010037c212c00df00490037c006c00df09310037c19cc00df06130037c13fc00df04fb0037c14f400df04f10037c13b400df08530037c236c00df03ad0037c005400df028d0037c002c00df08090037c13e400df04fd0037c143400df05090037c089400df099f0037c273400df02710037c0ac400df050b0037c141c00df006f003bc285c00ef098d003bc294c00ef0313003bc008400ef041f003bc01dc010b02b70042c0234010b00950042c0e2c010b07af0042c0214011f02930047c20cc011f03f90047c0594011f057b0047c012c011f040d0047c0f04011f062f0047c04ac0d1d00858158802160a12008583d7802160a160085828380216019a008580108021600d20085850080216083e0085833980216079e00858146802160b2e0085812c8021608fa00858420802160fde00858047802161406008585178021614220085802580216016a008580428029e048e00a780aa8029e141600a782978029e08b6052a8047c0424011f050b0047c01a4011f05070047c107c011f00210047c0334011f050d0047c1424011f02250047c108c011f06290047c1054011f04190047c0fdc011f062f0047c1a3c011f05910047c01fc011f008f0053c02e4014f013b0053c068c014f026b0053c0554014f04b10053c235c014f02910053c284c014f07070053c0acc014f026d0053c1a84014f06b10053c1aa4014f07630053c0a9c014f02170053c0a0c0de9008d8283802360002008d8024802361096008d850b802360626008d820f8023604e2008d8498802360ce6008d83098023609fe008d827d802360a7a008d82788023609da008d8529802360042008d8286802360906008d84c6802360a16008d80668023610a6008d846d802361012008d827c8023609fa008d828480236044a008d812c80236139a008d815a80236073a008d804f8023603a2008d802980236011a00a784198029e07f200a780b28029e009600a784ff8029e050200a783178029e0bae00a783478029e043200a7814e81a82011b05070046c0c4c011b041f0046c0084011b050b0046c0334011b08090046c13e4011b04fd0046c1424011b02590046c11f4011b08410046c0234014f07ef0053c2804014f04c90053c0a1c014f004b0053c068c014f05d70053c27f4014f04770053c106402dd008d82838023600a6008d828580236019a008d82848023604b2008d808480236011a00a785178029e13fe062e8046c141c011b00530046c0084011b050b0046c0334011b050d0046c1424011b02250046c108c011b04190046c0fdc011b062f0046c1a3c011b05910046c023c011b00cb0046c068c011b00030046c27f4011b05e70046c1bd4011b00350046c0a9c011b04d10046c0acc0d61) (ReplayFast.packedGroup 3 0xd828f8003609fe000d810a80036001a0077803b802160f9a008580ba8289200ef050b003bc06f400ef0001003bc212c00ef050d003bc142400ef0225003bc005400ef000b003bc006c00ef039f003bc143c00ef0813003bc13c400ef053d003bc13ec00ef04ff003bc184c00ef09cd003bc09c400ef032d003bc0fd400ef0215003bc041400ef02a1003bc07cc00ef0397003bc26d400ef037d003bc108400ef0259003bc11f400ef0853003bc141c00ef0131003bc05d400ef08e5003bc02dc00ef085d003bc04e400ef00bf003bc1c3c00ef04bb003bc206400ef0297003bc043c00ef029d003bc08c400ef01df003bc237400ef06d901ca4003609fe000d83098003607ea000d80de800360a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8425800360a1a000d828480036044a000d800a800360016000d84da800360036000d803780036037a000d840e8003609e6000d812c800360a16000d82118003604e2000d842980036065a000d84098003606fa000d81b980036073e000d816f800360a82000d81808003609e2000d8287800360a72000d81fa800360a7a000d82748003609f6) (ReplayFast.packedGroup 0 0xd84e6800360002))))
def a17 : List (Nat × Nat) := [(5,0x1c407c83c815c09204881f4080020), (6,0xe203e41e409c04c02440fa07102e0100058020), (10,0xe2030017c09304881f4080020), (13,0x7101fe0f205782b4124091), (15,0xeac7030e204740fa07101c00b4052014), (55,0x7101e40e006002b015009c04c02480fa0710300170080020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8580ac802160a1600858211802160a1a0085828380216020a0085835b802160fae008580628021601020708803ec101c00fb0507003ec107c00fb050b003ec108c00fb0419003ec0fdc00fb05bb003ec069400fb01a7003ec272c00fb0709003ec01ac0bcd007780ac801de037a00778285801de084600778429801de0a0e0077818a801de05fa00778449801de119e0077817c801de0a1e00778051801de080e00778276801de09e20077829e801de09f60077827f801de0c2600778058801de00de0077822d801de08ba0077803a801de034a007780d3801de0fae0077832f816da00eb050b003ac141c00eb00cf003ac108c00eb02b5003ac143400eb05dd003ac1adc00eb085d003ac031c0fe1006f8203801be0146006f8283801be083a006f80ac801be0a16006f8211801be0a1a006f82dd801be0ce2006f80d2801be034e006f83eb801be0e12006f837f801be0b6e006f8062801be00d6006f82c0801be127e08288011c06f40047050d0011c1424004702250011c00540047098d0011c006c0047081d0011c13cc0047050b0011c108c004708530011c141c004708130011c0df4004703730011c0e7c004702df0011c1504004703010011c0d5c004704f10011c10840047050f0011c25f4004705390011c14f4004704e90011c13ec0047051f0011c13fc004706130011c05f4004701050011c015c004700230037c01d400df01af0037c01bc00ef0037003bc1f3410b9006f8285801be0a0e006f8067801be037a006f80ba801be00de00778458801de026e0832803ac142c00eb0507003ac033c00eb01bd003ac0fe400eb01790037c05ac0281002382858008e037a0023827f8008e0c26002380be8008e020a002382838008e019e002381458008e0a1a002382848008e044a002382118008e0152002380788008e035e0023801a8008e0286002383eb8008e082e002380b18008e0e3a0023842e8008e0566002384198008e0096002383a78008e09960023814e8008e10320023812b81aca003f0809000fc13e4003f04fd000fc165c003f050b000fc108c003f0853000fc1734003f0507000fc2464003f02e7000fc0f14003f0379000fc14dc003f0389000fc0c44003f039b000fc0d84003f04ff000fc143c003f0421000fc028c003f0407000fc0564003f00cf000fc0084003f04fb000fc14f4003f04f1000fc13b4003f0539000fc13a4003f051f000fc007c004709130011c0014004700030011c179c0047006b0011c00d4004707090011c16a40047007b0011c01fc0047054f0011c0644004705f70011c1d3c0047045d0011c10ec1115001f82858007e0a0e001f80678007e02b2001f82038007e0146001f82108007e0846001f820c8007e07ee001f800f8008e056e00238011801be0e36006f83ff801be034a006f84e58179a0047050b0011c141c004700cf0011c1434004705090011c0894004702b30011c0314004700c70011c1a84004707090011c0a740047007f03a74007e0a16001f82838007e019e001f80ac8007e080e001f80518007e0842001f82118007e0162001f80468007e0b76001f80d28007e034e09d48006c0004001b050d0006c1424001b02250006c212c001b00150006c002c001b001b0006c26d4001b09cd0006c142c001b04230006c01bc001b01bd0006c0034003f0159000fc01dc003f001f0011c028c004703270011c2044004703f50011c13c40047053d0011c13ec004704ff0011c04c40047045d0011c1f34004700910011c068400470075036e4007e0a0e001f820f8007e02b2001f80de8007e1012001f827c8007e09fa001f82858007e0846001f84298007e0b9a001f80428007e0046001f84488007e11ea001f82038007e01be001f80ce8007e0a1e001f822e8007e0262001f827f8007e09f6001f829e8007e09e2001f82768007e003e007d8438801f60a3e007d8274801f60a72007d83c0801f600fa0087803d8021e106e008783a281fba003f050b000fc108c003f0853000fc1a04003f001f0043c14e4010f06df0043c13a4010f03f3028f4008e0a0e0023820f8008e02b2002380de8008e0a16002382118008e010e002381938008e1022002382788008e0a7a0023827d8008e09fe002380988008e08ba002380868008e141e002383e68008e0122002383f28008e0342002382068008e0046008f839d8179a010f00ff0043c22fc010f05070043c107c010f01590043c06f4010f050b0043c108c010f02b50043c1734010f04070043c037c010f019d0043c143c010f045b0043c1174010f008f0043c184c010f04ff0043c13ec010f098f0043c021c013f003f004fc0194013f007d004fc0684013f0745004fc1f5c013f0859004fc17740ac5008f82e68023e0a16008f82118023e037a008f80ac8023e0a0e008f820f8023e080e008f80ce8023e08ba008f822d8023e01be008f815a8023e02ce008f80438023e131e008f827d8023e09fe008f80468023e0e8a008f842e8023e0bba008f80d28023e034e008f83eb8023e0cbe05b68046c142c011b05070046c018c011b019f0046c1f5c02090087807f8021e0a0e0087820f8021e0a1a008782858021e106e0087836f8021e0dba0087839d8021e0186008780088021e0bde09aa8042c141c010b041f0042c142c010b04230042c214c010b04150042c1064010b03f70042c0fd4010b05bb0042c2244010b03270042c0694010b01a70042c272c010b07090042c01ac0bcd007780ac801de0a1600778211801de10a600778286801de062a0077817e801de05ea00778449801de119e00778287801de014600778203801de09da00778278801de0a7a0077827d801de09fe00778309801de02ce0077803b8021608320085836f80216018e00858061802160d6e008580d381c2200ef00a3003bc101c00ef0167003bc141c00ef041d003bc056400ef050b003bc108c00ef050d003bc16ec00ef0671003bc069400ef01a7003bc1f5c00ef0709003bc16dc00ef00c3003bc031400ef0581003bc01541279) (ReplayFast.packedGroup 3 0x8f82e68023e0d02008f80478027e033a009f806f8027e08b6009f828780212011f05070047c0084011f050b0047c033c011f08530047c0fc4011f01790047c147c011f04ff0047c13a4011f04fb0047c14e4011f053d0047c13c409d9008782038021e0a0e0087820f8021e02b2008780de8021e10120087827c8021e09fa008782858021e0846008782e68021e00fa008780ce8021e01be0087822d8021e0a1e008780428021e0c260087827f8021e09f60087829e8021e09e2008782768021e14a6008780678021e13da008784fc8021e000a008780018021e0e12008780358179a010b04070042c142c010b04230042c141c010b00850043c0694010f01a70043c1f5c010f065f02db40216080e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8090043c13e4010f04fd0043c142c010f04230043c214c010f05070043c021c011f088f0047c033c011f008f004fc184c013f0871004fc13fc013f051f004fc13ec013f04e9004fc14f4013f04f1004fc13b4013f0539004fc1e04013f01a7004fc27e4013f041902dd4023e080e008f82838023e083e008f80ac8023e037a008f82858023e0846) (ReplayFast.packedGroup 0 0x10f01590043c06f4010f))))
def a18 : List (Nat × Nat) := [(6,0x7101f20f204e026012207d0388170080020), (15,0x1c407f83d81e40e006002b015009e04c02480fa0710300170080020), (17,0x1c407f83d81e40c005782a013a09804881f40e206102e0100058020), (55,0x3ab1c0caa81c405402000fa074038817005a029), (58,0x35887102f811e04001f40d806102e015004001f), (59,0x7101e40c0054027813009203e81c40c205c02000b4040018), (62,0x155038808003e81b00b803001680a4032015), (66,0x1d58e061c404001f40e206402e00c005a029), (67,0x3880f2070030013c09d04901f40e206102e010006002d0148080032010), (70,0x1d58e061c408c82000fa07102e00c0052024)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21004fc142c013f00cf004fc101c013f00a3004fc1074013f0159004fc0454013f0119004fc108c013f008f004fc1fbc013f0915004fc000c013f0035004fc01dc013f019700974023e0a16008f82838023e019e008f80de8023e0846008f82868023e0e8a008f81288023e00f6008f80cf8191200c7001f0031c101c00c700a30031c143400c700610031c120c00c705090031c000400c702250031c212c00c700150031c263400c701590031c003400c709cd0031c096400c7000b0031c26d400c700050031c045400c701190031c046c00c701bd0031c0a6c00c7001b0031c0a2c00c700490031c142c00c704230031c0ad400c702710031c11f400c708530031c18a400c705070031c224c00c708cf0031c0be400c7030d0031c13b400c700cf0031c074c00c704f10031c14f400c704fb0031c13fc00c7085d0031c208400c700290031c04a400c709730031c018c011f04790047c11ac011f04690047c07ac011f048b0047c1304011f02610047c0874011f02870047c07fc011f01fd0047c1c24011f04a70047c01fc011f02690047c07d4011f00ed0047c1be4011f02170047c00d4011f045f0047c179c011f00870047c001c011f030b0047c08d4011f06a90047c0804011f06b30047c1254011f06c10047c1b0c011f049b034a4021e0a0e008780408021e0fae0087809e8021e083a008782848021e08fa008783818021e0e02008781518021e0296008780578021e0d760087814b8021e0e26008783d08021e01fa008783638021e01ca07288031c04a400c7050b0031c141c00c700cf0031c143400c704830031c234c00c706d50031c122c00c702790031c21dc00c707f10031c0c2c00c7013b0031c040400c70107038940186003e006180ac80186001a006184e6801860002006182848018604b200618425801860a1a0061811280186002a0061800580186136a0061800280186022a0061808c80186023a0061808d8018605360061828580186084600618429801860a0e006184c7801861122006181938018605ea0061827d801860146006182038018609fe006183098018610ba006180128018600c20063848a8018e0e8a006380018018e00f60063803581c2200c300010030c212c00c3098f0030c13ec00c304ff0030c143400c305090030c089400c300150030c002c00c309b50030c0c9c00c304070030c028c00c303430030c143c00c308530030c224400c301590030c06f400c3028b0030c142c00c304230030c106400c300a90030c19c400c303210030c018400c707090031c031400c700c1001b401861096006184c78018609f60061827f8018610ba0061808480186136a0061819380186067600618429801860a0e0061803d80186030600618040801860d0a006183eb8018613020061813580186118a0061819c80186053e006180a480186046a00618311801860e8e006184c58018601de033c800fc0034003f09cd000fc0004003f0509000fc0964003f084b000fc1434003f0225000fc0054003f000b000fc26d4003f0005000fc0454003f0119000fc0474003f011b000fc06f4003f029b000fc006c003f081d000fc13cc003f0271000fc214c003f0507000fc0cb4003f0813000fc0df4003f0373000fc0e7c003f02df000fc1504003f0301000fc0e5c003f098d000fc294c003f097d000fc13c4003f050f000fc14e4003f01d3000fc14f4003f04e9000fc13ec003f051f000fc13fc003f085d000fc2084003f001f0030c0a3400c300610031c008c00c702730031c11ac00c704690031c28b400c704c10031c0a4400c701010031c03f400c706a90031c0e5400c708190031c134c1289002380948008e0212002382858008e0a0e002380678008e0a1a002382418008e11a60023836a8008e09160023813c8008e10ee002383f88008e1036002380758008e0012002380808008e0ace072c800fc13fc003f085d000fc184c003f050b000fc141c003f00cf000fc1084003f050d000fc120c003f01bd000fc0a2c003f00a9000fc0944003f0745000fc28b4003f0279000fc031c003f00c3000fc00d4003f0063000fc0a44003f00fd000fc1b54003f00f7000fc000c003f07d7000fc20a4003f0703000fc2064003f046b000fc02f4003f08c5000fc05b4003f04d3000fc2134003f028f03ce40016053600058286800160a120005811280016002a0005800d8001610120005827c8001609fa000582cb800160a16000582118001604e200058429800160a0e0005848c8001605ce000581e28001606f20005829b800160712000581888001607360005827f800160a1e00058210800160146000582038001602b20005827d800160a7a000582788001609da0005829c8001609d20005828f80016003e0005819f800160906000585298001612fa000580678001600460005803b800160006000584898001604e6000581fb800161362000584db800160bce0005815b8001603b2000584e5800160daa000580338001604f20005810d800160e9e0005814e81a82000700050001c000c0bcd00778035801de006a05a8801bc101c006f050b001bc108c006f0507001bc1064006f09b1001bc1ffc0e3d002382858008e0a0e002380678008e0a1a002382848008e044a002381598008e018a002380638008e0e120023803f8008e0e9e002382658008e053a002381df8008e04ae06b2800fc0564003f0421000fc142c003f0423000fc1434003f0507000fc045c003f011f000fc222c003f0025000fc26ac003f00c3000fc01ac135d000d8000800360a1a000d828480036044a000d842580036002a000d8005800360036000d84da8003604b2000d84e68003604e2000d80068007e131a001f800f8008e037a00238011800de02b20037803b800de006e008780518021a006f081d001bc13cc006f050b001bc108c006f0507001bc2044006f036f001bc14fc006f0353001bc13c4006f097d001bc033c006f053d001bc13ec006f04ff001bc05f4006f00370047c05e4011f07cd0047c06bc10b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x25804f8009614a6002581af8009609da002580e98009609e20025829e8009609f60025827f800960c260025842e80096104200258012801ee04e6007b8469801ee0916007b84c4801ee0296007b8004801ee0202007b8342801ee02f604ac8012c141c004b0025003dc101c00f7050b003dc108c00f70915003dc1d1400f70003003dc01ec014f006b03844027e080e009f80518027e02b2009f80de8027e0516009f827e8027e0a1a009f82848027e044a009f82858027e0846009f82838027e019e009f80108027e013e00a7801b8029e08b200a781598029e018a00a780638029e0a1e00a783848029e015200a7803f8029e0e9e00a782658029e053a00a782998029e04ae06b2804fc141c013f) (ReplayFast.packedGroup 2 0x3dc173400f70507003dc015c00f70145003dc1f5c00f7058d003dc060400f70451037840096014600258286800960a120025800080096044a0025842580096002a002584c68009602b20025808a8009602320025808d80096037a002580058009610120025827c8009604b200258138800960a0e))))
def a19 : List (Nat × Nat) := [(1,0x5540148064014009), (2,0xe203fc1ec0f2070030015e0a804c02440fa0710300174080020), (6,0x3880f9079026012207d0388170080020), (15,0x3880f9079026012207d0388100058020), (17,0xcbe1c407c83c81b80d6066827813a09804a024811808003881a00c2057014808003e019), (18,0x15503880f9079027412207d03881840ba04001680a4040019), (27,0x2aa071010007d03d01b007c03001680a4032015), (48,0x3880f9079027013009103e81c4080020), (49,0x7101f20f204c02440fa07102000a4040018), (59,0x7a03600f8076030016809003e00b), (61,0x71015008003881b00ce03e01800a4048016), (67,0x1c409683e41ec0f404001c40c205e02b80c005c029012008002c0100078028010006), (71,0x7100fa071030815c06002d010007c032014)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59f000fc0edc003f0249000fc188c003f0497000fc07fc0c05000f82858003e0846000f82868003e007e000f80cf8003e0dbe000f836e8003e018e000f803c81ada001309cd0004c00040013084b0004c1434001305090004c0894001300150004c01240013000b0004c006c001300050004c26d40013038b0004c0c4c0013000d0004c0a34001309310004c19cc001308530004c236c001303c30004c0e74001308090004c13e4001304fd0004c165c001302590004c142c001305070004c033c001300210004c277c001303410004c007c001304190004c09cc001303f90004c210400130a090004c2804001307ef0004c1fac001301090004c0024001f00250007c2954001f04b10007c0adc001f02910007c003c006b08d7001ac015c006b09a5001ac02e41415000f82858003e0a0e000f80678003e04fa000f82038003e0786000f82868003e0a12000f81128003e0846000f801a8003e0fe2000f80258003e00fe000f80658003e0d0a000f83838003e09a2000f81358003e0006000f81368003e001e005f81598017e0d52005f81dd8017e0d42005f80ef8017e11a60564801ac142c006b0423001ac1434006b0507001ac031c006b0035002fc284c00bf0003002fc067c0d0900258339800960a160025828380096019e0025801080096141200258500800960fde0025809b800960276002583428009600be0a0a8004c00040013084b0004c2024001304f90004c13f40013050d0004c1424001302250004c0054001300490004c0014001309310004c19cc001303130004c27340013000b0004c006c0013039d0004c26d40013038b0004c00340013001f0004c0fe40013050b0004c0f0c001305070004c033c001300210004c1064001308410004c282400130a010004c1fac001307ef0004c09cc001309df0004c0d04001304830004c0a6c0013011b0004c0eec001301d30004c234c001306d50004c122c001302790004c21dc001307f10004c0edc0013004b0004c00240d09001f84258007e0786001f81898007e1012001f827c8007e09fa001f82858007e0a0e001f80678007e13be001f81a08007e051a001f82038007e083a001f82848007e04b2001f82118007e08fa001f82e68007e02ca001f84208007e003e0025801280186056e00618031801861406006180308027e033605488031c141c00c700210031c142c00c700cf0031c107400c705090031c11f400c70a010031c132400c70a090031c012c00c702ad00b7401860a160061828380186019e006184fc801860a1a00618241801860a120061823e801860b9a006183f7801861406006183f58018604a2006182a48018604f20061806180186055a00618383801860dae0061835e8018604da0061835780186091a0061824781b52004b05070012c0084004b050b0012c033c004b04230012c0ad4004b01af0012c1fbc004b0a010012c1324004b00730012c068c0bb9001f82868007e0906001f82858007e0a0e001f80678007e04fa001f84048007e09f2001f827e8007e0a12001f81128007e0c52001f814d8007e0236001f80918007e022a001f81dd8007e0fde001f83f58007e03a6001f85178007e145a001f81288007e04de001f81488007e04f2001f83548007e0ad2001f836a8007e08d6001f830c8007e04c2001f810e8007e03fa001f82558007e03ea001f822f8085a001b09310006c19cc001b06130006c13fc001b04fb0006c14f4001b04f10006c13b4001b039d0006c101c001b08530006c236c001b037b0006c0f0c001b08090006c13e4001b04fd0006c142c001b04230006c09c4001b05070006c278c001b03410006c2634001b0a530006c25f4001b00cf0006c27ac001b09f90006c27bc001b09e90006c000c001b09f104e9400160a1a00058284800160002000581128001610960005800a800160016000584da80016103a000582798001604b2000584e680016001a0005814d80016000a001f80de8007e0236001f808c8007e022a001f800f8009600c2002584c6800960906002580128018e1022006381b78018e0a7e0063817e8018e06a6006381c28018e09e2006384be8018e03a60063829e8018e09f60063827f8018e10ba006384108018e0212006380948018e00c6009f81468027e013e00a781398029e11a600a7836a8029e091600a7813c8029e10ee00a780768029e070600a7809d8029e02020712804fc13ec013f01d3004fc2634013f0853004fc141c013f0a2f004fc28b4013f026f004fc0a44013f0101004fc03f4013f06a9004fc206c013f0819004fc21dc013f04d304a24018e0a1a006382418018e02b2006382858018e0846006380478018e082a0063820c8018e04e60063836a8018e04f2006380898018e01da0063839a8018e00fe0063806281c22004b050d0012c0184004b04830012c1424004b00010012c0894004b084b0012c0054004b098d0012c007c004b01590012c0034004b09cd0012c0964004b000b0012c26d4004b00050012c0454004b01190012c046c004b01bd0012c0a6c004b08090012c13e4004b04fd0012c142c004b04230012c214c004b05070012c1074004b00a30012c101c004b00630012c0094013f088f004fc227c013f00cf004fc0084013f01d3004fc01ec013f009f0053c0fc4014f04190053c09cc014f051f0053c19c4014f08d30053c1b54014f04e90053c202c014f02790053c029c015f04ff0057c13ec015f053d0057c13c4015f04ed0057c14e4015f06810057c1e04015f08410057c01fc0e9d00a782838029e083a00a784298029e022200a784628029e0a4e00a780a18029e105200a7843b8029e001208d8804fc142c013f0507004fc033c013f0159004fc0454013f0119004fc2024013f04f9004fc13f4013f0423004fc214c013f008f004fc1fbc013f085d004fc1a04013f04ff004fc13ec013f053d004fc13c4013f04ed004fc14e4013f04e9004fc147c013f03f3004fc10dc013f012f004fc143c013f045b004fc065c013f05b7004fc01b40b51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5828480016044a0005842580016002a00058005800160036000584da800160092000584048001609f20005827e80016139a00058285800160846000581388001610a6000582e6800160a0e0005800280026073a000981e18002612620009846d80026071600098189800260ce60009820e80026080e000983098002609fe0009827d800260a7a000982788002609da00098006800260012000f81b18003e14a6000f80ed8003e0682000f808e8003e07ea000f800780046084e0011822e80046141e001183fc800460a8a0011839d8000a001f03130007c0d04001f03f50007c0474001f04070007c141c001f041d0007c24c4001f06730007c2024001f04f90007c13f4001f05090007c0004001f02590007c142c001f04230007c11f4001f05cd0007c003c002302b70008c0044003f016f000fc1d14003f02ad000fc1fbc003f0545041b40046056e001181fa80046080e0011828380046083a00118285800460846001182e680046007e001184888004602060011839d800460022001f802a8179a001f03130007c0d04001f03f50007c0474001f028d0007c24c4001f06730007c2024001f04f90007c13f4001f05970007c1434001f05090007c0004001f02250007c0964001f050b0007c108c001f02b50007c11f4001f02b10007c214c001f05070007c0244001f000f000fc1d14003f07ef000fc20dc003f01a1000fc1774003f08d7000fc01cc003f02a1000fc26e4003f00ab000fc1d2c003f) (ReplayFast.packedGroup 0 0x58000800160a1a))))
def a20 : List (Nat × Nat) := [(2,0xe203e41e409804881f4080020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7302ee400660a160019801780066023a0019828380066019e0019820e800660fe20019802d80066001e0019802b8235a002306730008c141c0023041d0008c101c002309990008c21040023050b0008c00bc0023011d0008c033c002305970008c1424002300010008c09640023047d0008c279c0023026b0008c0044003307ef000cc0a6400330689000cc20c400330883000cc09d4003300ad000cc2854003306a5000cc1dfc00330479000cc0194003306bb000cc0a8c0e150011828580046005e0011808e800460a0e0011806780046083a001183f88004600b600118026800460efe09e48003c1434000f05090003c0004000f02250003c212c000f00150003c0014000f0a170003c2814000f000b0003c006c000f09b50003c2074000f04f30003c142c000f04230003c0ad4000f08530003c141c000f01bd0003c001c002303270008c2044002308f50008c2004002303530008c04740023002f0008c13c4002301590008c033c0023053d0008c17d4002304fb0008c13fc0023000f0008c1fc4002300ed0008c01d40023085d0008c009c002301a10008c06b4002301910008c24f409a1000f82118003e009a000f80d18003e0f16000f820c816ea000f01bd0003c1434000f05090003c0004000f02250003c212c000f00150003c0014000f0a170003c2814000f000b0003c006c000f09b50003c214c000f00070007c0d5c001f03650007c0c84001f034f0007c223c001f06050007c028c001f050f0007c0474001f04ed0007c13c4001f053d0007c13ec001f04ff0007c184c001f006f0007c116c0109000780de8001e0a1a000782848001e0002000781128001e10960007800a8001e000a0007850b8001e00160007800d8001e136a000781458001e04b2000782858001e08460007815a8001e04e20007823e8001e10a6000780038003e065a000f84098003e073e000f808e8003e005e000f82788003e0a1e000f829e8003e09f6000f827f8003e001e001181468004600220019800c8007e0f92001f82fa8007e0cf6001f809c8007e02ea001f81598007e0e1e001f825d8007e1072001f814b8007e053a001f81ca8007e0d66001f836c8188a0023050b0008c0cb40023002f0008c0474002305070008c033c002301bd0008c1434002305090008c0004002302250008c0964002304230008c0ad40023047d0008c214c002306290008c0a64002301910008c1a24002301270008c20c4002308830008c1d6c002307110008c12ec002302750008c02fc002300e90008c085c002303990008c0e54002301f70008c240c002306d90008c07fc092d000f84098003e09e2000f829e8003e09f6000f827f8003e0c26000f816f8003e0a1a000f82848003e044a000f800a8003e06e6000f84298003e103a000f82798003e0a82000f829c8003e09d2000f828f8003e0a16000f81968003e005e000f808e8003e0a0e000f80678003e037a000f82118003e0c52000f805d8003e0f16000f80268003e0272000f80d08003e02ce000f83f88003e0502000f820b8003e0812000f82dd8003e0b16000f84a48003e02ae000f842e8003e0566000f81cb8003e001e0011813a80046004e0011810b8004603ea0011827380046039e001182cc80046103600118080820e2001f002f0007c20b4001f04cb0007c0a74001f03990007c095c0d65000782858001e0a0e000780678001e037a000782118001e10a6000782868001e02b2000780518001e080e000780038003e07e2000f820c8003e0ce2000f80068003e001e001182dd800460342001180d980046034e001183c0800460e120011837f800460186001180358004607be001183f880046003e00118008800860852002183e4800860a1e002184c78008611220021827d8008600de00218309813fa003f050b000fc141c003f00cf000fc06f4003f0163000fc211c003f00bf000fc009c0b6900118285800460a1a00118203800460846001180ac800460146001182dd80046034e00118384800460186001183c0800460356001180d0800460a0e0011806780046083a001184048004609f20011827e8004610a6001182e6800460fde0011842e8004609fe0011827d800460a7a001184c78004609e200118276800460a7200118274800460a3e0011803780046127a001182878004600aa001180138004608ae00b28007c101c001f00a30007c0564001f050b0007c141c001f00cf0007c06f4001f011d0007c0464001f01150007c263c001f04fb0007c13fc001f085d0007c00a4001f07f10007c01ec001f000904624003602b2000d8285800360846000d82868003600fe000d80d1800360e12000d806281cd20013050b0004c108c0013050d0004c031c001300c3048f4001e080e000780518001e02b2000782858001e0a0e000780678001e083a000780de8001e10120007827c8001e09fa000782118001e056a000782e68001e000e0009806f80026033a000982878002608b60009822e80026010a000983098002609fe0009827d80026131e00098017800260f1600098026800260342000983f8800260bba07ee8003c101c000f00a30003c0564000f050b0003c141c000f00cf0003c1074000f01bd0003c108c000f08530003c1734000f050d0003c0474000f01190003c0454000f098f0003c2244000f04fb0003c13fc000f085d0003c00a4000f007b0003c001c0013054b0004c153c001305510004c191401d90007808c8001e022a0007808e8001e131e0007827d8001e09fe0007842e8001e0252000782838001e0052000783098001e0686000782878001e0a06000782038001e0146000780ac8001e0a16000780678001e037a000782848001e00020007812c8001e08460007823e8001e0562000781568001e08b6000780cb8001e118a0007803b8001e0cbe0007803f8001e0df2000780048001e07c6000782f38001e000e000d819c80036096e000d847b800360db205308004c0204001304070004c028c001305070004c1074001307010004c0154010d) (ReplayFast.packedGroup 3 0x883000cc0784003306bd000cc11e400330955000cc07240d49001382858004e005e001382838004e019e001384988004e0ce6001384048004e09f20013827e8004e0a1a001382848004e044a0013812c8004e08fa001384298004e0fde001382948004e0fe2001381308004e009a001383508004e0d62001384288004e092a001382498004e0c46001381368004e0026001982518006609ba001981dd800660d7e0019824c81b12002306730008c141c0023041d0008c101c002309990008c21040023050b0008c00bc0023011d0008c033c002305970008c108c002302b50008c004400330019000fc1fbc003f0191000fc1a24003f0831000fc2854003f077f000fc0324003f01a1000fc1344003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x490003c2024000f04f90003c13f4000f02590003c2734000f050b0003c108c000f047d0003c214c000f05070003c001c002309310008c236c0023038b0008c0e74002303630008c0d04002306730008c1074002304070008c0474002305010008c2664002300110009c0adc0027076d0009c149400270013000cc10b400330299000cc14d40033) (ReplayFast.packedGroup 1 0xf050d0003c1424000f00010003c0894000f084b0003c0054000f00050003c285c000f0a050003c002c000f001b0003c26d4000f))))
def a21 : List (Nat × Nat) := [(3,0xe203e41e409103e8184080020), (4,0x71010007d03280c005a01b), (6,0x1c408f81f40e807103080c005a024), (7,0x11f04001f40d805c01d808003e01d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15846380052004b04ed0012c1824004b02050012c214c004b00250013c009c0053085d0014c22cc005304ff0014c1414005304fb0014c1e0c005304f702a14009e0a0e0027820e8009e09da002781028009e051a002782178009e0a1e00278013800a60c260029827f800a609f60029827b800a60a86002984ab800a614360029828281442004f04070013c0564004f050b0013c108c004f05070013c21bc004f05050013c0634004f07830013c2494004f096703414009605e6002583c180bda004308530010c143400430a170010c233c004300210012c1504004b03030012c13cc004b09730012c13dc004b08210012c13fc09f50021842980086119e00218276800860c0e00218286800860042002584b980096052a002584108009611660025827f800960a0a0025827d800960f060025827b8150a004303090010c1e0c0631000b808a8002e0232000b808d8002e000a000b809a8002e0a16000b82838002e019e000b80288002e009e000b813f8002e0846000b815a8002e0a12000b823e8002e10a6000b80038002e142e000b84c78002e0686000b819d8002e09f6000b82878002e09fe000b83098002e10ba000b83398002e10de000b8005800861262002184b780086009200218196800860a0a002180c6800860d06002180dc800860376002183e88008600320021819a8008600d2002182688008600820021848d80086051a0021804a80086064e002180e280086049a0570800cc08dc00330271000cc081c00330587000cc2674003301cf02604002e000a000b80278002e04fe000b80288002e0236000b808c8002e022a000b80038002e142e000b84c78002e09f6000b827f8002e0c26000b81a18002e0a1e000b809a8002e0266000b814d8002e0a16000b82838002e019e000b82848002e08fa000b800580066064e001984ae8006612ca001980e28006602b20019819a8006601320019800c800860306002180c280086036a002183e58090a00330327000cc263c003304fb000cc13fc00330613000cc14240033047d000cc0ac400330507000cc12b4003306ed000cc0a8c003305c3000cc1d5c00330147025b4002e0552000b82838002e022a000b808c8002e000a000b80278002e04fe000b80288002e0236000b80038002e142e000b84c78002e09f6000b827f8002e10ba000b80148002e10a6000b84488002e112e000b809a8002e0266000b82858002e019e000b800580066065a0019800c8007e003609b2800cc141c0033041d000cc0a140033098f000cc13ec003304ff000cc217400330029000cc0d0c0033050f000cc207400330335000cc251c0033009d000cc005400330155000cc061c14850015804e800560a0e0015820e800560c260015828580056019e0015805e80056002a0019800c8007e02e2001f84628007e0292001f83df8007e030204ac800cc184c00330423000cc116c00330197000cc2314003305c3000cc01c40afd0015804e800560a0e0015820e80056050a0015828580056019e00158211800560a1a00158063800560082001582c0800560b8605be8005c141c0017041d0005c0a140017098f0005c13ec001704ff0005c184c0017086f0005c2174001703430005c143c0017050b0005c108c001705090005c0564001700a30005c101c0017007b0005c0044001706770005c23140017018f0005c01b4001706830005c16a4001705050005c0964001500118203800460146001180a480046095a001180c0800460306001183df8004610520011837f800460e12001181f4824fa001704070005c028c001701590005c263c001704fb0005c13fc0017050b0005c108c001705090005c11f4001702b10005c1434001700c30005c0024001707090005c2314001701830005c19c4001704ad0005c0ab4001702a30005c052c001704b7035d4001e10a6000782868001e05ea000784678001e061a000784b98001e09da000784108001e09e20007827f8001e09f6053c8002c142c000b04230002c1424000b047d0002c214c000b050d0002c141c000b09cd0002c0004000b02590002c0894000b084b0002c2024000b04f90002c13f4000b05970002c0054000b00490002c002c000b09b50002c006c000b00050003c2814000f0a170003c001c0023080d0008c0f14002305370008c0f0c002303890008c0e6c002303610008c0cfc0023050f0008c1074002301590008c028c002304070008c00bc002309990008c239c00230011000cc26b4003303b9000cc004c003302b7000cc1db400330019000fc221c003f0535000fc0a64003f01e1000fc08f4003f06bd000fc11e4003f0955000fc07240d4900198285800660a0e00198067800660a1a0019828480066044a0019812c8006608fa0019842980066052a0019801480066091600198130800660d420019835880066053a0019824a80066092600198311800660aee001982518006609ba00198136800660d7e0019824c81b12002700a30009c01bc0027045b00424004610a600118000800461096001184e680046000e00118286800460a120011811280046002a00118283800460016001184da8004607120011820e80046000a0011850b80046067e001185028004606c20011800d8004607360011820380046133200118473800460092001181e1800460146001180ac80046078a001182878004610120011827c8004609fa001182cb800460a6e00118285800460846001182e68004605360011809080046022e001181dc8004611160011814a800460052001180088004e00ce0013803f8004e0dfe0013832f8004e0076001382a58004e08b6001383eb816da0023050b0008c28140023084b0008c0d8400230a170008c0cfc0023002f0008c141c002300cf0008c1434002305090008c0894002302590008c12f4002304cb0008c1bac0023029d0008c0efc0023026f0008c095c002302310008c2134002306b30008c08b40023022b0008c0864002308830008c122c002306010008c12940023087f0008c07d40fe5) (ReplayFast.packedGroup 3 0x2b0509000ac11f4002b050d000ac11fc002b021f000ac0014002b027f000ac08a4002b020d000ac0814002b07b1000ac164c002b084b000ac0454002b0119000ac046c002b029b000ac0144002b004f000ac0084002b00150012c0ca4004b02ef0012c2574004b078301924005610a60015802780056112e0015810680056040a0015808d8005600a20015814d8005612b2001582cb80056022a0015808c80056026a0015809980056008e00158285800560a0e00158067800560b9a0015820e80056004a001581988005605e20015819780056066600158195800560a1e001584af80056031a001580298005609f6001582708005609fe001580db8005610ba))
def a22 : List (Nat × Nat) := [(2,0x7101f20f204881f4080020), (3,0x1c4079030014009804902440b40540260100038018), (5,0x7101f20f2060024812207d030817408001f), (8,0xaa808003881b00ca05001e00e005a029), (9,0x1d58e065540e202a010007d038817005a029), (10,0xe203e41e40c104902440fa071030817408001f), (12,0x78833415e0a20500264124091), (15,0x7101e40f005782b4124091)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1332 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1332 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1332 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1332 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1332 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1332 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1332 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1332 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1332 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1332 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1332 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1332 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1332 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1332 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1332 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1332 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1332 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1332 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1332 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1332 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1332 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1332 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1332 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1332 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1332 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1332 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1332 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1332 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1332 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1332 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1332 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1332 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1332 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1332 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1332 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1332 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1332 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1332 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1332 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1332 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1332 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1332 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1332 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1332 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1332 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1332 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1332 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1332 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1332 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1332 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1332 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1332 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1332 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1332 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1332 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1332 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1332 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1332 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1332 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1332 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1332 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1332 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1332 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1332 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1332 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1332 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1332 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1332 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1332 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1332 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1332 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1332 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1332 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1332 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1332 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1332 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1332 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1332 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1332 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1332 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1332 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1332 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1332 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1332 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1332 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1332 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1332 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1332 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1332 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1332 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1332 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1332 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1332 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1332 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1332 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1332 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1332 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1332 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1332 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1332 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1332 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1332 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1332 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1332 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1332 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1332 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1332 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1332 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1332 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1332 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1332 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1332 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1332 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1332 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1332 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1332 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1332 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1332 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1332 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1332 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1332 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1332 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1332 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1332 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1332 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1332 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1332 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1332 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1332 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1332 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1332 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1332 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 54, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1332 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8502) : outRef i%2≠0 → outRef i/2<1332 ∧ newAt (outRef i/2)=i := by
  by_cases he0_66 : i<4224
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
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
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_28 : i<1792
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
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
    · by_cases he33_49 : i<3136
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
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
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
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
        · by_cases he41_45 : i<2880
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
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
      · by_cases he49_57 : i<3648
        · by_cases he49_53 : i<3392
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
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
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
  · by_cases he66_99 : i<6336
    · by_cases he66_82 : i<5248
      · by_cases he66_74 : i<4736
        · by_cases he66_70 : i<4480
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
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_78 : i<4992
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
      · by_cases he82_90 : i<5760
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
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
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
    · by_cases he99_116 : i<7424
      · by_cases he99_107 : i<6848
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
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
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
      · by_cases he116_124 : i<7936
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
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8502 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8502 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8502 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8502 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8502 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8502 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8502 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8502 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8502 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8502 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8502 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8502 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8502 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8502 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8502 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8502 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8502 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8502 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8502 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8502 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 52, newAt (1280+i.val)<8502 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1332) : newAt i<8502 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
