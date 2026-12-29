import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x25620481c48757363474f39d4f823980e5f40f4e6c39acf703dbe059811e01f0e9a0468020ec30a2cebe3aea02a80760070580d870578d7f35f08e729e08b02e5c8c62314a5c296c8a280703990e5430f09fc27c25308e81d281541cfc1521cec39f04f826103100c1094c20802dc130 else (if page < 2 then 0x3e614c23e854c8530564b59e4e895158e883a3a0868136025554d55556bcbc82a50a9c52fca9556295c224048ff24189002421fe151314b9511151251083b782114b70c7431b825a04b4fcd3f04f093c181e6071819e05c812a02f808a00c2f890752fd0c2e45e0ba7411d177257ceca else 0x6311bdb6309bd76ca5b246d75805600db506175986661197f649992064a1923648578b629d8a6619586d61a18675df97e74ded37d4e0962a4e2162f5b020da822a05157a5697833208981fe06d818e05080a2012497926a49bd196832a087809966a7f5d05c54b505b41a906654b1068)) else (if page < 4 then 0x7175c1d7089f516f09bc97b69ed77b65a7069a9a6969b1a6f69b9a6869adf1b53f14fa6519ee86351edb606deb65ef1e9e77a5c497679bd149d127149cd27649e527249d5b46467119f4679a516971a4a697da4c6969cde6341d50753181773ed81573d9a106881a0968a5a0c6875be0 else (if page < 5 then 0x5c7d7075c0d6e65b856d75b1d6995a3167f59c9665594963157b15d857295ba5699561532547a433906f3e88ed03a50d953528c572f3ca9e259490f1d746eb161c3bd0c88299087c1697de1f7c7ea1e3a7911df7773df2d76b5dac76cdf9374f5d437501ee17ca9f267215f277169c5f else 0x21ac8632188867217885d216084f20c47f81fdc7fc1fd07f11f987ea1f907e31f847da1f547d41f607d11f407ce1f347cc1f2c7c41f0c7be1f047a41e8c7ab1e7c79c1e487911e407821e047881df877b1de476e1da8767198c64718d0616184060a17d85e717a85c7172917b5d05731))) else (if page < 9 then (if page < 7 then 0x2b00abb2ae4ab42adcaaa2914a3428b0a3128a4a202898a1d2870a162864a122830a1028209f5270c9c227189be26f49bc26ec9ba26c89b126d49ae26b09aa26a49a8268099a266499e265c9962654994264c992263898d25dc97625f897425cc97025bc96b25a8967222087621b4874 else (if page < 8 then 0x388ce1a3850e10382cdfa37d8dc03714dbc36b4da33688cf93374cc8329cca13264c8a31f8b732d84b592d60b5f2d58b4e2d34b522d20b472d04b402cf4b362cd4b322cacb2a2c80aed2bb0af02ba4ae82b68ad92b78ad72b58ad52b50ad32b48ace2b24ac82b30ac52b10ac32b08ac1 else 0x35040e134f40e034ecc7d31f06dc03486d603446d317305ba093014004c826f84921135ac561857e95ff57d54df53414d4509d41f4ce93224c112fd40a100e405100440250003ffcfe63f8cfdd3f54f593d04f463cfcf3c3cd0f2e3cc8f243c50f113b94ed93b5ce3b38bce2838b4e1f)) else (if page < 10 then 0x7275f9c7e39f856fb5f5b7d09b377cdda9f6c45f627d29f457cf9f3a7cd9c1375e5de66c79b3b7399b317961b3573897af736d7ae7365b2e5e697996ca18c95fe97ec5fa57905e117815df57ef56416505b416cc364965f351d646258d5c119315a3490924023dce7c45c86ea35246de else (if page < 11 then 0x13543f5b256ca789123877891695cbd71d848a119844a111844210e843610c842e10a842610884143544afd0b519f543e7121df06ded05265c5e647199c9c6a4da9e24c99727c45e0d1be903b5d890395d2c6fc3068d5c4b052c642410856d040015d1df3f7eb1fab7ea9d60757dd0c else 0x3e58e132a129524649293a6d2ca3dc835b58586f68450c5903e834f353c92a00e5a836c80c2176fd7636161e6173617ac5dc88012f39c2e2e25bf970bc59e31d8c7431a4c673198c6500590303d94e484dd0aa631e8c79589d56d542ca4f224563e597164352c85b95af56bc59d9677)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3d8cbf3135dc2d2e05e636ee5a1641cc100689d7d44601c337445a2e77c90867bddb211bd49b658fcf64391def56998c3f5a258de5d5436a76590415d90b820bb575a62690642f08903744dfad01290e22e850722e807483d70c7b73e95ef41890874a380d5462163d001cc5c1c8889d else (if page < 14 then 0x346406823a836d29c835d777035c40e1745227cb93698c8b258f2116393d7cb5f30b8d2938a51224d7d35e599767974fa33954c403088d641a34a7419f9e0f3a70a5649b40db013123d558ca6904dc03770a489058c9a506e39d6d7c3d8c07eb8a616234e8342b586438f16bb4d6123c else 0x78255cb6f4de656ddd83308d81cd6fcd96e70d02eb60d583d609d822637d8216095c7076f5dbe60dde62658d95c65a18457455ef675b9e5c77c5d5e04f41b733f46a222942e984747453a7d39f4120d026964e6840cd6b3508d04635409144a3c2510a186e02564f7b347c13c298d296)) else (if page < 16 then 0x602d056422c6913054a8a2edc28709c595e066000403d01dd07692cb4a402b80110c195528c1b305c1c6346c1c80b902f54b0c33c0d34364425d092424c3390dbc67006582b51a5ddfd6139e006c8db1963d1d926d29e766db97ca613584b73559166289d0e613d85004619177841e07 else (if page < 17 then 0x4a28f7429609163569e293548d534954e3d396126962400de340c897227093d35d473634c86cd3abc72f1a706a43e5125205058bc7644f7732690bd6dd982d49998e86439f6e75ed80e60418ba0699a050ba9df67091e355e858935f698985dd1771681019e2f4089a62f57cf29c066d else 0x1bbc8ad2305e281c106fe29b12624b15b1c09dda0606cd56b55c5f332ee0f663925031510150c52cd4b43d9ce4a5435584570137640c94415658dae36bc1b806c427623b8d5f1a15e4124848c055a559555c1ccf19a06ee404d79439383441bc8e563448681694c2823e28a972291b94))) else (if page < 21 then (if page < 19 then 0x2d6c86f172c02e38a95675ab0d0138b08ae29b611b6f0dedc29301b46a250514915a8c408963a53582ee59088e065e0a483434d155e880333db4d6034595641a7dc19357611e5d29d443df0d0e58ccbd140dd56855a8f782df1dfc49642f06e8d2517311df322cc357356c2dd2f05261 else (if page < 20 then 0x41958e639401cf363cd8e1b8ca7107801125ff9a263b2cb11279576c6e3da1e680ca6b3594a1b5a195f33b907851fc87a92a949663884c5d2b7ce986328a3f5894aca783109645fc77d3005d81778d08446118f87689cef223d2981d10b9d281d56f25ed07a1e7517626b4a2d57f1a7c else 0x22248b639748bb748008a307815903c4af267ac79e0d192863db08a11a1da3473319e06788f81678c8ab673503567a59cc67a197b65319e423c1a1308acc1d11fc6c02949a2567719df68e161b68012cc49f99d449598e7088c8d61cf83863e259d95788ed41de14fe679557668e59da)) else (if page < 22 then 0x1c6cc562a1c7ff683880067a8a59348c70d19f01e81b54b8f845c3d63d7c71e60448c21a28c136919a4b1c80d1d1a006af22988a719e92601bf48a8595c22a3d802286a94226308040f0f6c3ee38fd28b230cb87108840d3994e6a1a3c6860d6467629986781a659ce4a4d9cf1a08700 else (if page < 23 then 0x3a4c7661d848ca23d08d91e307a529943d84a6c7ae39987fe1ec079b29900ff234c8ef23208be23309ab23507e2345ca675208c3b1db099f24406a60890a2834953370db19e167554c45965a36074c06d343d61436a4e411b05727070561a73d1a1b5fc59d66a919dd29d47096798f88 else 0x212539d07d939a4e674a20d5e21a4c285ac0c2a58ec7b141e0e5e3488e5b3a1524367607ac2e548324b24d90)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x83b60ed83b60ed2a38a7283b60ed83b60ed83b60ed83b60ed83b47a383b60ed4d4479f83b489e83b59c283b400022d080f0d3cbf93e8134722b4bd92040bfd38e089722c9bbe308d00a6758f7f29d06e475b0c0c1e2cc214938f4d2259bfb22748b3305536625199cb1ee08b55b88bd8 else (if page < 2 then 0x4184f2c83b505f83b60ed83b60ed68380fc83b60ed83b60ed2f8dd5e83b48d041820ed83b60ed83b60ed83b58a783b60ed83b4a9383b60ed83b60ed643e0ed23120ed5224a78303d00338ce0ed42219df67820ed83b60ed83b60ed83b60ed83b60ed83b4d9883b60ed83b60ed689e0ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b4bfc83b60ed83b60ed673e0ed34c20ed83b60ed263a0ed)) else (if page < 4 then 0x7b860ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 5 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed))) else (if page < 9 then (if page < 7 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 8 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed)) else (if page < 10 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 11 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 14 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed)) else (if page < 16 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 17 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed))) else (if page < 21 then (if page < 19 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 20 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed)) else (if page < 22 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else (if page < 23 then 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed else 0x83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed83b60ed)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0xbb01d80ac03737094cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805f88104062029e204101880b7880c405a0298203101680a78810406202fe203101780a6080c405e029e203101780b6080c405e02d9784b65e129978477780bc04e00f9684a65a119d603b01780afb01780ac017ac07602d015f602f01680ae5211f94847652119ce037013801f380dc05e027dc05e027003e701b80a404fb80bc052027c204101080670810404201d8202100e80670810404201fc202100f80660808403e019c202100f80760808403e01d8403e01d00cc7c23b7c03e017007fc036017007dd010807401b6c07601b005f601f00d802fb00f8074037840b202100cd701b807c02fb807c02e007ae03700c805f700c805c00fb807c0320179e02f00f803ef00f803c00f7807c01e00b9a02d0068016d00e803400b6807401a00b9202900c8026900c802400b48064012007,0xab80a890a730a0f09e009b109820954092608f808ca089c086e0840081207e407ce07b807a20774075e0748071a06ed06bf0692067c06660650062205f405c70599056c053e051004e204b404860458042a03fc03cf03b9038b035f0331030302d602a9027b024d022001f201c50198016a013d011000e200b50088005a002d0000) else (if page < 2 then (0x7d036813405bf40da065026fd03881b405bf40e206d026f1036819409bf40e206d032fd03881b40d7c40d2049014f10348194093a40ce049014f1034819c053610a0d842536108ee102f81640a3840be05d028e102f81740b3840be05700ffd02e813403bf40c205d00efd030817409b840ba05500efd03081740abf40c205d02de102c8124033640aa04900ce102c8154033640ae04900ce102c815c03351087f10308144093c40c2051026f10288134093c40c2051027d102781340937c0a204f007d34283840ba051026dd026811401b34096045006d2c28f49094e702b812408f9c09e049023e5026812408b5409a049022d042774109bd0425f41096d042534108fd0423b4108cd0018004101f00f007003001050018008002080f807803801850018008002080f8078038010408104062021fe03f01d80dff01d80dc03ff80ec06e02f8203f01d80deec0f603b00ddd81ec07602b,0xabb0a8d0a5f0a310a0309d509a70979094b091d08ef08c108ab0895087f0851082307f507c70799076b073d070f06e106b306850657062905fb05cd05b70589055b052d04ff04d104a3048d045f0431040303ed03d703a9037b034d031f030902f302dd02c702b1029b0285026f020b01a70143011400e600b9008c005e002f0000) else (0x17609f04d822f6c17609d04ddd827413608bbb04f8274137b20a104c82568413209704aeb82dc13e097b704f825c10f6e09904b821edc13e09904be8824411a089d1067824411f9e0af048823ebc13e091047d882b412208da104e824411b9a0ad04882373413a091046d6827412208dad048823410b5a091046822e7412208d045d08264122089c90548244113920990488226a4132091044cc8244112085a9048822410f020710308106040fa061020c081f40e20418103e81c40c30207f03e8106040fe07d030c081fc0fa071bf85f6fe141bf84a6040fe07702fc081fc0ee06fbe8586fa141be84eefa12fbe84b6fa129be8476fa119fa07b02d80efe81ec0d603bfe07d03d80eff81dc0ce037b88586e2141b88477881bc0da069b78437f81bc09e02ffe06f033813f881bc09e02ffe07103780bf881bc0ce02fe206f033813f881bc0d602f,0xa3d0a0e09df09b009810952092308f408c5089608670838080907da07ab077c074d071e06ef06c0069106620633060405d505a605770548051904ea04bb048c045d042e03ff03d003ba03a4038e035f0330031a030402ee02d802c202ac029602800252022401f601c801b2019c018601580142011400e600b8008a005c002e0000))) else (if page < 4 then (0x1c20df06d827f841ba0cd04efe83741b609d8083e41c20d9f906c8324133f20e106c8267e41c20d9064fc83641aa0c9f906c835c193e20e10688247c41a20c9048f08344192091e10688334123e20d10678247841a20cf048e8833c192091d10678334123fe0ef06f833fb81bc0d0067832811c04eee06f034019e0c6047013bb419a0cb046f6837419a0cbcf066832c117f20e906c83273c1920c7043eb833c1920c7e5066831410baa0cd0648317fc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d7d82ec13603bbb055826c0777e0bb04d80eefc1760ab01dfd82f417603bbd05d826c0777a0bb05580efd817c0b805b82c814c096f705b825c06fee0b705380defc16e0a701bf882c4152091f105882b4123620ad0548247c41620af048d882bc152091b105782b4123da0b10568296ec15e0ab045f582ec15a0abbb05782b41576e0af053821f9c16e0a9053db82a414e087b705782a414fc20a104c82478414209d048d08274132091e1050827c1234209f04c82468413e09d048ed82ec13e09b,0xc5d0c2e0bff0bd00ba00b710b420b130ae40ab50a860a570a2809f909ca099b096c093d090e08b808620833080407d507a607770748071906ea06bb068c065d060705d805a9057a054b051c04ed04be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1fa07dfb03dfc81e7dc0efea075f3039f881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f440a39a04dcb025d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200987003c041f20f1070c041fe0f9070c041fe0f9078ff83ec1b60bbff07d83ac177fe0f907b82dfc41de0e9058f883bc1d20d1ff077833c15fe20ef06782bffc1e20ef057c041f20f1074fc83a41920a9f907883a4153f20e907282a7e41d20e7064c041c20dd068f083741b20d1e106f8364143c20df06c8347fc1be0cf04fff83841be09f,0x781076c07570742072d0718070306ee06d906c406af069a06850670065b06460631061c060705f205dd05c805b3059e05890574055f054a05350520050b04f604e104cc04b704a2048d04780463044e04390424040f03df03af037f0350032102f202c3029402650236020701d701a80179014a011b00eb00bc008d005e002f0000) else (0xf004c01cc0e0018fe07002600fc06000c7e038013007c0300063cc1c00980300063801300730300063c01c00980380180031e60ce04c0138031e60cc04c0130031e60c004c0100031fc0ae04c01f805c018fc05702600f802e00c7982b813002e00c7802b813007001700638015c09803000b8031f80ac04c01f0058018f30560260058018ac04c01cc058018f005602600e002c00c7002b01300600160062b815809801700b0031fc0a804c01f8050018fc05402600f802800c7982a013002800c5402600e602800c7802a013007001400638015009803000a00319c0a804c0138050018cc054026009802800c6402a01300480140062b815009801700a0031580a804c00b0050018fc04c01f0046018f304c008c031fc09e04c01f803c018fc04f02600f801e00c79827813001e00c78027813007000f00638013c09803000780315c09e04c00b803c018ac04f026005801e00c54027813002800f0063f813809803f0070031f809c04c01f0038018f304e0260038018f004e02600e001c00c70027013006000e00633013809802600700315c09c04c00b8038018a804e026005001c00c4f027013001e00e0063f81e607e009fe03380f804e009f98300080013f305700b8027c00ae03000b8027e60ac016004fc0150070014004ff013c07c00f004fcc13c01e009fe02600f8018009f98260030013cf05d82dc09e03b01bc04103fe07f,0x102c0ff00fa70f5e0f220ee60e9d0e610e250de90da00d570d1b0cd20c890c400c040bc80b7f0b360aed0aa40a5b0a1f09e3099a0951090808bf0876082d07e407a80779073006e706ab0662061905d00587053e04f504ac0470042703de0395034c030302ba028b024f022001f101b50186014a010e00df00a30074002b00150000)))) else (if page < 9 then (if page < 7 then (0xc8054027809002800f5702a013c02e014007ab015009e01600a003df809e03e008c03de609e011807ab013c02c011807bf81e609c03f0073f813807e0398073f81e009c03f01c0039e60f004e01c0039e009c03981c0039fc0e004e01f80c001cf307002700c001ce004e01cc0c001cf007002700e006000e7f033813807e0270073cc19c09c0270073c019c09c0380138039fc0cc04e01f809801cf3066027009801cf006602700e004c00e79830013804000e7f02b813807e0170073f015c09c03e00b8039e60ae04e00b8039e00ae04e01c005c01ce005702700c002e00e6702b813804e01700733015c09c02600b8039900ae04e012005c01cfe05602700fc02c00e7e02b013807c0160073cc15809c0160072b01380730160073c015809c03800b0039c00ac04e018005801cce056027009c02c00e6602b013804c0160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7982a013802800e5402700e602800e7802a013807001400738015009c03000a00399c0a804e013805001ccc054027009802800e6402a01380480140072b815009c01700a0039580a804e00b005001cfe04f02700fc01e00e7e027813807c00f0073cc13c09c00f00727813807300f0073c013c09c03800780399809e04e013003c01cc804f027009001e00e57027813802e00f0072b013c09c01600780393c09c0118078039fc0f304c01f8031f809803e01cc031f80f004c01f00e0018f307802600e0018,0x110810bf1076102d0ff10fc20f860f4a0f0e0ec50e890e4d0e040dc80d8c0d430cfa0cbe0c750c2c0bf00ba70b6b0b220ad90a9d0a540a0b09c20979093008e7089e0862082607dd0794074b070206b90670062705eb05af0566051d04d4048b044203f903b00367031e02e202a6025d021401cb0182013900fd00c10085003c0000) else (if page < 8 then (0x79838015006001478038015007003000a3f019c0a803e0138051c00ce054018009c028fc06602a00f804c01470032015006002400a3cc1800a802000a3f015c0a803e00b8051e60ae05400b8051c00ae054018005c028f305602a0058028f005602a00e002c0147002b015006001600a3f81e607e011fe03380f804e011f98300080023f305700b8047c00ae03000b8047e60ac016008fcc150028011d602a0058028011ff03cc13c07e00f7e02780f807300f7f03c013c07e038007bf01e009e03e01c003de60f004f01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f79838013c06000f7002780e606000f78038013c070030007bf819c09e03f013803df80ce04f01f009c01ef006702780e004e00f7f033013c07e026007bf019809e03e013003de00cc04f01c009801efe06402780fc04800f7e032013c07c024007bcc18009e020007bf815c09e03f00b803df80ae04f01f005c01ef3057027805c01ef005702780e002e00f7002b813c060017007bf815809e03f00b003df80ac04f01f005801ef3056027805801eac04f01cc05801ef005602780e002c00f7002b013c060016007b3815809e02700b003d980ac04f013005801ec8056027809002c00f5702b013c02e016007bf815009e03f00a003df80a804f01f005001ef3054027805001ea804f01cc05001ef005402780e002800f7002a013c060014007b3815009e02700a003d980a804f013005001e,0x10c7108b10420ff90fb00f670f1e0ee20e990e5d0e140dd80d8f0d460d170cdb0cac0c7d0c410c120be30ba70b6b0b2f0ae60a9d0a610a2509dc09930957091b08d20889084007f707ae0765071c06d3068a064e060505bc0580053704ee04a5045c042003e4039b0352030902c00277022e01e5019c0160012400db009200490000) else (0x3280b404b6809400b94052025a404a005b40520259c0472808ea807402bd00a8016a806402b900a8017a01900aec0275009f80340173803c00f3802400f3005f6a3abec2357ff03cc1e007e0387f03cc1c007e0307e03c01c007c0380183cc1e00e00380183c01c00730380183cc1e00ce038013bf01c00ce03e018009de60e0067018009df80f006401f00e0048fc07003200f80600247f03cc18007e0207983c018007002079833818004e02079833018004c0207f03cc15c07e0177e03c015c07c03800bbcc1e00ae03800bbf01c00ae03e018005de60e0057018005dc00ae039818005de00e005701c00c002efc06602b80f804c01778033015c07002600bbf01900ae03e012005de60c0057010005dfc0f305601f8059f80f005601f00e002cf307802b00e002cf005601cc0e002cf307002b00c002cf007002b00e00600167e033815807c02700b3cc19c0ac02700b3f01980ac03e0130059c00c8056018009002cf306002b008002cf305702b005c02ce005702b00c002e0166602b815804c01700b3f81e60a803f00a3f015007c03980a3f01e00a803e01c0051e60f005401c0051f80e005401f00c0028,0xd720d510d310d100cf00cd00cbd0caa0c890c6a0c490c2a0c0b0bf90be70bc90ba90b890b770b5f0b470b0b0acf0a860a4a0a0e09d20989094d090408bb087f0843080707cb078f0746070a06c106850649060005b7056e052504e904ad0464042803ec03b00367031e02e202990250021401d8018f0146010a00ce008500490000))) else (if page < 10 then (0x7903a81cc0e40517983afcc1cfe60e5df06d826f7c1ba0dbdf06c835f5418a095dd06c8357c81b40d606a024bcc127e60dbf306bed835fcc1abb60d5d706ade82ec13b7a0bb056fc82e416fe80bc05c02c8148094f504afa82969412bea0bdbd04ade8296b414a085e50548296a414a085ad05482975413a0959d04a82166412a0859d04c82572c13608ba7047821e9c11208797044821e9411a085a50448216541120858d04482162c10ff40ea055fa075032fb039f7039e9033809fb81a40cfa40ca025ce065be05b00ddf02e816eb804f9815fe80f40770407a03be406e019e406e0298203901bf500af5012ca015,0x77f0743072e0719070406e206c0069e067c065a061e060905f405df05ca05b505a0058b05690547052504dc04c704b2049d04880473045e043c041a03f803d603b403920370034e032c030a02e802c602a402820260023e0229020801e701d301bf019e017d015c01480127010600f200de00bd009c007c005c003b002700130000) else (if page < 11 then (0x2aa022810800a00268832e8320091da8e820f203975707901cb880bae200eb880b6e200dbb583f80fddac1f807ceac72fe046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fb705702780bc04101b80c005e02000f803afc08003f81e80ec04f01f7982b815007102080c6300980308124070037010007c032014f30640123fc1e60cf057827fe41e60e806c02dfcc1c00d90640262fc07f03e81e80e205e01f00bfb81760b0057829811d0007f83cc1dc0befe07e03c01c20de06e03401800a0ff07903bc1c80cf0517f83c81be0d404f824bfc1e40df06a033c1253a03d00f807803b015006bb817c0b0057829811dfc0f007783a81cc0ce8003e41ec0f107282e23c04f01f008003e01a00b5c0100071036018409e030017d782881240910478212e008003881a009e04901800beec14409f04d82181091e02f00f804001f00d005ac008003081780b80500104b80dc03e01800bc054026bf01fc0f4076037017807d7e04001fc0f407602f00fae008003881b00d00500185c010007103701b009e04d0186f02f814009f04d025b0417604101dd102481140860427c83d41abf60f3f7079fa83cfbc1d60abed07582afbc1ce0a7,0xe220de30db10d7f0d5a0d440d2e0d180d020cdd0cb80ca00c880c700c580c400c280c100bf80be00bc80bb00b980b800af60a9f0a5609d809b6097a093e0902089e0855081807a8075f071606cd0676062d05e4059a054304df0496043203e90392033b02e4028d023601df017b0132010300c700a50090007b0066004400220000) else (0x1c80b4056011006402a012005001af013a09a04c82441192e03700f806002f011df010007d03d01c40ca03ce204d823c05701c009804001f00d7a03600f807603001680a804801abf82000fa07a03600f006002d0155f810007f03981b807d2c038819407602f016cb815c06e01b80c005e02900f803a000f307002f813c07e0304601f20f607402e013007803a80e004001900b6ec357f803901a80d20660320120050022e406a03300a404a022009002800d5c07a01f00f007603001780a804c01a0075402000fa07a038819407803801800a404de80dc03e01e00ec06002f0150098035180840260070028010006402c0140080018009c407f83c81be0d405f02e014c09b0497982f01700a404a7003401800b004f027012208e0460083e41e20ee07603401619e0a2049024411e084f3052826412208a044ff83cc1e20de05f7983141580a8052f982f01700a904e8217cc13809804a8213cc1e00bb055826008203100c70236183cc0c205f00fc001fe0f307002f813d40060020008203c01b808003ff80e006e83681a809ce006f83681ac0ce04f7203501980c805a02b0150044012b781c80d4066032008ad207203501980c80228d81c80d4066032008a1e07203501980c80228681c80d4066032008a1207203501980c802284808802400a00300131b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063971c0c1cc0e40330193961c5c1cc066e2c6ed0720193581a1c19804cafc555049004bab1d041e0070e5e0f003875639683a80d5cbc1d406a,0x137d130e12c5127b122411b3114410d31089103f0fce0f770edf0ec70e580de90d5f0cd50c590bc10b430b070a8a0a4109f809af0973093708ee08b2084f080307b90755070c06c30654060a05c00576052c04e20498044e041c03ea03b80386033a030802d602a40258022601f401c201760144011200e000ae007c005700250000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xf306702f817609e01650018007102080f807803801079834017c0bc05d82c01400910458043cc1dc0ce05f027bcc19c09e00f7f83cc1dc0e105f4001f20f307082dc133e60e106e02f016e0ab0548274134091f006002000e206e036014008203e01e00e006155010a00a0037983a017c0b705782a413c091f304f026012e086f306603141760b704200ec06ffc0f3067027be41e60d806402dc151f20f107083781b80a0048c001f20f306c02dee008003f81c40d804f02680c3f01e60f00768333cc1780b705682a41297c08c026010007d03d0154078038010006402de60bd05d80b0039c0c1e607f03881bc0c97e01e60ac0165f807982a0051f80f30700374199e60c1048f982781380610208087cc1980ac03e81c40db920b0050024411c08cd006402c01500a004c0244118084ae05401a007c03b01c00dc06002f01680a401de60f0077833815de60ac054010406202ff304f824411e084ba00f304f007a820ac03e818409a04101800b4019e60d006482c014009d0488238109e60ae05602ac115c0c1e607f037819005fabc1e606102f815003ff20f307803801700a804c01840920198003e41e60f005c02a3811abc1e7c80d406401b80bc04e0220090028009c4019f101c00ae04001c40c0030017807e800c0040010407c03b01c00c3880e005702000fc07103000c005e01fe406a03301900b405401b808803e017e805d82e015a0a9052028812409104300b37603fc1e40df06a033c045e40ea07202dc1520a7f307001a80cc06403075638181c40de064017dc010007103701a009a030be02000fa07403601700795009801c00c0052026010006402c005bf02000fe07a038819c07c037eac70303501980c93805c022009004001e00a0030013f01c80de06a033019009c02e0114d80de06701f00e006e03200b71023c05e020807c034019,0x153814ef148b140e13d213a31367131d12a0120911d71174113810d510a6105d10070fca0f660f2a0ee10e490e0d0dc10d8f0d5d0d210cff0cb60c6d0c240bb40b1d0ae10a980a5c0a2a09b90949090d08c1087507f807ae0789070d06f70686062205a40528049e044503fc03b30367031002b9023c01d80199012a00bb00570000) else (if page < 14 then (0x96013407803001680a804955005e01f0078012500a803381240700300148090033800ae04001b808203e01e00e006002f015003ac00e003e81c40c2058028008003b800ae04001b808203e01800bc04c0200077101678004101f00f007003001780a804c02000775638185c0100071036014008a030017e402a013008904302123809c02e010407602000f80740335809c04c010405802100fc001e20ee074038415e091c003a010407c03c01c00c806002400e8067a01bb40d4066032702358cb80dc03e01b80c005e02a014f602ec1600ad0510248118086ad051024812208d04358010006102c013c09202000fdd0079827003969813801cb4c09800c6b02781300970435b82bc152091042f702f81600af055023bfc1e60ee06f02fb880f305e80b7e81c40d003b01c00dc05e02d014ff03cc13809803f0104043c00de06002f813e09c04d026012c020e204d80be057020809a3009802c015c07003701000640296007002000fa06102f016004001d8c02600b003801b808003e01900a4001f20f307402e2f812c04001f40f407102080f005a02afc04001f40d805501e00ec04001f00ef030be03f81e608003e81c40de03ba082700fa03c01c00c806002d010007400bc80b405401b80880320170050012f80fc04001f40e806102d80f0077e60e003001680ac054be047013808003e816c07803b01000765c03e01b80c005e02a007001eaa002800c004f3078833817c0af04f5d00798260031e60f003801a80cc064f307783381620a9048f982f016e0a404e8267f01e60ed06602b3f81c00df06d035819de60be05d82b413408bd620f38e01840aa03b00f8077880f305e02bc14e08d0457983841800b703881a4080029f307802ec13c040018f982a41380950488227cc17c0b805b82c01520a404380a38183cc1e0070f306702780817c07e02000fa06c030816c07803b,0x1584152d14ee147d13e6137512eb12d5124b11cb1182111110bb10640fda0f9b0f830f1f0ebc0e730e0f0ddd0db80d930d570d1b0cd20c960c660bf70ba10b240ada0a6909f80987094a08cc084f07dc075106e20671062805aa0546051404cb04990450040703be0382033902f002d8028e023701d4018b014200d200a000710000) else (0x4001f20f607403601717c04001f40f406c02e7d03781b80db065026a000ff07d03d81dc0bee006c83581a80c804c5c028013209604a02229405a027013009600a9401a00600290130023801ba0da06a03301397c0b005782a814c08efe070037c1b40d604f4b00d803001680a8019b00b804c8258128088d805c02801320960446802c01400910470223401400910470230111a00b0050024411c08cb0050024411c08c0446802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703a01a00b0d805c02801320940444001fe0fa07b037817dbc0be050027c12c08ebe050027c1340960476f02f814009f04d023ae01600a90530290111e00e907303901900a8fc07803b41d40e40667e03c01da0ea07202b2000ff079833c17df20f3078836016fe40ef07483901571804c0094040019007801e3006102b80dc040019004703079008e3809c030816c07602000e80538806102a807c03a019fe05402000fe07a03380f807803701800b4054029006740381d801c008003e81840ae02000e805e5c0ae038819c07c03701800bc055c40498106fc0fe04001fc0f406701f00dc05f800a804001a008203e01e00e00600290130093880f106782bc154091e204b80e206b01f00c005e029fe05b82000fe06b02080f807603701800bfc41dc0ec074032415e0910385a00f007003481980c8048bf02000fe07d03380f8076037017df02500a804001f40f406501e00e00600290136002ec13808003e815408203b01000740357c04001f40e605c01e47813c03e010007c02c00d005ce825807a01f00f007603001680900174105d82000fa07102080ec05a015be04b017608003e81c407803b01800b4037c40a082000fa06501e00c005b2c03e81ac07803b01800b40498009802080f8070030010007403200f003df02380fc05d827010007d02e00f00760250100077971c0c2f80f207803981c808003e81e80cc03c,0x162b15e11597154e150414bb1472142813de1395134c130312b91270122711de1195114c110310ba107010260fdc0f930f490f000eb70e6e0e250ddc0d930d4a0d0d0cd10c950c3e0be70bc20b5e0b140a630a4b09da0969094608d5083e07f40790070606a3064c05db054304b9046f040b038d031c0291022d01c9013f009a0000))) else (if page < 16 then (0xf305f02dc14009d04c821ee0071034018409e041017dc010007103601a009e0308c01840ae03701000640296004001840b80570280082f808003e81d00b603b00ed800fa061027813408201f9701b807c03001780980171c02e00f004001d00a002ffc19e0be04f826812c08e8c016007001900b00500110802400a002000900300121c04e00f004001e00a0035200d0058028012408c008a401a00a004902301100117e04001fc0f407603700faf808003e81e80e805c01e4700b803c00e806802800c86013003801000680280096004001840bc0580280082c008003081780b805802858010006102f01700b0020b002000c205c02c01400412803400e005202601200225806c01e00c005a02a0124a00d003801800a40480089601b007803001680900194c03601700a004d0220032fc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f806801d2e03700f805e02a013003ae008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a7c83d81ca0d806482e3c41920b805682a41110007c83d81e80c905c7a03701b00d50620253701780a004e8268129b80bc04e826812808cf007783a81cc0ce0577b03781b00d7063025a020fe07e03c01c00c0e0060028413c09c04c6702b813c08f045021ba01700b00548298111d00b805802a4148088f407603a01ca0c40527603701a00cd06202332815409a0470230117e00c005882b81580a8d8068032418c0c40447403401920c606202228c066027012008e006ec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b8,0x1480142a13d3137c132512ce1277122011c91172111c10c5106e10170fc00f690f120ebb0e640e0d0db60d5f0d080cb10c5a0c030bac0b550afe0aa70a5009f909a2094b08f4089d084607ef0798074106ea0693064a060105b7056e052504dc0493044a040003b7036e032502dc0293024a020101b8016f012600dc009300490000) else (if page < 17 then (0x17c04001f40d806102a80f38812e038819c07c02f016c700fa05501d808003e01d8e01f40aa03c01000740352e02780f806002f015009bfc1fa0f907b03b817c0bb9401a00ca03801800a404d280388194070030014809af808003e81b00b604d01dfc83241520a605202200512c03e81c407602f01680a6f808003e81d00e206b01df982f81780b705482641152c01e00c005a02a00e80165004901c00c005202601247013805c02080740340198f013c08203700f80680332903d01780b805b025006afe07603701a00ce0460135fc0ec05e02c015c08c016be81d00d806803281100497d03a01700b005502200528207a03701b00d604a0155040ec05e02c015c08c0168e017007602000f80740291c03e816c07602000e8052f808003e81d00c204d016df80fe07d03b017808203b9401a0060029007801eec1600ad05202441170007f83cc1e00be0577100fe07d03880bc05b2c03600f006002d011f983c015c0ac02080c6000f90798380170098b805682a414c0910445f00fe07d0388194077d80bc05682a412208ce506682f015a0aa0467101fe0fa07c83b81bdfe0eb06783341760adb705802a4148099043f982f816e0a904f821eec14009d04a02441171802c010403a01900470832417009904b02465803b01780b405200cff07e83e41d00b7e203cc19c0ad04f7f83f41f20cd05df982f0152099042ef827813809b0457302b81500a70437502b81580ab0457202b01500a50426a027013009504279837817c0bb053828013e09904b02470013004101f00c004001d00c80580118006c02080ec07002f01680900411e02f00f806e02000f8068033e60be05d82c015e0a6048822fcc1b80bc0500274134091043580100071030817809a02000ec60092038010006402c014,0x1461140a13b3135c130512ae1258120111aa115310fd10a6104f0ff90fa20f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a960a4d0a0309b9096f092608dc08930849080007b7076d072406db0692064905ff05b6056c053004f304b7047b043f040303c7038b034f02d2025501e50181011e00bb00570000) else (0x70235784600c205a01b808003a01900b47013806102d80ec04001d00cc600c205501b808003e019ff07e83e41ec0de05f02ee3c06102d80f807602000f805a3c05e01f00ec04001f00e805b880fc060027010007d02a810404001dbe02000fe07d03601700777e04001fc0e605e01f70836c1760a004e82538811e01f00bc04001f00c802f8419e0be04f8258123c40a082a00d00300148080032008dd805a02b015358835c0b4054dd80da06b03535783801a805f02a013c03f74c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce0276c206a01536d83680b5970180040c680ae01768606401237603681ac05a02b5d105602a0058028bf40ac05400b0051c08d5e118030816806e02000c80238812808c01600600290100064011c401800bc05202000f806401741032816407803801900c005202600cf102fc12e07f02000fe06701f00c005e026c0040016008203c01b807c032014ff07e83e41b80bb8f01840ae03e01b808003e01a8c01600aa037010007c033c08d5e05a02b0153811b0c1aa05a02b702357835c0b4054fc07803a81c80bc05802b41540a4dd80138c016006e02000e806402dd041e40f005701c005d7609f04e824410b2c02680f005e02d01500a78811e020808003e01a00c803a3009802c010403a01900b4a015006801b80bc05a0299401c40ce03701800a40491802c00dc04001f00c8052000f107583a01c20a9048d04076030016808003a00bbe02000fa07a03280f005b7c07e02000fa07a02a80763009802c00dc03e01d00cf102020f307082e013a099,0x12b3123311cf1178112210be105a0fdc0f850f3b0ef20e8e0e450dd40da20d700d3e0ce50cc00c9b0c760c510c2c0c070be20bbd0b980b730b4e0b290b040adf0aba0a7b0a3c09fd098a091908b5083707ac073c0700069c0645060605c705880518050004a9045d042103ca0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 21 then (if page < 19 then (0x55507903c014409e04901c003d5541e40f0051026012407000c4600b00380100064027d000e405a02b015002400a0030012fd169c1e00a805101c0051da8b4e0a202d01580a9cfc1f80f207801f00e1d00dda023e820f207802a00e00288e01f40b603b0100074033c407e030010007d02a810404001de7c6edf907983c4192099f907983c41c20c9e203cc1b80b8050027413201ce20504150098034016005202000c8023f01f20f2078838419e0cc05002741257e04001fc0fa06e02f00ec05fd58e0617e07f02000fe07d032017809e03e01dfc83c81e20e106482e014009f04955507e02b814407c01776a35781a80cc064fc06701f00d4066032013b880fc06001fc0fa04d02080c005a00ce5c7030e204001f20f407881fc0ee064e046af0b002000c205e02a014009a02000cf101e20cf05782b411d74014409c04900725004901c00dc06002f01480938817e06002a00fe07d03381040600290127982f01700ad04c82175783c80e406a033019004400a0030013880fe04001fc0f406701800bc05bc404001fc0fa06b02f00c005e026e204b410007f03d017809203001480935783800c005a02b01538812f07e027010007d03a017007002000e8053e41aa0cd06482765c04f01f00ec06002f016809bb51c0f880b0057829814409f04902181090007c83cc1e20a9eac7030e2050410007d03300f006002d9401a007003701800bc052024e060e403901a80cc064a082000c205e02a80f007003201200838817e09703f810007f03380f806002fe040f302d01580a9ac40b405602a5f025808003e81ac07803b01800b6e8028813c09200f7c83d81d00d506482e2f80fc04001fc0fa07402680eefd17442580ac05401f409a03c0180033841bc0dc0678324140099bf02000fe07d037017808203be2028ffc1fa0f906c02df8817c08e027010007d036018408201d00cc780c205b01f00ec04001f0075b825c07e03801a80cc03e01800bc054026e2050410007d030808003a00ce046af07001840be05400fdf010007d03881ac0b803b,0x177b171516af166515f21599154d150114dc1490143913c813b01374133812d4125611d9117510db106b101f0fe00f8a0f0c0e8c0dff0db50d760d120c870c3e0bbe0b4d0adc0a5e0a12097a093e08da08c2085108140794073006e4066605e805a90577050604c7047e041a039a034402e002ca028e0203019f011400b000570000) else (if page < 20 then (0x3ab1c0c38817e08003e41e80f104001fc0fa064017dd82bc15a0a404882325c07103700f806e02f01500a6fd17442500ac05400dc06002600463405702a006e027c6c5d105702a006e027d606870be02f014009d04882000fe07d01d8057ab1c0c38817c08e027010007d033013404001daa8027006802801355023803b01680ac04001d00d001b6016e0a004c824410ffc0f907883841b00d6067028013c091c680ae05600ec0577c07802b013c08003f81f40ca03b00f71027411a079827c13a09103d016807c03c00e7101fc0f907983b01c20dc0668274122084e203cc14809d04cf101f20f3070827c13a091f9079838416e09c04c82581237c08e02000fa05b01d808003bc40bf04d80fe07d02b810404de40e004e02480d40660320180039e00cc05601f40e6070036f0235787102fc17c04001fc0fa06e03601831a07101f80f005480b805974814409c04c0070031e40ae05102600d406603200b803174814409e04c00780315541580a204f024805802200f555051027813809201100780395541c00a805102480c0028aaa0e00570288124060017008ba007101fc0fc07802b814409e04902000fe07d03800c005a01e8003e81e80ca03c01800b4055780bb05802b414809d045d7f07e028813807c00e6b10700182d382a014409e014007be41e60e807082e38187102f817007f03f01f20f307803000fe07d0388198061abc2e20fe07e03cc0fe07d03880ec06fc083880f907982880c001c00c4001f40d806102a814009203c0107c839419a0c9056fc83d01ce0d806482e016f7004001f40e20650280124061ac42fc08003f81f40f406e02a013c07c037db06682ec13a0940467c839c19e0c905b82bfe41dc0e7067832416e0a6ba00a204c0062f808003e81cc0d803ce046af0b0038010007d02d015004001d00bcd80ce05701f00e006e032013007f4383c819809c03501980c804c00e6b107901a80cc06402d0152e9028813c09c00f0072f817007c83d81b00b804001f40e206e03580ec061e40a204f02600d40660320078031abc2fc0f203f81f40e206402f01680a804101f00ec06fe00bd05d81c005801caaa0f207802881380920380072aa83c81e00e005102480e0060f907903841760b7051027c132092,0x19be191718ce186a17f717b8176c16d2163815f91586153d14c014811403136b12e012a3124c11e91185112110b1105b0fce0f750f290eb90e6d0e070da10d480ce20c140bb10b5b0b0f0aea0a9e0a6209a1092108bb084b080f07b9075506c8067f063605e005ae056404d7046603f3039a034e02a902390185013c00d600700000) else (0x1c40548274132092048821003155038812c094047823009e01f00f007003001680a404001f00cf6a357871028207d038810406002d014d540e204b825811e08c010407803001780b404001f00cf101f80f005c02bc15a0a9aa81c40970478082030017808003e0190027101f20f207082440fa0209400e006e0300148090032007e205041fc0fc03f01c80e206c035019007803801800b4052019004801b8814107f02b015009e04902000fc07d03880c003dc407f03c815e0ad0490247880f907903c01c209203f01c003c018e204b823c04101800bc05202000f806401d7c04001f40d805502680f3b51abc38814104001f40e203e01800bc05bc40a081f40f0060020808003e01d00cf10282057020809804001900a79039819a0bc05682a4144091f907382dc1600a90526802b41520a2050027c124091e106682b41520a204f8248123da8d5e1c40a082000fa06601800b7880fe07e03e41e40f107082b815209f0490247e816c07c03b015008003a019e203f81f80f907903c41c209c04c8248123d00dda6362e8871025c12805702a00e206601f00e006002fe203e41e40af0548248123c408003e41e40f107082bc13e09c04c0248123c405782a8152092048f1015e0ad049024411fc407c83c01b00af05682a81500a0049024411dc407082bc15a0aa04f8248123c409b019c0ae03e0130067880e106c02e01600a904c8246aa02b007c03c01b80c005e02d015008003e01d00d0058015c403f81f4041e60e003001000211d05e02b415409103e81e80b803c01c00c804a014e201f40aa038012008003e01d8003f81f20f107083381920b70500278123c407702bc15a09d0490246000f9079038419a0bb04e82481230007c83c81e20ee06802b41440918003e41e40e1066827c1240910307e03801b40d405e028013a09a04a0246fc0f907903c41c20da05c027c12409104001fc0f403ebf05f01f20f207883841b40b804e824812208003f81f40f403e01e7101e409f04e82481237c04001f40e205b02680eef015a0aa0548244119c08d5e55408c01840b405401b808003200f00571025011802c01240600290100066e8071015e09d0488088032017b0054018008003781b40c205e02e013008203e01e0080032010007df00fe07d030813407602df206b03341760a004e8248123ac0d0e5d00e202f813a09204881fc0c205fd601c4077030012204e02000b8059ab83880dc049024409801c00c7101e20de06b033c1900af048813be41e40f1070837013e092048f0234383380fe05f02a7c83c81e20e106682bc144091f907903c41c20de0500274124091,0x1dd51d711ca31c231b6f1b181a8b1a3419d018ea184517ee177016e5168e16011583151f14bc1473141013ad133a12a2124011b510f4109d10050fbb0f710ed90e750e1e0dba0cf90cc90c8d0be80b840af90aa20a3109c0094f08d20820074706fd06a6065d05c3055204ec041303bc035902cc025901f30182011f00d300700000))) else (if page < 22 then (0x71010007f03d01c40ce03e014805ae802881380980490184043a2438817c07f03e41e40f1056828013e09204882000fa05c0178077880fe07903c015c0ac04c02000fa0700180063880f907882a4140099048eed0e203f81e40f005702b013008003e81c0060018e203c81e00af05682481231f04001f40d805c01d808003e01de2047c0fa074038818406002d01271015008003881b00ce03e01800a4048016e201f40e206102b80c005a02000f80640295500520190050026aa071010007d036017006002d014806402bac438817c08f02000fa06c03081700a802000ff57358df80e203e41e40920140078030010e203e41e40ad054827412409101671026c12e03380e006002f015005b880f605f02e015209f043eb10e2058023c08003081700a803e010007c033ac438812e08c03c80e2064030816806002f0150080032014b002000e206102e016c09e020ec05d82b41540a9048f101e40e606682b4152091e204d80ce05701c00bc02d2c03e81c407602f0168092000c205c02b80dc04001f00c8052000fa07403601700780380190090029c404001f40e805c012008003a019e202b412207d02e016c07c038012808003a019e201f40c205501c009004001f00c8053ab1c0c2f808003e81c40cc05c01deb10e204780c2054010007c034016e2038010007d030815c07c038013008003a019eac70303e81c40da066aa81c404e026010007d02e00c005202601000740320160057101f20e505802b415209204880b2aa07100fa06c02e00c005e02000f807402a00ae203fc1f20f2078824aaa046013003801800a404c02000c805802800ae203f81f20f203e80838814107f03c813c09d04c024810007e03e80f807003001680a403c010e204b825812803e81e00e003e01c00c005e02d0148060021c40be04b825812804001f80fa07001f00c005e02d0148070032010e203e41e40f105682a41240910145f010007d03d01840aa03cb002000c205c02b808003e019e201f40f0071030816c082030017808003f7403880f204e824803c010bf01c407c83c813209201400780217009704a01780ae056823010007103380f806e03001780a6e0080038819c0a003001780a6000c2057028013c06e02000c805388080030815c0a003e0130080032014e046af0e204781c009e03081680a802000f803aaa071010006102e015c07802f016808003a01900a71023208003e81c40b802f016808003bc407002000fa06102a814004001d00c8052aa071015807d03080c005e02d010007c03a014e203e41e409d04c82481237c03e81e80e806c03080f3880f9079027c132092048f0235784600c205a01b808003e01900a7d030816c07c03b015008003e016,0x1ee31e721e191d3e1ca61c4f1ba81b511ae01a6f19e41959191a188d17f317db176816f71686162f159514d41470142713d01379132212b2123511c4112c10ae103b0fc80f300ee40e230db20d180cce0c340bea0b040a45096c08fb08a4084007b5075c06e9062a05c6055604d8043e03970319028e01f4019d014600ef006f0000) else (if page < 23 then (0x7101f20f207002440fa029ba41c407c83c81380920488078038018e203e41e40ae04e024812202e00f007003155038804101e00bc05201f00cf020e203c015c09c03e81c00c204101700678814107903c01780ae04f0274118080038018407c02e0100067880f907903c01c009c04881f40e0061013008003c018ba01c407c83c812409100f0063880e003e81840ae041013008003bc083880f907b03c01c00ae04e01f40e0066030810406002f014808003e0180085f01e00e004e02000fa07303800f3880f907903c015c09c04881f40e006101700800317009704a01780ae0568290122080038819c07c03701800bc053c407c83c81c00ae04e82481220800388180060018e203e41e40e0057027012206002080b8042018ba01c407c83c81c0092048818003c018e205f023809c04001f40c20250100076aa04a0070030014809803200a0037102f816009404601f20f604001f40e206102d80e006002f0148080033c08cba1c407c827411807d03881840b405402080a404c019e202f013a08c03f01f40f007103501980c806102a010406002f013007c0334105e0274118080030815c07c037010007c0337008c03e41ec0c005c02000ea07103601840ba04101e00dc06001f00cf902b014409c04901a80cc06401600738817c0b004b810007d03881840aa03e01780a4040019f2056028813006a03301900580189401c40ce04101b80a4049c404001f40e205c02080c005a02000eeb034382bc14009d048822009c04cf004f02600e00610208087880f206e02b014009d04c025c12409102600b0038018e203c015e09103e81c40cc06102080b405201ce203e81f20f2056024411007d03a01c40d8068030813806002c0100070035c40a083fc1e40dc056027413009204601e80e406e03601ac0c205a02a013809803e01e00b005402000a4b021804c01e00c005a024011807002000af2078028813809203801a80cc06400e50417809d04d023010007d03980f00700320127101f20f204881f40812e03881b807c03701780a401de20cd054828814009f0490247880e805c02c01520a60500274124091d6207d036819809bac438810007f03e41e40f1077833815c07d03a819be41e40f1070833c15a0a2048f4037687102000fe07c83c81e20ef06701f40f406e03601980b804f026812405e02900471010007f03d01c40ce02f01480880420100024001fc0f407103380f806e02f01480935887101f20f204901f80c17e03880f9079024812202c0145f80e203e41e40ad0490244051f40e206501e00e00640300148098029c408003fc1f20f5079033c12407ed621c407c83c81e20e104f824812208003f81f40d805c0278124032008e203f01f20f607903c01c20de066830015c0a8050027c1240910306382b81500a78003f01c20cf06602f817609f04e0247880b0057828013e08e043f101f80f907903c01c20cd06002a414009d0490247880ff07c83c81c2092e203e41e40e106682bc13a092048fd03d01d00d803c01c00c806002d012008403bc407903c41600af050027410007d03d01b00ca05e01c00b404801f00b7101e20cf0578280124091eac70307f02000fa06c03301900bc04f02680f807602d,0x2483242c23ac232122bb222e216220b0204a1fd91ed71e661dc11cf51c501bb81b381aba1a47196118a017ad1715162f15b215001490143913bb134812f2124011a810b50f670edc0e5f0dc70d7d0d190cb60c380bf90b520aef09d3093b08be086507ff0799071d06ac05c404eb04bc043e03e7034202f8028701f1010b00b40000) else (0xe203e41e40f005d82b813a09104001fc0fa07a02080f807803b01c00dc060029e203e41e40f0057024410007e03e80c0053c407c83c812207d0148063b51abc38807d03d81b80cc04902080c005e029e203e41e40f1077838419c0b005702b413e092033813c09203801800bc0537c03e81e80ca05c02680f3e81e80dc06b027813407c03b01800bc04dc40a083e41e40f1070826012208003f81f40dc018f0056027813807002080b0043cfc1fc0f207801f80e1e00ae04f02700e004101700875881a80cc064ba01c407c83c813809102080840317e0be05c01fc0f0070830014008003f81f40e206b02080ec061c407c83c81e20af04e82440fa065026812406002d014eda35787101f20f2078838415e09d04881f40d604f026812406002d0125540e205040d804d02480f007003001680a7ab1ac43880f907903c415e09d04882000fe07d033013c09a049014f5638185041fc08003f81f40bc04f02680f8077c407c83c81e20e1056828013a092048f101f20f207082b813a09104001f40e2030017807c031c40a083f815c08003f81f40e203e01800bc04201ffe078026010207d0208063ab1c0c38817e07f03c010007d03380fb8817e05782a812208003f81e807c027,0xe3c0d3c0cb10c5a0bc00acd0a7609ed094808e5089908360804079106c50613052b049e03c3032902ab01f9015400fe007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1497 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8485 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000002050000000000000800400020020001a4000000000000025981020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8486 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8486 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8486 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8486 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8486 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8486 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8486 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8486 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8486 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8486 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8486 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8486 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8486 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8486 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8486 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8486 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8486 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8486 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8486 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8486 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8486 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8486 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8486 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 25, refAt (1472+i.val)<8486 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1497) : refAt i<8486 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8486, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1497) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8486, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1497
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48702dac123c0b6b057702dac14440b6b009102dac04dc0b6b009b02dac092c0b6b057302dac0c540b6b030d02dac0c240b6b030b02dac00fc0b6b071f02dac1c640b6b047702dac1c240b6b089102dac218c0b6b05b5038d413960aea04e5808d81396166a04e582b881396010a04e5824381396091e04e582bb813960a2204e5804881396026e04e5809681396013604e585bf81396000604e580f681396045604e5853981396048a04e5812581396121e04e582b981396165204e585158139604e204e582f881396122204e583f0813960af204e581318139600ee04e582b5813960cc204e5838b8139604c204e583ef8139604ee04e5825381396129e0a0481dac2cd4076b057101dac15d4076b008501dac121c076b048f01dac15dc076b051101dac0244076b012d01dac027c076b009b01dac243c076b072901dac2dfc076b0a7301dac2eb4076b003901dac0184076b094901dac1554076b055901dac1574076b000301dac08ac076b003301dac0914076b0b0b01dac0994076b027f01dac15cc076b04d901dac2c84076b035301dac0c6c076b056701dac00fc076b01c501dac2564076b0a0701dac28a4076b0b1101dac15f4076b026101dac0d84076b094701dac21dc076b048301dac02040fbd006185bf801860006006181158018614e60061859a80186175a0061801980186048a00618394801861616006182b8801860aea0061804280186091e0061813f801860aee00618510801861716006185168018612be0061813c80186027e006181d6801860746006181dc80186077e0061801f80186009e006184998018600c20896813cc2cd404f30729013cc08dc04f30b7f013cc29cc04f30bad013cc00cc04f30a9f013cc155404f30559013cc157404f30573013cc2c2c04f30a21013cc091404f30003013cc08ac04f3027f013cc15dc04f30a2d013cc257c04f30a31013cc280404f30263013cc2e2c04f3023d013cc092c04f30571013cc15d404f30085013cc121c04f30511013cc123c04f304d9013cc024404f30095013cc026c04f3012d013cc04dc04f30aad013cc212404f3011b013cc23bc04f30077013cc01e404f30a23013cc15e404f30717013cc139404f308ed013cc15ac04f309e9013cc08e404f304d5013cc097404f3094f013cc1fac04f306e1013cc001404f3056702be4000e16fe000385398000e166a000385d68000e00660003801c8000e0e52000385858000e000602798033809e600da02798039809e6001602798535809e606760279851080e6a0017034d0005c2884074d0003859a8000e0e52000385bf8000e1616000385398000e175a0003801c8000e0066000381b58000e047a000381228000e0496000382b88000e0aea000380428000e090e000382bb8000e0a22000382478000e121e000380488000e04f20003804e8000e025a0003809b8000e14d60003853d8000e00160003800180ed6067603b5823b80ed6123a03b5838480ed6128a0b388001c243c000707290001c2524000705550001c15640007055d0001c1584000705650001c15d40007011b0001c29ac000705710001c0214000704870001c123c000705770001c1444000700910001c04dc0007012d0001c0454000700a30001c02740007009b0001c092c000708370001c2e5c0007060b0001c2e6c00070b510001c159c000704770001c03ec0007083f0001c1adc0007070f0001c158c00070a710001c26640007024d0001c25040007055f0001c2e040007000301dac156c13f1000b82ba8002e166a000b83948002e16fe000b85858002e175a000b811e8002e14e6000b801c8002e0066000b81b58002e04f2000b85358002e14f6000b808d8002e0ae2000b80428002e090e000b82478002e0aee000b82888002e0122000b80968002e0146000b804e8002e0136000b81228002e04fe000b811b8002e121e000b85108002e153e000b85848002e13ca000b82aa8002e0ab2000b82ae8002e0ac2000b829d8002e076a000b84bf8002e0736000b823b8002e12a2000b83878002e14e2000b800581a920a770565029dc15d40a77011b029dc15c40a770085029dc121c0a77048f029dc15dc0a770511029dc02440a770137029dc04b40a770115029dc09fc0a770b97029dc182c0a770b9b029dc162c0a7700f9029dc287c0a770a65029dc23c40a77065d029dc26240a770261029dc165c0a770263029dc078c0a750a7b82b8829ee0aea0a7b8042829ee090e0a7b8247829ee0aee0a7b8288829ee06d60a7b8048829ee0e520a7b8487829ee0ade0a7b8556829ee12920a7b81b7829ee06860a7b82aa829ee14f60b1582ac82c560aca0b1582b081572155b02370556c2884155b0aad01d140dae0e52036b809f80dae0286036b81b780dae144203d0813cc2dfc04f30a73013cc2cd404f30bad013cc00e404f30729013cc2c2c04f3024b013cc15c404f30575013cc021404f30487013cc15dc04f30511013cc123c04f3090f013cc15cc04f30091013cc026c04f3012d013cc04dc04f30baf013cc046c04f30bb1013cc252404f30555013cc156404f3055d013cc158404f30565013cc179c04f3027901b5c0dac162b034d058ac15e4162b003f058ac1c7c162b0719058ac161c162b07170371409e6121e0279859a809e60e52027985bf809e614e6027985d6809e60072027985d8809e61292027982aa809e60ab2027982ae809e60ac2027982b2809e60aea027985d7809e60236027982b8809e6010a02798243809e6091e027982bb809e60a2202798048809e6026e02798096809e6022a02798019809e6048a02798585809e604ca02798125809e604fe0279841b809e6172e02798305809e61736027982b3809e60ac6027982af809e60ab6027982d4809e60aae02798083809e60a82027984c7809e60be2027983f0809e604c6027982bc809e604f20b15830482c56162a0bb384e882ece01f2058a85d8c15d417630baf05d8c046c17630b3505d8c15c41763008505d8c121c1763048f05d8c2ec40aed) (ReplayFast.packedGroup 4 0x1fb0bad007ec2dfc01fb0a73007ec091401fb0003007ec2cd401fb0729007ec15cc01fb04d9007ec2c2c01fb0033007ec00e401fb0061007ec06bc01fb013f007ec0c6c01fb0959007ec243c01fb0949007ec155401fb0559007ec157401fb0265007ec2c8401fb0567007ec15f401fb0005007ec15dc01fb027f007ec08ac01fb0a29007ec071401fb0b11007ec0d8401fb035b007ec281c01fb0261007ec15c401fb0353007ec00fc01fb0371007ec15bc01fb057b007ec158401fb0565007ec179c01fb01ed007ec15d401fb0085007ec121c01fb01a7007ec28ac01fb0271007ec2ea401fb0bab007ec2c9c01fb0ba5007ec03f412a901af8487806be166a01af8394806be16fe01af8539806be175a01af801c806be00c201af84a4806be0aaa01af82ac806be0aba01af82b0806be000601af80f6806be045601af8139806be006601af8122806be161601af82b8806be0aea01af8042806be090e01af82bb806be0a2201af8247806be0ae601af826c806be04f601af8048806be012a01af804d806be025a01af809b806be076a01af808d806be09ca01af82da806be038a01af84ac806be140e01af8512806be030201af8130806be03fe01af83ef806be0eb201af8289806be090a01af8241806be04ee01af812e806be047601af80d7819760fd6065d83c181976000a065d8135819761252034482dac15c40b6b057502dac02140b6b))
def a0 : List (Nat × Nat) := [(1,0x7101f20f207802440fa029), (5,0x3880f207802b812409103800b803c01c), (48,0x1c407c83c815c09d04881f4060029), (126,0x1c407c83c815c0ad04881f4060029), (215,0x1c407c83c815c09104001f4060029), (316,0x1c407c83c813a09104001f4060029), (437,0x3880fe07903c012208103e810403c01c), (669,0x34387101fc0f207803841980a004882000fe07d0388190082030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x831007ec099c01fb0539007ec0fe401fb0597007ec2d5401fb08fb048f403b60af200ed82f3803b6128200ed8304803b608d600ed85418166a01770571005dc09ec01770059005dc004c01770033005dc15d401770085005dc121c0177048f005dc15dc01770511005dc02440177012d005dc026401770095005dc158401770565005dc137401770657005dc02ec01db03fd0076c25bc01db0b550076c23dc01db072f0453402ee08ea00bb8124802ee006600bb82b8802ee0aea00bb8042802ee090e00bb8247802ee0aee00bb8288802ee012200bb8096802ee013e00bb804c802ee012a00bb82b0802ee0aca00bb826e802ee04f600bb8487802ee0ae600bb8311802ee154200bb85aa802ee123e00bb82b3802ee0ac600bb82af802ee13ea00bb82ce802ee0aa600bb8058802ee0afa00bb8059802ee0b1600bb8056802ee126a00bb82cb802ee11be00bb800881542016700d70059c03e40ef900b182b8802c6002600b18019802c60e5200b18243802c6019e00b18400802c612f600b18235802c60b120a748056c15dc015b082f0056c243c015b05730056c26a4015b05390056c267409fd008d82b8802360026008d804c80236012a008d82bb8023609ba008d82ba8023607da008d82d48023616aa008d847d8023611ee008d82af80236123e008d82b38158a00b30571002cc15d400b30085002cc121c00b3048f002cc15dc00b30511002cc024400b3012d002cc028400b3009f002cc026400b3090f002cc0b3400b302d1002cc0b1400b302cf002cc266c00b30037002cc15e400b30aa1002cc169400b3055b002cc157c00b30563002cc159c00b306e1002cc0164011b00610046c1cac011b051d0046c2b04011b06130046c034c011b05f90046c247c011b00830455401860aea00618247801860aee0061803f801860102006182fb80186154a091e802cc243c00b3099b002cc169400b3055b002cc157c00b30563002cc159c00b306e1002cc0b4400b30579002cc00dc00b302c5002cc15c400b30575002cc021400b30487002cc123c00b30577002cc144400b30091002cc04b400b30115002cc026400b304dd002cc1ca400b30573002cc01d400b30045002cc2b0400b30abb002cc098400b300d3002cc14a400b308e3002cc247c00b30abf002cc0b2c00b300dd002cc08fc00b30083002cc01fc00b30551002cc1e8c00b305f9002cc016c00b304c1002cc182400b30853002cc13b400b30535002cc095400b3022503bd4000e166a000383948000e121e000385bf8000e14e6000385858000e175a0003811e8000e0072000380198000e0006005981158016600b2006180368018600c2008d85358023611ba008d8046802b61492098e8046c243c011b00030046c2dfc011b00610046c280c011b0a730046c0914011b0b350046c1ca4011b0b030046c2c2c011b0a6b0046c0164011b006d0046c0234015b022b0056c2eb4015b00330056c15c4015b05750056c0214015b02370056c15cc015b0a210056c2a7c015b0a010056c0e8c015b03950056c0e74015b03970056c28c4015b05a70056c098c015b05790056c0e4c015b055b0056c157c015b05630056c159c015b06e10056c2e3c015b04990056c0104015b01190056c042c015b00ed0056c02a4015b085b04ad40186166a0061802c8018600da006185bf8018614e6006180468018600ce006180018018603da0061811580186175a0061801980186007200618122801860e52006185858018604ca006182b8801860aea006180428018604fe006182b98018609b200618487801860aee00618030802b6129200ad81a9802b6061a00ad8199802b60aaa00ad808d802b6038a00ad84ac802b6140e00ad8514802b6162200ad8515802b60b5200ad81a2802b604c200ad81a3802b6069200ad8138802b60abe00ad8002802b60ac600ad82b3802b6162e00ad8596802b6008200ad808c802b601da00ad8054802b610b6054e8030c288400c30b8b01c84016616fe005980018016604560059853980166166a005985d68016600660059801c80166047a00598394801661616005980308016601fa0059809f8016600b200ad852480c6a00b30b7f002cc099400b30b35002cc1ca400b300fd002cc04fc00b30b21002cc159c00b30563002cc157c00b3055b002cc2c2c00b3056f002cc24c400b30569002cc243c00b30003002cc018400b30a03002cc29cc00b30245002cc2c0c00b30a6b002cc08ac00b30bad002cc00cc00b3024b002cc15c400b30575002cc021400b30487002cc123c00b30237002cc15dc00b30573002cc288400b30a9f002cc280400b303a3002cc28c400b303bf002cc0ee400b30555002cc098c00b30477002cc0ecc00b30559002cc001400b300bb002cc2e5400b3055d002cc158400b30565002cc2e4c00b30955002cc010400b300ed002cc1bec00b300a9002cc0164015b007d0056c02b4016307e50058c1f8c016309150058c1bfc01630a3f0058c0334016300b30058c02c4035f007f00d7c0204035f085d0453403f6121e00fd8001803f616fe00fd8030803f6140600fd8539803f6048a00fd859a803f60e5200fd8581803f6161600fd8535803f6045600fd85d6803f6006600fd801c803f6047a00fd82b8803f60aea00fd8042803f6090e00fd82bb803f60a2200fd8247803f60ae600fd8048803f604f200fd8524803f6061200fd8185803f6146200fd8188803f6138a00fd807f803f61722030e8030c2dfc00c300030030c08ac00c30a730030c2cd400c30bad0030c00cc00c300390030c091400c307290030c2c2c00c302650030c092c00c305710030c15d400c300850030c09fc00c305730030c136400c3090f0030c15dc00c30061007ec252401fb0555007ec156401fb055d007ec06bc01fb013f007ec2c8401fb0353007ec0c6c01fb0567007ec00fc01fb01c5007ec256401fb0a29007ec2c4401fb0563007ec15f401fb0361007ec157c01fb0005007ec156c01fb00fd00ffc0d0c03ff09f900ffc017c1265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd8050803f6002600fd8312803f600f600fd8250803f60af200fd8019803f6025a00fd804f803f60aca00fd8140803f609ba00fd8487803f60c4600fd8550803f60bf200fd85aa803f6016600fd8453803f6123e00fd82c5803f60c2600fd837a803f60a3a00fd8008803f6049a00fd802a803f60b2e00fd8419803f616ae00fd8417803f604d204fe805dc15c401770575005dc021401770487005dc123c01770577005dc144401770091005dc02640177027b005dc016401770033005dc23ac01770095005dc158401770565005dc13740177090f005dc11d401770045005dc010c017700bb007ec128c01fb027d007ec020c01fb011d007ec047c01fb0809007ec217c01fb0263007ec03b401fb) (ReplayFast.packedGroup 2 0x1fb0571007ec004c01fb0033007ec15d401fb0085007ec121c01fb048f007ec15dc01fb0511007ec024401fb012d007ec026401fb0095007ec159401fb04dd007ec195c01fb00fd0085c0ff40217096f0085c2d54021708f70085c1cbc114d00fd82b8803f60aea00fd8042803f6090e00fd8247803f60aee00fd8288803f60122))))
def a1 : List (Nat × Nat) := [(1,0x3880f907902440fa029), (44,0x7101fe0f2078038015c0a804f027413008c04001f40f004101800a003e018), (48,0xd621c40be04d823c08003e81840b4038015809804001f), (70,0x17e438814107002b815009d046020007c02e014008003e019), (86,0x1c407f83e41e40cf066832415a0a6), (88,0x2bf071025c11e08c018409204101800bc03e019), (89,0x5f010007d03d01c40c204d), (93,0xcba1c407f83e41e40f007002b815a0a804f027413008c04001f408203001780a004e01f), (118,0x35784601e40e003901a80cc06402d00dc04402000f8064014006), (126,0x1a1c3880ff07903c01c00ae05682a013a09804602000fa07a03c010406002f014009803e019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd8247803f60aee00fd8288803f6012200fd804c803f611ee00fd804a803f611f600fd8096803f6022a00fd8074803f60ae600fd826c803f60dc200fd856c803f6132200fd855d803f616a60868805dc15d401770571005dc004c01770b35005dc021401770033005dc121c0177048f005dc15dc01770511005dc024401770099005dc23dc01770095005dc23ec01770729005dc000c01770b1f005dc15640177055d005dc158401770565005dc23ac01770573005dc08840177090f005dc11d401770043005dc0114017700bb007ec128c01fb027d007ec020c01fb011d007ec202401fb085f007ec2afc01fb00ed007ec098c01fb0597007ec099c01fb05390418402ee0ae200bb8022802ee0aea00bb8009802ee166a00bb8042802ee006600bb8243802ee091e00bb82bb802ee0a2200bb8048802ee013200bb847b802ee012a00bb847d802ee0e5200bb8001802ee163e00bb82ac802ee0aba00bb82b0802ee025a00bb808a802ee01d200bb82b9802ee09b200bb8059802ee0bf200bb805d803f602ba00fd82c5803f60dc200fd8571803f615b200fd84c8803f6157600fd85a9821a201770475005dc092401770575005dc15c401770013005dc021401770033005dc0264017708f7005dc0254017708fb005dc1ca401770b1f005dc15640177055d005dc15840177009f005dc15dc017704dd005dc15cc017704d9005dc243c01770b55005dc247c01770567005dc162c01770563005dc157c0177055b005dc22ec017705a7005dc167401770553005dc02c40177057d005dc084c01770151005dc21b401770935005dc1344017704d3005dc268401770781005dc07bc09d9008d82b8802360026008d859a802360aea008d804280236090e008d8247802360aee008d8288802360122008d808a802360142008d8312802361186008d82ae802360ac2008d82b2802360bce008d803080236011a00bb8218802ee0b3600bb8217802ee0af200bb8495802ee01f600bb8301802ee0f7e00bb824e802ee093e007a8046c230c011b055d0046c1584011b05650046c00cc011b05710046c15d4011b00850046c121c011b048f0046c15dc011b05110046c0244011b04dd0046c1ca4011b0a210046c01d4011b0b750046c08cc011b015d0046c18dc0855007582ba801d60ae200758009801d6010a00758019801d6090e00758247801d60aee00758288801d601220075804c801d611ee00758096801d6022a00758050801d6013a0075804a801d60c4a0075807d801d60e1a00758385801d6133200758541801d6115e00758404801d60af200758495801d601c60075830181eea00c305710030c004c00c30b350030c00cc00c300e90030c026400c300950030c15dc00c304dd0030c000c00c307290030c15d400c300850030c2c7c00c3040d0030c16a400c308fb0030c23dc00c3055f0030c158c00c305670030c247c00c30ad90030c2d5400c300d70030c05740815005b802c8016e166a005b83948016e1512005b80468016e00b600618030801d6006e007585b280bd200c305750030c2cd400c305710030c021400c304870030c123c00c305770030c144400c300910030c04b400c3009d0030c247400c307090030c013c00c3090f0030c1ca400c30a890030c266c00c305550030c156400c3055d0030c158400c305650030c179c00c300a30030c028400c3009f0030c189400c30061003ac0bd400eb02ff003ac25f400eb0579003ac161c00eb072f003ac1b8c00eb0045003ac2b7400eb06f1003ac265400eb0027003ac00a400eb06fd003ac14cc00eb047d003ac047c00eb09250453401860aea0061859a801860ae20061804280186090e00618247801860aee006182888018601220061809680186013a0061848e801860e120061802780186013e0061804c801860e52006185108018604820061811b8018604f6006185b28018615420061807d80186159a0061843e8018613320061843f80186107e006183b48018609060061823e801860b5e0061830e801860e220061842581f6a00b70b35002dc1ca400b70a89002dc016400b7008d002dc243c00b7099b002dc15c400b70575002dc021400b70487002dc123c00b70577002dc144400b70091002dc04b400b700a1002dc027c00b70099002dc15cc00b70221002dc136400b7027b002dc0b6c00b702dd002dc0b7c00b705a7002dc00dc00b70aa1002dc15e400b7055b002dc157c00b70563002dc159c00b706e1002dc016c00c30061003ac1cac00eb051d003ac2b0400eb0613003ac034c00eb05f9003ac247c00eb008304554016e121e005b84cd8016e0b4e005b82ad8016e0abe005b82b18016e0ace005b83708016e05be005b82bc8016e006e005b82b88016e0aea005b80428016e090e005b82478016e0aee005b82888016e0122005b80968016e022a005b804c8016e0ae6005b80e38016e09ba005b83948016e1442005b81208016e0de6005b81248016e00ea005b80228016e0362005b85608016e1576005b81308016e01ae005b80698016e0a52005b85a18016e123e005b855f8016e02c2005b806e8016e047e005b80418016e00fe005b82a88016e0f46005b82fc8016e00b600bb811c802ee167a0b4c8046c243c011b099b0046c1554011b05710046c15d4011b00850046c121c011b048f0046c15dc011b05110046c0244011b012d0046c0274011b00990046c09fc011b02e50046c0b9c011b05a90046c0b64011b00370046c157c011b00fb0046c1c2c011b05630046c1a04011b087f0046c22ac011b091f02b340166166a00598394801661442005985448016600060059812780166163a005980ad8016615be0059802c802360286008d80a280ff200b30559002cc157400b30561002cc15c400b30575002cc021400b30487002cc15dc00b30511002cc123c00b3027b002cc024400b30099002cc027c00b300590046c00cc011b008d005dc02ec01fb00fd0085c09f4021700810085c020c0217051d0085c2024021702710085c098c1061) (ReplayFast.packedGroup 3 0x5770070c144401c300910070c028401c300130070c189401c3007b0070c00cc01c3012d0070c045401c3009f0070c026401c300950070c03f401c3072b0070c041401c3049d0070c01fc01c307bd0070c202401c300e10071c038c035f07df00d7c1214111900fd82ba803f6091e00fd859a803f60ae200fd8042803f6090e00fd82bb803f60a2200fd8048803f6025a00fd82fc803f6016600fd804f803f6021600fd8050803f6002600fd8312803f600f600fd8250803f60af200fd8019803f6012a00fd847d803f60ae600fd8110803f6050200fd826e803f604f600fd807e806be16ae01af80ae8162a021700550085c04040a3900fd82ba803f60ae200fd8009803f6010a00fd8019803f6090e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8001802ee163e00bb82ac802ee0aba00bb82b0802ee006600bb82b8802ee0aea00bb8042802ee090e00bb8247802ee0aee00bb8288802ee012200bb804f802ee013200bb805d8038601c200e3813e8038e010200e380418038e0a3a00e384048038e04e200e38131820c201c30b350070c15c401c305750070c021401c304870070c123c01c3) (ReplayFast.packedGroup 0 0xbb859a802ee0e52))))
def a2 : List (Nat × Nat) := [(44,0x1c407f83e41e40f007002b815a09d04881f406001f), (45,0x3880ff07c83c81e00e0057027412208003e80c003e018), (48,0x7102820f9079038015c0ac04e824410007d01700b003e019), (58,0x35787101e408003e81c40c204101800b403e019), (70,0x7101f20f2078038015c0ac04e824410007d01800b803e019), (93,0x3880ff07c83c81c00ae056027412208003e81c40c203001780b003e019), (133,0x9701c40d603e01d80c005e026)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe382ba8038e010a00e382478038e04fe00e382bb8038e01f600e383868038e10fa00e384cc8038e0d0200e3843f8038e0ff200e382bc8038e0c1208a68070c2cd401c300590070c15c401c305750070c021401c304870070c123c01c305770070c144401c300910070c016c01c307290070c2a2401c30a210070c027401c3009f0070c04b401c3008d0070c02ec01c300e90070c028401c300950070c08dc01c30a9f0070c15cc01c301c70070c088401c300030070c09fc01c304d90070c243c01c306f30070c0e6401c3039b0070c169c01c308bd0070c0dd401c3003d0070c156c01c309c70070c157c01c305630070c159c01c300e10071c1cac01c701050071c011401c70a3f0071c093401c700810071c014c01c706f50071c2a9401c700b30071c08d401c7091f0071c0e5401c700d10071c1ab401c7015d0071c2b5401c703970071c038c01df023b0077c005401df01b10077c19b401df01910077c143c01df017b0077c074c0f1d00e382428038e04f600e382f48038e100200e3810980e4a01c30b350070c1ca401c302370070c2a7c01c305a70070c156c01c3055f0070c158c01c305670070c1b8401c30a210070c0e7401c305790070c00f401c305710070c15d401c300850070c121c01c3048f0070c15dc01c305110070c024401c3012d0070c045401c300950070c090401c30ac10070c2aec01c300d70070c034c01c300d10070c14a401c303950070c238c01c3091f0070c057401c307f90070c1ce401c304850070c08e401c3022f0070c21a401c30a870070c268401c30b9b0070c09f401c300830070c13b401c30b3f0070c24d401c300ef01c9402ee025a00bb804a802ee0e5200bb811b802ee153e00bb82aa802ee144200bb8120802ee0aea00bb8247802ee04fe00bb82bb802ee0ae200bb81d2802ee001600bb81c8802ee0b5200bb801e802ee01f600bb8386802ee0abe00bb8340802ee10fe00bb83fc802ee0ac600bb848f8159a011b05750046c123c011b090f0046c0adc011b02b30046c0ac4011b05ef0046c21f4011b091d04c54016e166a005b82b88016e0aea005b80428016e090e005b82478016e0aee005b82888016e0122005b80968016e022a005b80748016e0142005b804f8016e012a005b83948016e046e005b802c8016e153e005b826e8016e1442005b85448016e0006005b84878016e049e005b80ad8016e15be005b81c28016e06fa005b82d28016e055e005b81c38016e007a005b82ad8016e0abe005b82b18016e0ace005b802d80236011a00bb8134802ee0e5600bb851f802ee049a00bb8040802ee154a00bb8059802ee123e00bb81c0802ee01a200bb8419802ee15aa00bb827f802ee105e03828046c15d4011b05710046c0214011b04870046c123c011b05770046c1444011b00910046c027c011b010b0046c1b84011b03890046c15e4011b003d0046c04b4011b01150046c03a4011b00a10046c1ca4011b090f0046c2b04011b0abb0046c2e6c011b00d70046c034c011b00d10046c14a4011b02670046c17e4011b03810046c247c011b03830046c14e4011b027d0046c031c011b06c10046c20c4011b07d90046c14d4011b00c30046c24d406fd005b83708016e0712005b82bc8016e0aea005b82b88016e0492005b80228016e1582005b855d8016e01ae005b80698016e01a2005b82948016e0702005b848f8016e0706005b83fc8016e015a005b82428016e06fe005b84348016e0186005b84d28264200b30b35002cc1ca400b30a89002cc15c400b30575002cc021400b30487002cc15dc00b30511002cc123c00b3090f002cc016400b7005b0046c050c011b01450046c10bc011b02f50046c106c011b09830046c00cc011b00930046c0254011b00990046c0274011b009f053c4016e00b2005b81408016e166a005b83948016e1512005b80018016e0ae2005b82ba8016e010a005b82438016e0aee005b82888016e091e005b84878016e0122005b804a8016e0132005b804e8016e013e005b802d802360066008d8046802ee017600e1853c8038601c200e3830f8260a01c305710070c15d401c300850070c121c01c3048f0070c15dc01c305110070c024401c300a10070c027c01c300130070c013c01c30add0070c04b401c3009d0070c247401c307090070c00cc01c300950070c026401c30a790070c23ac01c300a30070c090401c307290070c08dc01c306250070c23ec01c308f70070c038401c700fd0071c038c021f007b0087c241c021f04a10087c043c035f05b700d7c11cc035f06ff059d4038e0ae200e3823a8038e008600e2807ec15d401fb0571007ec22ac01fb0533007ec239401fb04a3007ec1b8c01fb057902c34038e0ae200e380098038e025a00e3804a8038e0aee00e3826e8038e0aea00e382478038e046e00e384878038e0c4a00e3811f8038e08ce00e382c48038e0aa600e382ce8038e0aaa00e382ac8038e0aba00e382b08038e0aca00e380768038e133200e384e98038e02ba00e3859b8038e090200e3823e8038e0b5605da8070c15c401c305750070c021401c304870070c123c01c305770070c144401c300910070c028401c3009f0070c004c01c3004f0070c2b7401c3012d0070c027401c3091d0070c1c2401c300330070c026401c300950070c03ec01c3070d0070c1c2c01c30acd0070c266401c3083f0070c152c01c307b30070c225401c3047d0070c1cec01c305ad03f4402ee00b200bb802d802ee011a00bb8140802ee017600e1830f8106a01770b35005dc1ca401770003005dc2c7c01770559005dc157401770561005dc159401770059005dc016c0177008d005dc15c401770013005dc00cc01770575005dc021401770487005dc123c01770577005dc144401770091005dc03a401770099005dc0254017704dd005dc23ec017708f7005dc02ec01c3041f0070c15e401c305870070c1cbc01c30a830070c240c01c308a70070c08e401c308090070c2a8c01c30b550070c08fc01c302610070c05840f49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3c30062c166c018b087d0062c15e41255002382ba8008e0ae2002380428008e090e002382478008e0aee002382888008e0122002380968008e013a0023848e8008e0e12002380278008e01d2002380518008e01420023804f8008e0bce002383948008e04fe0023801e8008e01c6002381e58008e0af2002382c38008e0e5e002383718008e008a0023856e8008e147e002384998008e0a3a002383788008e002a002381dd8008e04e2002380778008e023e002380688008e0d02002382998008e01fe0023824b8008e004600c5850a80316018a07e68077c116401df05750077c123c01df08a70077c229401df0aa50077c14d401df027d04184038e007a00e380968038e013e00e3804a8038e0ae2) (ReplayFast.packedGroup 2 0x470b350011c1ca4004702370011c016400470a9f0011c1554004705590011c1574004705610011c1594004705e70011c288400470a890011c15c4004705750011c0214004704870011c15dc004705110011c123c004700910011c02740047009f0011c04b40047005b0011c0234004700bb0011c0384004700230062c0f04018b))))
def a3 : List (Nat × Nat) := [(17,0xe203fc1f20f2078038015c09d04882000fa030), (44,0xe203fc1f20f2078038015c09d04881f406001f), (70,0xe205f025c12c07903c015c0ac04f026010007d01f00c003c018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f83488043e154a010f843f8043e10d2010f84a48043e0102010f81378043e01ea010f807c8043e0e56010f84c98043e1736010f80af8043e0ace010f841a8043e0ac6010f82d28043e0abe055a807ec15dc01fb04db007ec2cd401fb0729007ec000c01fb0b1f007ec156401fb055d007ec158401fb0565007ec09ec01fb0143007ec038c01fb0623007ec00dc01fb0aa1007ec15c401fb0575007ec021401fb0487007ec123c01fb0511007ec024401fb012d007ec027c01fb0097007ec15cc01fb04d9007ec243c01fb00af007ec247c01fb08a7007ec159c01fb0563007ec157c01fb055b007ec155c01fb00ef007ec252401fb09cd007ec169401fb014d007ec069401fb04c3007ec2adc01fb0839007ec20b401fb0617007ec1b6c01fb0199050e403be0aea00ef8247803be0aee00ef82b8803be01b200ef8389803be109e00ef82bc803be090a00ef8560803be0fbe00ef804081caa015f05730057c2cd4015f01430057c038c015f06230057c00dc015f0aaf0057c0884015f027b0057c2a84015f02430057c15c4015f05750057c0214015f04870057c123c015f05770057c1444015f00910057c04b4015f00a10057c0264015f00030057c1ca4015f090f0057c0374015f08ab0057c006c015f05510057c020c015f007f0057c007c015f00210057c2b3c015f02350057c0044015f000f0057c02cc015f09490057c01dc015f05670057c165c015f058b0057c158c015f015f0057c077c015f055f0057c1754015f055b0057c06940b49007782ba801de091e00778096801de0bf200778059801de0922007782bc801de022a0077804f801de0ae60077826c801de0ae200778370801de132200778309801de1576007784c6801de10a600778085801de0f760077812e801de0ee60077803b802be018600af8057803be0f0e08508071c2cd401c705710071c15d401c700850071c121c01c7048f0071c15dc01c705110071c050c01c700910071c04b401c700a10071c026401c700970071c000c01c707290071c09fc01c702370071c189401c708c30071c157401c705610071c159401c700e30077c26dc01df034b0077c0f7401df02930077c159c01df002f0077c007c01df096b0077c276401df05630077c24e401df055f0077c006c01df05f70077c16a401df07b90077c14ac01df04610077c2c7c01df08890077c1ac40c0d00e3859a8038e0ae200e382ba8038e010a00e382438038e091e00e382bb8038e0a2200e380a18038e012200e380968038e013a00e3804c8038e012e00e383948038e04fe00e384878038e006e00e380708038e01f600e383858038e0d0200e3843f8038e115600e3848f8038e0ace00e382b18038e0abe00e382d48038e0aaa00e384a48038e01b20b488070c2cd401c300370070c050c01c300030070c1ca401c305710070c15d401c300850070c243c01c305770070c15cc01c30b1f0070c16a401c3055f0070c158c01c305670070c016c01c3031f0070c02ec01c303330070c069401c304c30070c0d1c01c304db0070c296c14b900bb82ba802ee091e00bb806b802ee01f200bb853282b9200b70575002dc15c400b70691002dc007c00b709d9002dc22ac123d002380018008e166a002383948008e1442002380118016e0176005b80a28016e00b600e1806280386070e00e181d38038600c600e1856f80e6a018b07290062c2884018b006b0062c01c4018b037d0062c2b7c072100bb8394802ee136e00bb82b3802ee0ac600bb82af802ee011a00bb81fe802ee085e00bb8031802ee15be041a8046c1ca4011b006b0046c01c4011b05a9058f4016e0046005b82bb8016e09ba005b859a8016e0e52005b85108016e0006005b82b88016e0aea005b80428016e0a22005b82478016e006e005b82df8016e012a005b804c8016e01d2005b802d8023600c2008d80098023611f6008d847b80236011a00bb8031802ee163e00bb82ac802ee0aba00bb82b0802ee0aca00bb805d80316083e00c582bc803160b0e00c5839780316114e00c5854180316154600c584558031616aa00c5811c8031604c200c5811f8031602c207a4805dc2c7c01770559005dc157401770561005dc159401770575005dc026401770571005dc004c017708f7005dc0254017708fb005dc15dc017704dd005dc056c01770adf005dc2d540177096f005dc1cbc114d008d82ba802360132008d82b8802360026008d847b80236012a008d847d8023601d2008d82bb8023609ba008d84618023616ea008d844d802360aba008d80ae802360e5e008d82b0802360856008d82b28023601ae008d85518229a00c307290030c2a2400c302e70030c0b3c00c300630030c2b7c05b9005b859a8016e0aea005b82478016e0aee005b82888016e0ae2005b801b8016e0b7e005b804c8016e012a005b826e8016e0006005b83948016e010a005b80358016e00e2005b858f8016e0b52005b82af8016e0ac6005b82b38016e00b2005b80098016e11f6005b80308016e11ee005b80ad8016e16aa091e802cc2a2400b302d9002cc2b7c05890023859a8008e0e52002385108008e0482002382b88008e0aea002380428008e090e002382bb8008e0a22002382478008e046e002382b98008e00460059802c8016e06d6005b854f8016e0122005b82aa8016e025a005b809b8016e0ab2005b82ae8016e0ac2005b82b28016e0bce005b802d802360782008d81d2802360786008d81e4802360b36008d841b802360e3e008d838c802360af20608802dc2cd400b70571002dc15d400b70085002dc121c00b7048f002dc15dc00b70511002dc090400b7036b002dc024400b7012d002dc027c00b7009d002dc2abc00b70729002dc288400b70a89002dc000c00b7003d002dc2d1400b702af002dc0acc00b702bd002dc023400b70841056f4016600460059855780166166a005983948016615120059801b801660066005985c28016616ca02f48011c2cd4004707290011c2884004700590011c008c00b70143002dc05140781) (ReplayFast.packedGroup 3 0xb182d3802c60ace00b182ad802c60ac6055e8057c2cd4015f07290057c000c015f0b1f0057c1564015f055d0057c1584015f05650057c09ec015f01430057c038c015f06230057c00dc015f0aa10057c15c4015f05750057c0214015f04870057c123c015f05770057c1444015f00910057c04b4015f009f0057c0264015f00950057c025c015f05730057c1364015f090f0057c043c015f00af0058c03f40163091f0058c229c016305670058c1cdc016300ef0058c158c016309490058c157c0163055b0058c155c016305a50058c167c016301a50058c130c016305950058c02c4035f057d00d7c084c035f015103ca4043e0aee010f826d8043e0aea010f82478043e121e010f82b88043e094e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77801b801de155e00778110801de04f600778550801de0486007782b8801de0aea00778042801de090e00778247801de0aee00778288801de028600778048801de01420077804c801de0e5200778487801de01ba00778455801de0036007782a8801de01060077803f801de003e00778010801de159e00778008801de001e007784a4801de00ee) (ReplayFast.packedGroup 0 0x1de0ae6))))
def a4 : List (Nat × Nat) := [(17,0x1c407c83c81e00e0057027412207d), (44,0x7101f20f2057027412409101700b0050018), (45,0x35887102f811e08e02000fa06101f008003e01d), (48,0xe203e41e40f0057027412207002080c4050018), (59,0xe203e41e40ae05602700fa071030815c0a804101800bc05801f), (70,0xc6c1c407c83c815c0910388104062028), (87,0x1c407c83c81c00ae056827012207d03880c005801f), (93,0x1ac438817c08f02000fa071030813404001f), (98,0x7101f20f2057027412207102080c405001e), (112,0x7102f811e08e03e41e40ae04e02440fa07103080b805801f), (113,0xe203e41e40e0057027012207d03880c005c01f), (119,0x7030e205f025c11c07902b810007d038818407c030017808003e01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1af804a806be000601af8394806be121e01af84a4806be061601af818e806be16fa01af82d3806be150a01af82ad806be0abe01af82b1806be0ace01af8370806be035e01cb80e58083e123e020f85528083e10fe020f82368083e0102020f807a82b5a0397033d00e5c15e40397057300e5c13640397057700e5c2abc039701c700e5c088403970adb00e5c15d40397048f00e5c09fc0397027b00e5c243c039700d100e5c1a04039706ad00e5c287c03970ad500e5c2b040397026f00e5c09dc0397033500e5c0cdc0397026900e5c080c039701ff00e5c083c039704c700e5c17a40397079300e5c08ec039701cb012ac148c0d8501ff8487807fe0aee01ff829c807fe09fe01ff8111820c2035f090f00d7c2524035f05a700d7c156c035f055f00d7c158c035f056700d7c1b84035f033d00d7c15e4035f0aaf00d7c15d4035f048f00d7c15c4035f07f900d7c005c035f048500d7c2b3c035f086900d7c2d44035f0abb00d7c099c035f05f900d7c14a4035f027d00d7c0cdc035f020300d7c14e4106100fd8557803f601ba00fd803b803f6166a00fd82b8803f60aea00fd8042803f6090e00fd8247803f60aee00fd8288803f6028600fd8048803f6025a00fd804f803f6000600fd8394803f604fe00fd807e806be094e01af8479806be154a01af843f806be10d201af8087806be010201af807a806be0ab601af8395806be173601af82af806be0ace0562807ec2cd401fb0729007ec000c01fb0b1f007ec156401fb055d007ec158401fb0565007ec037401fb0077007ec15c401fb0575007ec021401fb0487007ec123c01fb0577007ec144401fb0143007ec024401fb012d007ec03a401fb009f007ec025c01fb00fd00d7c0364035f09d900d7c1c4c035f057900d7c06bc03ff08a700ffc2b0403ff072b00ffc01fc03ff008100ffc1ebc03ff048503ef406be0aea01af8247806be028601af806c806be0e2601af82bc806be155e01af82b0806be0ae201af85b7806be01c601af83fb806be049201af8022806be018601af805e806be158201af8370806be0ace01af82c5806be0b2e01af8056815f201fb0577007ec136c01fb0aaf007ec2cd401fb0571007ec15d401fb0085007ec121c01fb048f007ec144401fb0143007ec024401fb012d007ec03a401fb009f007ec000c01fb0729007ec243c01fb010f007ec156c01fb055f007ec158c01fb0567007ec03f4035f06e100d7c2b8c035f091f00d7c0344035f0a1f00d7c2b54035f0ac100d7c234c035f08d500d7c09a4035f072b00d7c057c035f082f00d7c0934035f0833027f4043e121e010f84a48043e0aee010f826d8043e0ae6010f80e38043e0442010f826c8043e0aae010f82d28043e131e010f80d28043e0986010f855b8043e15b6010f852d8043e0db6010f836e8043e09fe010f82818287201fb06e1007ec2cd401fb0143007ec15c401fb0575007ec021401fb0487007ec123c01fb0577007ec144401fb0091007ec03a401fb00e3007ec124401fb0579007ec1b5401fb0aaf007ec04b401fb0115007ec028401fb0095007ec000c01fb0729007ec243c01fb08d3007ec03bc01fb08db007ec26d401fb0b7d007ec1fe401fb0017007ec121401fb0acf007ec21a401fb0abb007ec2e6c01fb0529007ec2a1c01fb0267007ec235401fb027d007ec080c01fb05390418403be0ae600ef80d2803be098600ef852d82b4201c700d70071c03040fed00dd803b80376166a00dd82b8803760aea00dd804280376090e00dd8247803760aee00dd828880376028600dd804880376025a00dd807480376012a00dd804b803760e5200dd813f8037611b200dd82ab80376016200dd80578037601f600dd8386803760d0200dd843f8037601ba00e3806c82d2201bb090f006ec15c401bb0949006ec2dec01bb0555006ec1fe401bb05a9006ec247c01bb055f006ec159c0ac500af859a802be11b200af82ab802be016200af80a1802be000600af8394802be0aea00af82bb802be0a2200af813f802be0ae200af858f802be0b5200af82af802be0ac600af82b3802be015e00dd8199803760b4e00dd84b58037613b200dd85b880376123e00dd823481fe2016307290058c00f40163003b05be402be166a00af8394802be000600af858f802be0b5200af82af802be0ac600af82b3802be028600af82ba802be0aee00af8288802be04fe00af8557802be015e00b184ec802c6016200dd84b58247a016300d90058c2abc016305630058c050c01630b6f0058c1fdc016302490058c0304016300c30058c02f4016308d30058c235c016300ad046a402be0aee00af82b9802be038e00af8110802be09b600af826c802be121e00af818f802be061a00af856d802be034a00af8261802be156e00af836d802be14b600af841a802be143a00af8281813fa00ef0b35003bc15c400ef0575003bc021400ef0487003bc123c00ef0577003bc144400ef0143003bc024400ef012d003bc027c00ef009d003bc026400ef0097003bc08dc00ef027b003bc090c00ef00e3003bc188c00ef0037003bc2a8400ef00770057c013c015f07090057c2474015f00fb0057c2b34015f087d0057c2664015f087f0057c20fc015f07690057c120c015f047d0057c2d7c015f061d0057c16bc015f084b0057c1c440fb50077859a801de028600778071801de0c46007782b8801de0aea00778042801de090e00778247801de0aee00778288801de012200778096801de013e0077804b801de000600778394801de121e0077858f801de0ab2007782ae801de0ac2007782b2801de015e0077803b802c6094e00b18348802c6154a00b1843f802c610d200b18040802c601ea00b1839582d4200ef027b003bc00dc00ef0aa1003bc15c400ef0575003bc021400ef0487003bc123c00ef0577003bc144400ef0143003bc024400ef012d003bc027c00ef0097003bc1ca400ef090f003bc01dc0163091f0058c229c016305670058c03bc016305630058c25240163055f0058c156c0b4d) (ReplayFast.packedGroup 4 0x5bc0374016f0077005bc2cd4016f0571005bc15d4016f0085005bc121c016f048f005bc15dc016f0511005bc050c016f0091005bc0454016f00b7007ec000c01fb0729007ec243c01fb0573007ec03f4035f00b100d7c155c035f08db00d7c2374035f055b00d7c0694035f04c300d7c2adc035f00ef00d7c136c035f055f00d7c296c035f04ff00d7c158c035f019900d7c159c035f08d300d7c2874035f06e100d7c2b8c035f00d700d7c03e4035f00c100d7c08cc035f06ef03e4403f6166a00fd8394803f6000600fd858f803f60ab200fd82ae803f60ac200fd82b2803f601ba00fd803b803f60ae200fd82ba803f6010a00fd8243803f6091e00fd82bb803f60a2200fd80a1803f6012200fd8096803f601d200fd804f803f6012a00fd804b803f604fe00fd807e806be035e01cb806c8072e12d601cb84ec8072e0e2601cb82bc8072e0396020f84538083e1582020f83958083e00fe020f80408083e0f5e020f824281f7a0397057500e5c123c03970b3500e5c050c039700d900e5c1c4c0397057900e5c1ca40397000300e5c2c7c0397055900e5c15740397056100e5c15940397057100e5c2dbc0397072d00e5c011403970ac100e5c1b84039708ff00e5c159c03970b7100e5c158c039705a700e5c157c0ab501af846e806be166a01af82b8806be0aea01af8042806be090e01af8247806be0aee01af8288806be028601af8048806be025a01af808a806be01d201af8050806be013e))
def a5 : List (Nat × Nat) := [(59,0x7101f20f207002b813809103e81c406001f), (87,0x1c40be058023811807c83c81c00ae04e02440fa07103080b805801e), (88,0xba41c407c83c8138091030810404201e), (91,0xe203e41e40e0057027012207d038818406002c), (110,0xe203e41e40e0057027012207d038818406002e), (113,0xb002000fa071030815c09a020), (119,0x7101f20f206682b4152091), (135,0x5fa0e203fc1f20f2056827012409101600a003c01c), (255,0xe203fc1f20f207303901bc0cf)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5650056c02b4016f00b1005bc2abc016f00b7006ec241401bb096b006ec276401bb0233006ec265c01bb08ff006ec2dc401bb05a7006ec169401bb04db006ec069401bb0ab7006ec03bc01bb0835006ec287401bb050303a2402de021e033a8056c2cd4015b07290056c000c015b0b1f0056c1564015b055d0056c1584015b05650056c1b84015b01450056c15c4015b05750056c0214015b00370056c02b4016f0691005bc007c016f09d9005bc22ac114d00ad82bb802b60ae600ad859a802b6006e00ad8557802b6038e00ad8121802b60e5200ad8001802b6163e00ad82ac802b60aba00ad82b0802b6121e00ad8379802b6065200ad84c3802b6067600ad80d2802b6098600ad855b802b601de00ad852d802b6108a00ad81ab802b609fe00ad83f9802b6033200ad8111802b60b2e00ad80e0802b6103201fe803bc008c00ef0b35003bc1ca400ef0571003bc15d400ef0085003bc121c00ef0577003bc144400ef048f003bc050c00ef0091003bc027400ef009f003bc04b400ef00b7003bc02b400ef0077006ec1c2401bb091d006ec03ec01bb00dd007ec00e401fb0b63007ec013c01fb0acd007ec1da401fb0483007ec00940c1d00dd81a58037610fa09d4803bc008c00ef00ad003bc02dc00ef09b7003bc159c00ef0563003bc157c00ef055b003bc01dc01bb0b35006ec15c401bb0575006ec021401bb0487006ec123c01bb0577006ec144401bb0143006ec024401bb0137006ec04b401bb009f006ec000c01bb0729006ec2c7c01bb0559006ec16a401bb055d006ec158401bb0565006ec179c01bb059b006ec037401fb0039007ec2d8401fb05a7007ec169401fb00ef007ec162c01fb00db007ec03e401fb0713007ec1df401fb0579007ec020401fb072b056040376166a00dd839480376000600dd858f803760ab200dd82ae803760ac200dd82b2803760bce00dd82cd80376028600dd82b8803760aea00dd8042803760ae600dd81938037606ca00dd819c8037601fa00dd80d280376098600dd855b803760af200dd81b480376170600dd852d803760ad600dd841b81642015b00b70056c01dc015b0b350056c15c4015b05750056c0214015b04870056c123c015b05770056c1444015b01430056c0244015b012d0056c027c015b009d0056c025c015b00030056c1ca4015b02370056c0374015b00ad00d7c013c035f070900d7c2474035f00fb00d7c1c34035f070b00d7c2b34035f087d00d7c1da4035f09d500d7c2664035f083f00d7c2134035f071500d7c11f4035f000700d7c15e4035f060900d7c166c035f05e700d7c227c035f08e500d7c1594035f062700d7c1584035f0a5f00d7c1574035f05590570402b60ae600ad8557802b6044200ad805b802b6136e00ad82b3802b60ac600ad82af802b60ab600ad803b802b6166a00ad82b8802b60aea00ad8042802b6090e00ad8247802b60aee00ad8288802b6028600ad8048802b6025a00ad804a802b6012e00ad8001802b60e5200ad813f802b609b200ad858f802b60ab200ad82ae802b60ac200ad82b2802b601fa00ad84b5802b613b200ad849c802b6015a01af81cc806be07ce01af82d3806be150a01af85b0806be08d201af800b806be14be01af835f806be100201af8406806be049201af812e806be082601af8117806be042601af8436806be09a607808056c02dc015b05750056c2cd4015b05710056c0214015b04870056c123c015b05770056c1444015b01430056c0244015b00970056c04b4015b07290056c000c015b00770056c2abc015b00fd0056c2764015b0b1f0056c1564015b055d0056c1584015b05650056c09fc015b096b0056c24e4015b00dd0056c15cc015b01c70056c0884015b09b70056c159c015b05630056c157c015b055b0056c0284015b009f0056c1364015b090f0056c1bcc015b04db0056c02b4035f072b00d7c0114035f0acf00d7c0934035f0a3f00d7c08ec035f0b6100d7c06c4035f05a500d7c0644035f06db050e402b60aea00ad859a802b60ae200ad8042802b6090e00ad8247802b60aee00ad8288802b6028600ad8048802b6012e00ad8096802b60e5200ad8001802b6155e00ad807e802b613b200ad858f802b60ab200ad82ae802b60ac200ad82b2802b604fe00ad84b5802b6127200ad8248802b60af200ad82f3802b60b3600ad839b802b60ae600ad8110802b6136e00ad82b3802b60ac600ad82af802b60ab600ad808a802b6012a00ad826c802b604f600ad8312802b6157600ad84f8802b60b1600ad8077802b6070a00ad82d2802b6150a00ad85b0802b608d200ad800b802b614be00ad835f802b6100200ad8124802b604ba00ad81fa802b6015a01af81fc806be021201af83fd806be131a01af8135806be0bca01af82f4806be093606e4807ec26dc01fb0567007ec158c01fb055f007ec156c01fb010f019c40376016e00dd84db803760ace00dd82b1803760abe00dd803b80376166a00dd82b8803760aea00dd804280376090e00dd8247803760aee00dd828880376028600dd804880376025a00dd804b80376000600dd83948037604fe00dd811b80376121e00dd831280376074a00dd846180376069600dd81ee80376086200dd82d480376150a00dd82ae8037612d600dd84ec80376138200dd858f8037615c200dd82b0803760e1a00dd8444803760d6200dd82b2803760d5e00dd835280376127200dd84068037608be0a5e805bc01dc016f0b35005bc15c4016f0575005bc0214016f0487005bc123c016f0577005bc1444016f0143005bc0244016f012d005bc027c016f009d005bc0254016f0729005bc09fc016f0237005bc0374016f00b7007ec013c01fb0709007ec247401fb00fb007ec1c3401fb0acd007ec21f401fb0769007ec266401fb0681007ec21fc01fb083f007ec120c01fb047d007ec2e6c01fb05af007ec212c01fb060f007ec159c01fb00d9007ec158c01fb07db007ec157c01fb045d007ec156c01fb05b9007ec155c01fb00b1007ec1fe416f9) (ReplayFast.packedGroup 3 0x2782888009e028a002780488009e025a0027804e8009e123a002783848009e0146002780508009e013e002783948009e121e002783128009e1292002784c28009e069a0027859c8009e0aaa002780278009e008a002782ac8009e15ba002784ca8009e0de2002782ae8009e004e00298014802de0dfa00b782b0802de0a6600b7823e802de0aca00b7808f802de124a08a68056c15d4015b048f0056c2cd4015b01450056c04b4015b0b6b0056c15e4015b05870056c1cbc015b06e10056c159c015b05630056c157c015b055b0056c155c015b00e90056c0264015b00950056c025c015b00030056c1ca4015b05770056c1444015b027f0056c15c4015b0b1f0056c1564015b055d0056c1584015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5870013c1cbc004f00a10013c027c004f00990013c025c004f06250013c00dc004f00270014c0364005306910014c007c005309d90014c2224005306b10014c1bac0053084f0014c22ac005308e50014c2da4005304650014c1b8c0053004f0014c25e400530019056e4009e006e002782ba8009e0ae2002780428009e090e002782478009e0aee) (ReplayFast.packedGroup 1 0x13c15d4004f0b350013c15c4004f00850013c121c004f048f0013c15dc004f05110013c0514004f00910013c04b4004f009d0013c2474004f07090013c15e4004f))))
def a6 : List (Nat × Nat) := [(19,0x3880f907903c015c09c04881f40e407003080c005a01f), (59,0x3880f907903c01c00ae04881f40e2030), (86,0xe205041f20f2078038013809103e81c00c202c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f007ec169c01fb05a5007ec296401fb00ef007ec078c01fb058b007ec165c01fb00f9007ec04240a2900b7859a802de0e5200b78001802de163e00b782ac802de0aba00b782b0802de01ba00b782b8802de0aea00b78042802de090e00b78247802de028600b782bb802de0a2200b78048802de025a00b78011802de14e600b78122802de161600b78132802de11b200b782d4802de016e00fd82af803f6007200fd82b1803f616e200fd82b3803f60b4e00fd82d2803f6164200fd8077803f6106e053a806ec2cd401bb0571006ec15d401bb0085006ec121c01bb048f006ec050c01bb0577006ec144401bb0091006ec04dc01bb012d006ec027401bb0027006ec1ca401bb0023006ec2c2c01bb0a73006ec243c01bb002f006ec252401bb0555006ec156401bb055d006ec158401bb0565006ec037401fb0709007ec247401fb00e1007ec298c01fb0b8702b7403860aea00e182b88038606a600e182d480386023600e182af803860c1600e182b18038617360566806ec008c01bb0a73006ec2cd401bb0033006ec00bc01bb0571006ec15d401bb0085006ec121c01bb048f006ec050c01bb0577006ec144401bb0091006ec009c01bb0729006ec2c2c01bb0003006ec15cc01bb04d9006ec02dc01bb0b87006ec0d0c01bb0331006ec0ab401bb01a5006ec07d4147900b78487802de166a00b78394802de004e00b784a4802de0aaa00b782ac802de0aba00b782b0802de0ae200b782ba802de010a00b78243802de091e00b780a1802de0aee00b78288802de012200b78096802de004600b78539802de048a00b78585802de000600b78199802de06a600b7818f802de01de00b7841b814ea004f00230013c29cc004f00030013c2cd4004f07290013c009c016f006b005bc01c4016f00c5005bc00cc00b10027859a8009e0286002783948009e0046002785858009e0ae2002782ba8009e010a002782438009e0aee002782888009e091e0027811b8009e012200278013802de016e00dd854f803760aaa00dd82ac803760aba00dd82b0803760aca00dd806e8038614c600e18420815ba01bb0b35006ec1ca401bb0237006ec008c01bb00b7006ec2a7c01bb0555006ec156401bb055d006ec158401bb0571006ec15d401bb0085006ec121c01bb048f006ec050c01bb0577006ec144401bb0091006ec009c01bb0709006ec288401bb0a73006ec091401bb0b0b006ec000c01bb027f006ec0eb401bb037d006ec2c340a7500b782ba802de166a00b782b8802de010a00b78243802de091e00b780a1802de0aee00b78288802de012200b78096802de013a00b78013802de123a00b78384802de026e00b78394802de151200b78585802de14e600b78487802de006600b785c4802de139600b78176802de0236060a8013c2cd4004f07290013c2c2c004f00030013c08dc004f0027005bc2a7c016f0077005bc02b4016f06e1005bc159c016f0563005bc157c016f055b005bc169c016f0adf02d2402b60ae200ad82ba802b6010a00ad8243802b6091e00ad80a1802b60aee00ad8288802b6012200ad809b802b6025a00ad82b9802b6126200ad82b7802b6106e00ad838f802b60e3200ad8083802b60c1200ad82f8815e200ef0a21003bc0e4400ef0adf01be4009e166a002780a18009e14e6002780018009e0e52002780198009e171200588011c000c00470b350011c1ca4004700230013c009c00ef00770056c02b4016f044f005bc10bc016f0579005bc018c016f0587005bc2c7c016f072f005bc1564016f059b005bc1574016f05e7005bc15940ac100ad8011802b6004e00ad803b802b60ae200ad82ba802b6166a00ad8042802b6090e00ad82bb802b60a2200ad8247802b6028a00ad8057802b6011e00ad8056802de00c600b7844d802de0e5e00b68057c1ca4015f00370057c00f4015f003b0057c0a9c015f0a850189401de0006007782b8801de0aea0077859a801de010a00778243801de0aee00778288801de091e007780a1801de00d600778038801de011a0077846c801de0abe007782ab801de0ac6007782b3801de136e0077803b802be016200af8047802be012e00af804a802be01d200af8096802ba00ef0b35003bc050c00ef0575003bc15dc00ef0511003bc123c00ef0571003bc00dc00ef05bf003bc025c00ef0099003bc04b401c1002780118009e00060027859a8009e0e52002782b88009e0aea002780428009e090e002782bb8009e0a22002782478009e046e002784878009e0c4a0027803b8009e004e00dd82278037606c600dd84c180376085e00dd82bc803760b0e00dd8397803760b3600dd82f3803760aca00dd82b0803760aba00dd82ac80376163e00dd858e80376009e00dd80148037615c200dd854e80376007200dd804980376111200dd835880376013e00dd8352803760e0a06a68014c15d40053004f0014c15c4005300850014c121c005305770014c14440053048f0014c18940053002f0014c007c005300930014c2224005306b10014c28ec0053001903524009e00ee002780118009e0ae2002782ba8009e166a002780428009e090e002782bb8009e0a22002782478009e04fe002783128009e028a002780488009e012e0027804e8009e013e002780508009e025a002785b58009e0af2002782c38009e0e5e002783708009e0ace002782b18009e0abe002782ad8009e0aae002780568009e0e120027848e8009e004e00298058800a6155e002980148037612d600dd84ec80376111200dd835880376016e00dd80278037601ba00fd8472803f612e200fd8371803f6008a00fd856e803f60d5e0b72806ec15c401bb0493006ec2dbc01bb04750313402de166a00b785bb82da2005305770014c15cc005301c70014c1ca4005305710014c15d4005300850014c121c005305110014c243c0053098f0014c0d3400530b390014c013c005300450014c2b74005309330014c1474005306f10014c08ec0053035d0014c09c4005302350014c080c005307ed0014c06fc1061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8382b98020e163e008382ac8020e0aba008382b08020e016e008380568020e0dc2008382b38020e0ac6008382af8020e0ab60083807e8020e0072008385b88020e0b4e008382d28020e09b6008380d28020e09860083855b8020e01de0083852d8020e09fe008382c58020e03320083806d8020e01f20083850e8020e0efa008383078020e0466008380418043e090a07dc807ec2cd401fb0729007ec2c2c01fb00ad007ec1b8401fb0567007ec158c01fb055f007ec156c01fb0557007ec000c01fb0b1f007ec156401fb055d007ec158401fb0571007ec15d401fb0085007ec121c01fb048f007ec050c01fb0577007ec144401fb0091007ec045401fb0a73007ec091401fb090f007ec252401fb) (ReplayFast.packedGroup 2 0x16f0143005bc1ca4016f0571005bc15d4016f0085005bc243c016f0949005bc03840aa90083806e8020e166a008382b88020e0aea008380428020e090e008382478020e0286008382bb8020e0a22008380488020e025a0083804b8020e004e008383948020e0046008385858020e14e6008380018020e121e))))
def a7 : List (Nat × Nat) := [(17,0xe203e41e40f007002b812207d), (19,0x1c407c83c81e00ae04e82440fa071), (20,0x15503880ac04e01f408203001780b403e01d), (59,0x7101f20f2057027412409101700b005001e), (65,0x3880f907903c015c09103e81c406002c), (86,0x7030e203f81e407d038810406002f), (87,0x3880f907903c01380910380184082021), (91,0xe205f81fc0ae04e01f40e206a032010405c01c), (110,0x3880f907903c015c09103e81c406001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780488009e004a002783848009e004e00758539801d61616007580c5801d616120075829d801d605ae00758019829b2004f05750013c15dc004f01430013c15c4004f00850013c121c004f048f0013c1444004f00910013c1c34004f00fb0013c04b4004f00950013c1ca4004f027f0013c009c00eb0a9f003ac0e1400eb02af003ac169400eb003d003ac1a0400eb087f003ac1fe400eb055b003ac247c00eb055f003ac159c0ac500278013801d6006e0075801980b32004f05710013c15d4004f00850013c121c004f048f0013c050c004f05770013c1444004f00910013c0274004f012d0013c1c2c004f070d0013c03ec004f00990013c0254004f08cd0013c1564004f055d0013c1584004f05650013c15cc004f04d90013c2abc004f02210013c009c00eb0013003ac22bc00eb085f003ac180400eb0075005bc2004016f025d005bc0fe4016f0263005bc0fd4016f099f005bc1eb403fd002782ba8009e091e0027813f8009e121e002782b88009e1336002781668009e0b4a002783408009e10fe002784558009e0ab60027848f8009e0abe002782b38158a004b012d0012c0264004b00950012c15dc004b04dd0012c2cd4004b07290012c2884004b0a890012c050c004b00230012c2bcc004b0a4b0012c000c004b05710012c15d4004b00850012c22f4004b02c30012c22ec004b03d70012c0dec004b0a170012c156c004b00330012c157c004b0a730012c158c004b03e70012c159c004b08fb0012c23dc004b00bb0012c247c004b08d30012c057416a9002380018008e166a002383948008e121e002382bb8008e0ae6002380118009614e60025812280096004a00278013802de04a600b7805b8036e01f200db80318036e01ba00db806d8043e0072010f8087805ae01fa016b85d0805ae130202dc807ec15cc01fb04d9007ec243c01fb0577007ec136c01fb04c3007ec2adc01fb0a5b007ec13fc01fb0199007ec287401fb06db007ec064401fb014903a44036e0ae600db826c8036e121e00db82bb8036e065200db84c38036e067600db81898036e098600db855b8036e14b200db852d8036e09fe00db80cc8036e143a00db836d8036e02d600db80c8820e2016f0729005bc0904016f0a21005bc0184016f0033005bc002c016f0387005bc018c016f0adf01cd4009e004a0027859a8009e0e52002780118009e1616002785398009e04fe002784878009e004e00b7807c802de01b600b78127802de01fa00b78017802de007200b78534802de016e01af809f806be150a01af81e5806be137e01af82bc8161a01fb0575007ec013c01fb0729007ec15c401fb0085007ec123c01fb090f007ec15cc01fb036f007ec046c01fb013f007ec1c7c01fb093f007ec26f4167100db859a8036e004600db85398036e004a00db80138036e01f200db82c28036e0e5200db85858036e000600db82b88036e0aea00db80428036e090e00db82bb8036e0a2200db82478036e121e00db82b98036e163e00db82ac8036e0aba00db82b08036e0aca00db82f38036e12d200db85cf8036e023600db809f8036e012200db80968036e026e00db806e8036e0e3e00db83938036e01fa00db801c8036e021e00db806d806be174201af84c080b7201b70b35006dc04fc01b70575006dc046c01b70729006dc000c01b70b1f006dc156401b7055d006dc158401b7048f006dc243c01b70577006dc15cc01b701a5006dc130c01b70ab7006dc03bc01b70a5b006dc13fc01b70701006dc066401b706e1006dc2b4c01b7058b006dc09bc01b700db04784043e121e010f82bb8043e0ae6010f81c38043e130202ce807ec09fc01fb090f007ec15d401fb0329007ec0cec01fb0313007ec2ce401fb0a57007ec129401fb091701ab403e60e5200f98487803e60aee00f982b9803e6069a00f985ce803e6007200f984c080b9a01bb0573006ec136401bb0243006ec00bc01bb0033006ec2e8401bb0329006ec0a9c01bb01a5006ec07d41479002780128009e166a002783948009e0046002785858009e14e60027813f8009e121e002781208009e1512002785108009e004e00dd812780376016e00dd80198037607a200dd81b580376079600dd84df803760af20586805bc2e1415f10027859a8009e0e52002785108009e004a002780118009e14e6002780018009e004e00b78019802de073600b7856f80e1a004f0b350013c0094004f07290013c008c004f0b0b0013c000c004f0b1f0013c1564004f055d0013c1584004f05650013c179c004f09690013c2e7c004f013f0013c2a24004f0af50013c2b7c059d002580118009614e6002581228009600060025859a800960e52002582b98009609b200258487800960aee0025801380096004a00b78129802de00d600b78038802de11b200b78041802de016e00dd801c8037616e200dd82d3803760b4a00dd826d80376098600dd855b8037614b600dd827f80376033200dd850e803760db600dd80c88037602920748805bc2364016f0557005bc15cc016f04d9005bc243c016f0577005bc263c016f0333005bc0c7c016f0a59005bc136c016f04c3005bc2adc016f0a5b005bc13fc016f0199005bc2874016f06db005bc05ac016f0191041c4020e11b2008382ab8020e0ae60083826c8020e121e008380178020e00660083818f8020e139a008380fa828f2004b00270012c2cd4004b01430012c1ca4004b00230012c2c2c004b0a730012c000c004b05710012c15d4004b00850012c121c004b05770012c1444004b048f0012c08dc004b090f0012c0244004b009d0012c027c004b012d0012c04dc004b00dd0012c020c004b00fb0012c1c24004b091d0012c2664004b05790012c0384004b05670012c158c004b055f0012c02dc004b0acd0012c21f4004b08410012c013c004b04830012c15bc004b07690012c183c004b0a550012c009401f30565007cc252401f30561007cc155401f3055d02ac402de0e5200b7805b803e60b5200f9801c82b8201c306e10070c2e0c1735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2780018009e166a002783948009e0046002785798009e14960027845d8009e0ab6002782af8009e0ac6002782b38009e025a0027804c8009e012e002782b88009e0aea002780428009e005e002785398009e00b603e68012c2cd4004b01430012c1ca4004b00230012c2bcc004b0a4b0012c000c004b05710012c15d4004b00850012c121c004b05770012c1444004b048f0012c2a24004b0a210012c009c004b00710012c0b0c004b037b0012c009400eb003300474009e166a002783948009e1442002785448009e0286002780018009e0046002785258009e119a002782ac8009e0aba002782b08009e15e6002782b88009e0aea002780428009e090e002782bb8009e0a22002782478009e046e) (ReplayFast.packedGroup 2 0x13c0254004f00970013c0094004f0b350013c050c004f07290013c008c004f0af30013c292c004f00030013c15d4004f05770013c1444004f027f0013c15c4004f08bd0013c22ec004f031d0013c156c004f055f0013c158c004f05670013c009c00b70b71002dc00e400b70469002dc25b400b70a73002dc25ac00b7091f002dc1fe407cd))))
def a8 : List (Nat × Nat) := [(17,0x7101f20f207802b812207d), (18,0xe203e41e40f004e82440fa071), (19,0x1c40a083e41e40f004881f40e202c), (65,0xe203e41c20b0057027012204101700a004201f), (112,0x1d58d621c40bf03f81e008003e81a80c803e), (126,0x1c407c83c81600ad054824812202c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f0012c15c4004b08870012c21bc004b0a650012c2c04004b095b0012c247c004b01190012c02ac004b00170012c032410b10009859a800260e520009854480026000e0009855980026155e00098122800260006000982b98002609b200098487800260ae20009801b80026006600098004800961496002581088009603520025855380096165e002580d68009603260025801180096045600258445800960a5a04fe8011c243c0047099b0011c1554004705590011c1574004705610011c1594004705e70011c15c4004705750011c0214004704870011c15dc004705110011c123c0047059b0011c0b6c004702f70011c0bf4004702e50011c15e40047011b0011c04fc004700630011c24fc0047092b004840026121e0009859a800260e520009854480026000e0009855980026155e000980198002613360009801b80026144200098122800260006000982b8800260aea0009804280026090e000982bb800260a22000982478002604fe000982b980026059a000981688002605ae000982d280026045600098500800261716000982bc8002602360009809f800260ab6000985168002604c60009845e800260abe000984af800260592000982b1800261462000981658002601fe000982b380026058e0009837080026171a000980488002604a6000980318002611b2000980048008e0272002384ad8008e0a320023823f8008e00f20b048004c1b84001300ff0004c2cd40013013f0004c15d40013011b0004c1ca4001300070004c2acc00130aaf0004c0914001305710004c02140013048f0004c221c0013086f0004c299400130b010004c256c0013091f0004c238c001301190004c02ac0013001b0004c27a40013025d042c4001e00060007859a8001e0e52000780118001e1496000780128001e12de000783978001e0dc2000782b38001e0ac6000782af8001e0ab6000782d28001e004e000781948001e000e0009801c82e62000f00030003c0094000f0b350003c1ca4000f00230003c292c000f00270003c0ca4000f028f0003c243c000f096f0003c1cbc000f06e10003c159c000f05630003c157c000f055b0003c25dc000f05530003c1624000f05a50003c2bcc000f03e90003c2334000f05590003c1574000f05610003c1594000f05710003c15d4000f00850003c121c000f05770003c1444000f048f0003c09fc000f0a730003c0ff4000f01450003c023c000f096b0003c025c000f00950003c0264000f00e90003c04b4000f09050003c2764000f00090003c001c00b708a7002dc265c00b706a5002dc2dbc00b708ff002dc118400b70b710023c090c1525002780018009e166a002783948009e0046002785258009e004a002781478009e121e002784b78009e0e5e002783708009e0ace002782b18009e0abe002782ad8009e12ee002782a98009e0b12002782d28009e119a002782ac8009e0aba002782b08009e0aca002782b88009e0aea002780428009e090e002782bb8009e0a22002782478009e046e002785448009e14420027854f8009e059e002780098009e0066002785398009e07fa002780a28009e011e0027804a8009e01320027847d8009e11ee002784818009e1526002784048009e00420a1a8012c2cd4004b07290012c008c004b0af30012c292c004b00030012c15c4004b05750012c0214004b04870012c15dc004b05110012c123c004b01430012c0094004f00470013c01c4004f08bd0013c0c74004f0027002dc023c00b7003905cc4011e004a0047859a8011e0286004783948011e0046004785258011e0006004782b88011e0aea004780428011e090e004782bb8011e0a22004782478011e121e004780488011e013a004780968011e026e004780138011e01f6004783848011e123a004784cc8011e0af2004780238016e00b600b7803a802de161600b78070802de0ace00b782b1802de0abe00b782ad802de0b4a00b784a4802de00720b98803ac236c00eb00b1003ac1ca400eb0385003ac0c9c00eb0a85003ac00e40599005b82ba8016e091e005b859a8016e0286005b82b88016e010a005b82438016e0aee005b82888016e0122005b80968016e01f6005b84cc8016e013a005b841f8016e0e16005b83868016e012a005b804b8016e0006005b84668016e0ab2005b82ae8016e0ac2005b82b28016e0e52005b813f8016e121e005b83128016e14e6005b802d801d6047a0075803a802de12d600b784ec802de111200b78358802de0f6200b78485802de0d5e00b784e1802de127200b78406802de13de0a5e803ac15d400eb048f003ac09fc00eb090f003ac15c400eb0327003ac252400eb0681003ac21fc00eb07f9003ac169400eb091f003ac156c00eb0567003ac158c0abd005b85398016e166a005b80a18016e0006005b846d8016e0e52005b85be8016e1692005b806c8016e070a005b854280b32008f05750023c123c008f0b350023c050c008f05710023c0214008f04870023c15dc008f05110023c0244008f012d0023c009c008f00fb0023c2664008f05790023c0274008f091d0023c1c24008f01370023c0094008f07290023c008c008f0a4b0023c000c008f0047002dc00dc00b70033002dc00bc00b70b99002dc0c9c00b705a5002dc2c2c00b7055b002dc038400b7055f002dc159c0ac5004782ba8011e091e0047859a8011e0286004782b88011e010a004782438011e0aee004782888011e0122004780968011e01f6004784cc8011e0af20047804e8011e0e16004780508011e01320047804b8011e0006004784668011e0ab2004782ae8011e0ac2004782b28011e0bce004783948011e04fe004784878011e0c4a004785398011e00b60047835a8011e1692004784ec8011e1112004783588011e01b2004782cd8011e13860047849c8011e1256004783528011e008e05f6802dc15d400b7048f002dc09fc00b7090f002dc15c400b70327002dc252400b70681002dc21fc00b708ab002dc169400b7091f002dc156c00b70567002dc158c0abd) (ReplayFast.packedGroup 3 0x25811b8009600120025854f8009614420025854480096000e0025855980096155e00258122800960006002582b8800960aea0025804280096090e002582bb800960a22002582478009604fe002582b980096055e002582d2800960712002581c780096007a002582ad800960af20025808d80096027e002581c2800960abe00258115800961402002585c5800960ac6002585168009604c60025845e800960ace002584698009612be002583708009601fe002581c1800961462002585c68009606fe002580488009600c60025846c80096004a0027809c8009e0f8e002784ad8009e04e2002782528009e08fe002780538009e0dce002781358215a004b00ff0012c1b84004b05750012c046c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b82b98016e0566005b815a8016e057a005b80318016e028a005b808d8016e0122005b83848016e0e3e005b849f8262a004f03990013c00f405610025859a800960e52) (ReplayFast.packedGroup 0 0x5b82b88016e0aea005b80428016e090e005b82bb8016e0a22005b82478016e121e))))
def a9 : List (Nat × Nat) := [(3,0x3880f907903c012207d), (4,0x7101f20f204e82440fa01f), (17,0x7101fc0f207002b815809803e8180082018), (18,0x7101f20f2054027412207d), (19,0x7002b013c09802080b004201e), (35,0x1c08d5e1c408f03800c205a02a008003e00e), (45,0xe203f81e40e0057027813007d02080b403c018), (58,0x7101f20f207002a013809102080a004201e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b0012c13e4004b05730012c0b84004b078d0012c0624004b04bb0012c1a6c004b07ff0012c258c004b08290012c173c004b08130012c12c4004b064d0012c1dd4004b075d0012c1d6c004b01df0012c05b40f31002382bb8008e09ba002380ad8008e0012002381808008e00e600068004c056c001305770004c1374001304eb0004c243c001305730004c17f4001301890004c1ffc001309430004c05ec0a1d0007808a8001e013e0007804d8001e0ae2000782ba8001e010a000782438001e0d26000782b38001e0ac6000782af8001e04ea0007827c8001e0d42000781808001e05d2000782aa8001e13ea000783908001e1536000782ac8001e10e2000782ae8001e124e000782b08001e0c5205648001c15d40007048f0001c09fc0007090f0001c15dc000705730001c15c400070b350001c1444000704870001c0214000707290001c000c000f00070004c2acc00130aaf0004c0024004700250011c016c00470a4b0011c0844004701a90011c2a9c004700230052c0994014b022b0052c07b4014b0a530052c1d5c014b07550052c246c014b026f0052c09c4014b05550052c1564014b055d0052c1584014b05650052c0294014f00390053c0c6c014f03150053c0c2c014f030d0053c046c014f013f0053c15e4014f00630053c013c014f00910053c1c24014f071f0053c24fc014f05f30053c04b4014f060904e840296000e00a5802d80296035200a580118029603da00a5810880296045600a583aa8029604e200a5813f80296166a00a5839480296156600a585258029614a600a5800180296154e00a5855780296048a00a5857b80296004a00a582b8802960aea00a5804280296090e00a582bb802960a2200a5824780296057a00a5815980296056200a5809f80296174600a580318024200470b350011c1ca4004700070011c000c0047005b0011c2a9c00470a4b0011c002400470ab30011c2abc004705710011c15d4004700850011c121c004705770011c14440047048f0011c15cc004700230052c00e4014b003d0052c0ce4014b034b0052c0da4014b00630052c046c014b013f0052c0244014b07090052c1c7c014b093f04ea4008e166a002383948008e000e002380018008e00b6002385538008e1566002385578008e048a0023857b8008e1496002380128008e0012002382b88008e0aea002380428008e090e002382bb8008e0a22002382478008e121e0023801180296028a00a5805880296007600a5846e80296053a00a5815080296055a00a5803180296166200a5804880296054600a580968284a00b70025002dc002400b70b35002dc1ca400b70007002dc2acc00b70aaf002dc000c00b7027f002dc243c00b708db002dc01d400b700b1002dc08ac00b70a4f002dc016c014b00390052c2524014b098f0052c0cc4014b05a50052c281c014b0a490052c28a4014b055b0052c0984014b031f0052c0c8c014b055f0052c158c014b05670052c029c014b00a50054c018c117900a5800180296121e00a5859a802960e5200a5800480296000e00a5855980296155e00a5802d80296007200a584a4802960b4a00a582ad802960abe00a582b1802960ace00a5819880296004a00a5803a80296045600a5813f80296149e00a5846d80296131e00a5852480296063e00a582bb80296016200a58514802960ae600a580e280296162200a5819280296021a00a5819180296140e00a5813080296048a00a5826c8029612b200a5819080296027e00a582ba80296023600a58195802960af200a580f6802960ae200a5804280296034e00a5851580296015200a5809c802960e3200a584d180296165600a5823680296014a00ab806682152015306e10054c04340153056b0054c15d40153011b0054c123c0153027f0054c15c4015309170054c1df401530ba70054c09dc01530b2b0054c09bc0153094f0054c27fc015300450054c02a4015707570055c09ac10b500a7809f8029e0aea00a7808d8029e0ae200a780428029e090e00a782bb8029e0a2200a782478029e012200a7804f8029e025a00a7809b8029e124600a7859681df200b7027f002dc001c00b70b35002dc1ca400b70ab3002dc002400b70003002dc009400b70aaf002dc01d400b70a4f002dc07b400b7022b002dc236c00b700b1002dc091400b70571002dc15d400b70085002dc121c00b70577002dc144400b7048f002dc15cc00b704d9002dc243c00b70b71002dc2df400b709c9002dc0b5c00b705a5002dc071400b70959002dc281c00b70a49002dc28a400b70b11002dc046c00b7013f002dc156c00b702c7002dc098400b702c5002dc0b2400b702cb002dc157c00b7010d002dc158c00b70ba3002dc159c00b70091002dc018c00b708bd002dc28ac00b70afb002dc04e400b70719002dc257400b709a3002dc2cac00b70263002dc11c400b700a5002dc1d6400b7025d042a4009600120025859a800960e52002580038009615660025855780096048a00258001800960ae2002582ba80096010a00258243800960aee0025828880096091e0025813f80096005e0025801b800960066002580128016e1496005b857b8016e0422005b80d48016e154e005b81508016e054a005b81568016e0dd2005b80318016e0456005b80f68016e027e005b80488016e0eaa005b813882e8a004b0ab30012c0c9c004b0a4f014f40026166a0009839480026000e0009855980026155e000981228002600060009811b800260ae60009826c80026121e000982b8800261512000985108002600120025854f800960aaa002582ac800960aba002582b0800960aca002582f380096004a005b85258016e0422005b80d48016e154e005b85978016e035a005b80c98016e00b600a781158029e111600a78296813fa00b70571002dc15d400b70085002dc121c00b70577002dc144400b7048f002dc009c00b7005b0053c00f4014f03c30053c0e94014f059b0053c0f24014f05790053c018c014f011b0053c04fc014f00910053c24fc1255) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa582588029602f200a583ae802960eb600a580b481e6200b70301002dc21ac05d1002382bb8008e0ae6002380e38008e09ba002381208008e0d26002382748008e09c6002382ba8008e0ae2002380118016e004a005b81708016e0ca2005b80c48016e0976005b834d8016e0ab2005b84b18016e1052005b85138016e0b9e005b82ae8016e0c9a005b80bc8016e0ac2005b812b8016e0cfe005b814282d1a004b05770012c15cc004b01c70012c1374004b050b0012c13ac004b06f30012c065c004b0a2f0012c0704004b021b0012c05e40cfd002382b88008e0aea002380428008e090e002383258008e004a002380048008e0046005b81808016e00e600908012c15dc004b04dd0012c0904004b) (ReplayFast.packedGroup 2 0x14b04770052c01b4014b05710052c0be4014b03010052c223c1681005b81278016e0aee005b826e8016e0c96005b82748016e09c6005b827c8016e04fe005b82ba8016e0ae6005b83c68016e00b600a580c480296097600a5834d802960ffe00a5841480296144e00a582e7802961026))))
def a10 : List (Nat × Nat) := [(1,0x1c407c83c812207d), (3,0x7102820f307802f015c0ad054026011808002080c0052018), (4,0xe203cc17c0b80568274132091), (17,0xe203fc1f80f307803801700a804e824410004101e00b0052018), (18,0xe203fc1e60af056827412202c), (45,0x38812c07983c01c00be05702a013a09103e80b4052018), (82,0x38812807983c01c00af04c02440fa04101680a4038018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d002dc156400b7008f002dc157400b70095002dc026400b700e9002dc158400b70565002dc016c015700a30055c285c0157038b0055c23ec015708f70055c231c015705990055c038c01570b550055c05740b15005b83278016e0ab2005b82ae8016e0ac2005b82b28016e0c52005b82b88016e0aea005b80428016e090e005b82478016e0c96005b801e8016e011e005b80968016e013e005b804e8016e04ea005b827c8016e07de005b82a68016e00b600ab81f5802ae0e1200ab848e802ae10fa0926802dc153400b703ef002dc193c00b70559002dc157400b70561002dc159400b70571002dc15d400b70085002dc121c00b7048f002dc192c00b7003d002dc023c00b70095002dc15dc00b704dd002dc13a400b704e7002dc138c00b7015b002dc029400b7038b002dc23ec00b70aa1002dc2d5400b708c702cc400860046002182bb800860ae600218001800860c960021813f8008609b200218315800860f3a002180e3800860506002182b8800860aea0021804280086090e002182478008600b60021805180086016e00218047800860aee002182b980086038e0021805180086016e002182b8800860aea0021804280086004200ab8036802aa016f0033005bc00f4078900ab8096802ae013a00ab804d802ae0aee00ab82b9802ae038e00ab8051802ae048200ab82b8802ae0aea00ab8042802ae091e00ab8010802ae08ee00ab8384802ae123a00ab8055802de08a200b78447818520157009b0055c15c4015700250055c1a140157069f0055c0104015703cd0054c0284015300990054c0254015305710054c15d4015300850054c121c015306250054c004c015308fb0054c23dc0153099504904009608ee002582b880096111e0b408010c15dc004305730010c071c004300a30010c1a4c004305670010c158c0043055f0010c156c004304eb0010c243c004305710010c00940043039f0010c1074004306510010c0a44004305a70010c0f6c004300130010c15640043059d0010c1574004305530010c1584004305890010c00840ac900a382bb8028e09ba00a382858028e09d600a384878028e0de600a382b98028e030600a3844c8028e02f200a380b28028e038200a383a68028e033600a380b88143a004300990010c0254004304e90010c139c004304e30010c15d4004305710010c23ec004308f70010c18bc004308c70010c2024004305990010c008401470ae9039c4016e0046005b80018016e0c96005b813f8016e0ae6005b826c8016e0c56005b83ce8016e0502005b81418016e0482005b82b88016e0aea005b80428016e090e005b813a8016e091e005b811b8016e0aee005b80538016e0122005b802d8028e0e1200a3804d8028e013a00a3804f8028e014600a98096802a608ee00a9848e802a6015600a98566802a601f600a98447802a6086600a981ef802a60f9e00a98340802a60b6600a9801e802a6015200b780408278a01570aa9021b402a60aea00a98247802a6013a00a98096802a6123a00a9823b802a6013600a9804a802a60e1200a982b8802a6090e00a9813a802a604fe00a982bb802a6159a00a98386802a601f600a98447802a6052a00a981ef802a6075200a983fc802a6158600a98340816e2014f00670053c1534086d005b80968016e01d2005b80508016e013e005b804d8016e012a005b80118016e0ae6005b826c8016e0006005b83158016e0506005b82b88016e0aea005b80428016e090e005b82848016e09d2005b82738016e04ea005b82718016e09f2005b802d8029e083a00a782108029e0ca200a782078029e007a00a785a78029e0ab200a7801f8029e0e4200a785ad8029e0aba00a784388029e118e00a782b08029e0aca00a783148029e0b3200a784938029e002e0ace802dc008c00b70577002dc15cc00b70003002dc192c00b7027f002dc136400b7062b002dc1e7400b701c7002dc0a0400b7015b002dc029400b7005b0053c00cc014f003d01e24029609d600a58487802960aee00a582b980296030600a5844c8029602f200a5831d802960e9a00a5834a8029602e2050e802dc15cc00b704d9002dc18ac00b70283002dc016c014b04510052c10cc014b062301e24016e025a005b808a8016e01d2005b804f8016e0136005b804a8016e0ae6005b826c8016e0c56005b81418016e0aee005b826e8016e0ae2005b82ba8016e010a005b82438016e0d26005b82b38016e0ac6005b82af8016e0a12005b813a8016e09f2005b813d8016e00b600a5831c80296079a00a581d4802960aaa00a584fa80296169e00a5839080296153600a585ad802960ab200a58438802960aba00a5849382d6200b70115002dc027c00b7009b002dc026400b70095002dc15dc00b704dd002dc15c400b70575002dc021400b70487002dc13a400b704e7002dc138c00b70013002dc2d5400b708fb002dc23dc00b70921002dc231c00b70685002dc166400b70565002dc158400b7055d002dc230c00b709f7002dc1c8400b70a9b002dc21c416ad002382bb8008e0ae6002380018008e0c960023813f8008e09b2002383158008e0f3a002380e38008e05060023826e8008e0482002382b88008e0aea002380428008e090e002382748008e09c6002382478008e0046005b81ff8016e0806005b81698016e0312005b825d8016e0d36005b80048016e12c6005b84148016e144e005b82e78016e07d6005b81308016e02f2005b83a98016e00e2005b81c58016e04ba005b80fb8016e0122005b801b8016e0a92005b80748016e018607d28011c15dc004705730011c000c0047064b0011c09fc004704d90011c18ac0047079d0011c071c004702830011c1374004702410011c15c4004705750011c0214004704870011c123c00470023002dc01b400b70477002dc024400b70709002dc026c00b7009d002dc1c1c00b7005b0052c0294014f01890053c12ec014f069b0053c20a4014f05cf0053c1d4c014f01f70053c1524014f08630053c0104014f06150053c2d040d3d) (ReplayFast.packedGroup 3 0xab80d8802ae0e1600ab843f802ae006e00ab8317802ae04760520802dc15c400b70575002dc021400b70487002dc123c00b7006b002dc024400b7009d002dc027c00b7012d002dc1c2400b7091d002dc21f4124d002382bb8008e09ba002382e48008e0496002382758008e121e002382b98008e0986002380d28008e1376002383438143a004305770010c1374004305710010c15d4004300850010c121c004300030010c1a4c004305670010c158c0043055f0010c156c0043064b0010c13a4004304e70010c138c0043048f0010c09fc004305730010c13640043027b0010c18ac004302830010c1e74004301c70010c008c00430021002dc0ffc00b70403002dc0f6400b7064f002dc169400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab827c802ae091e00ab813f802ae121e00ab8379802ae14fe00ab817c802ae0d4200ab8180802ae107600ab80a2802ae0aaa00ab83ce802ae0ab200ab80e3802ae0aba00ab82b0802ae0aca00ab8314802ae004600ab8170802ae01f600ab802d802ae00e200ab8174802ae012200ab8051802ae031e00ab804c802ae013a00ab8096802ae1392) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab8010802ae0b9200ab82b8802ae0aea00ab8042802ae090e00ab8349802ae0ace00ab82b1802ae0abe00ab82ad802ae0aae00ab8325802ae0a1200ab8275802ae04ea) (ReplayFast.packedGroup 0 0x2ae0ae600ab826c802ae000600ab82bb802ae09ba))))))
def a11 : List (Nat × Nat) := [(16,0x1c407c83c01c00a804e82440fa041), (17,0xe203cc17c0b805682a413a091), (18,0x1c409403c015e09103e81c40c204101800b405201c), (45,0x1c0c3880e406002000fa072038810405e02d), (81,0x7101e60be057827c13a091), (82,0x7101e60be056827c13a091), (83,0x3cc1e00ae0540104062029), (84,0x1c08388141079819c0c2041013008003e019), (85,0x1c407c83c01c009d04881f4082018), (91,0x1e60e004f0104042019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x561007cc157401f30559007cc155401f3064f007cc18e401f30a17007cc11dc01f30aed007cc00cc01f30a390302402fe073e00bf8212802fe00660a38805dc15dc017701970521402ae008a00ab8001802ae0ae600ab826c802ae004200ab84d9802ae04d600ab84ee802ae0aee00ab826e802ae0ae200ab82ba802ae010a00ab8243802ae0c9600ab827e802ae09f200ab8247802ae04fe00ab805d802ae0b9200ab8109802ae015600bf82a4802fe0e8600bf841e802fe01c200bf806d802fe01f200bf80a1802fe0c8e00bf8048802fe022a00bf8096802fe0f7e00bf828b802fe0d6600bf805f803fe0c5208d0807cc07f413c100e182bb803860ae600e1811480386038e0842806ec027c01bb0099006ec025401bb0571006ec121c01bb0693006ec159c01bb0563006ec157c01bb055b006ec13ac01bb090f006ec103c01bb05a7006ec0a4401bb039f006ec0f6c01bb059d006ec00cc01bb0013006ec154c01bb0801006ec162401bb046b053a402ee008a00bb8001802ee0ae600bb826c802ee004200bb84d9802ee04d600bb84ee802ee0ae200bb82ba802ee010a00bb8243802ee0c9600bb8247802ee0c5600bb8141802ee045200bb806d802ee0a9a00bb8048802ee017600dd804e80376022a00dd80968037601f600dd83df803760d6600dd8314803760aca00dd82b0803760aba00dd82ac80376118600dd84358193a01b70457006dc0f3401b70033051c402ee013e00bb804d802ee0ae200bb82ba802ee010a00bb8349802ee0ace00bb82b1802ee0abe00bb82ad802ee0aae00bb8275802ee121e00bb805d8036e006600db81ea8036e051600db848d8036e075200db81bb8036e071600db82d08036e020e00db84fa8036e0aa600db83f88036e0ee200db82c482ba201770115005dc027c0177009b005dc026401770095005dc08f401770577005dc137401770571005dc15d401770085005dc121c01770275005dc28e40177043b005dc1024017703e5005dc0a6c01770425005dc0f5401770721005dc24a4017708eb005dc056c01770a9b005dc299c0177073b02f1401160006004582b98011609b200458010801161366004581358011604ca004582bb8011609ba00458120801160ae2004582ba80116010a00458243801160c960045827580116091e0045813f80116121e004584d6801160d0a004580a180116008a00bb80e1802ee017600db82e48036e14fe00db853b8036e031e00db80d08036e148e00db82938036e05c200db82988036e0b8a00db807d8036e04e200db80488036e022a07be805dc243c01770265005dc0904017709ad005dc1a1401770143005dc15c401770575005dc021401770487005dc123c0177027f005dc15cc017704d9005dc18ac01770229005dc220401770307005dc0b4c0177011b005dc01cc01770091005dc04540177012d005dc04dc0177060b04d84011600060045848780116004200458132801160482004584d6801160d0a004580a18011613ba004582bb8011609ba004583258011609d60045813a8011609f2004582b98011609b200458022802ee0b9200bb853f802ee05d200bb8055802ee00b602e08055c062c015704eb0055c243c0157015b0055c207c015701a50055c078c015705d103af40116121e00458132801160482004584d6801160d0a004580a1801160ae2004582ba80116010a00458243801160d26004582b3801160ac6004582af801160ab6004582ab80116091e004582b98011609b200458315801160a9a004581148011611020045804880116060e004584e48011605d2004585c3828e2004305770010c1374004305710010c15d4004300850010c121c004300030010c192c004305090010c13ac0043048f0010c09fc004305730010c13640043090f0010c1bcc004300210022c1724008b00ab0022c08f4008b083b0022c0a0c008b079d0022c071c008b0045005dc028c0177018f005dc068401770527005dc02dc0177066b005dc06c401770531005dc023c01770213005dc08ec0177021b005dc0254017700e9005dc15240177067f005dc19dc01770801005dc1c3401770451005dc1134017700cf036c401160ae60045826c80116000600458010801160aee004583258011604fe0045805580116047a0045841d801160f3a004580e38011600460045814180116107a0045805d8011601520045801e80112015304e30054c139c015304e90054c2384015302750054c13e4015304510054c166c0153005b0219401160aea004582b880116010a0045824380116091e004583258011601220045809680116013a0045848e801160e120045805080116013e004582bb80116019a0045834280116086e0045834f80116009e00458022802a6015200db856e8036e0de200db81e68036e047600db811a8036e030600db80bc81d32019b012d0066c0254019b04e90066c139c019b02750066c138c019b04f90066c15d4019b048f0066c09fc019b05770066c15c4019b00fb0066c1c34019b06810066c21fc019b07f90066c231c019b09210066c1664019b005b0066c1594019b08c30066c15840ab900bb82b8802ee0aea00bb8042802ee090e00bb8247802ee0ae600bb826c802ee000600bb8055802ee047a00bb841d802ee050600bb8325802ee004200bb82bb802ee04fe00bb83ce802ee038e00bb8011802ee107a00bb8048802ee01d200bb804f802ee013200bb804a802ee09ba00bb82e4802ee0d2600bb82b3802ee0ac600bb82af802ee0ab600bb8284802ee09d200bb8273802ee09d600bb8271802ee04f600bb8487802ee081e00bb82d3802ee083a00bb8210802ee0ca200bb8148802ee07b600bb82ce802ee007a00bb82ac802ee0aa600bb82ae802ee0b1200bb82b0802ee0aca00bb805d803360c7200cd80c18033602f200cd856d803360c7600cd83a580336100a00cd813180336040600cd813080336082e00cd805e8147a0177003d005dc15c4017708fb005dc2a8401770a75005dc231c0177046b005dc1fe40b31) (ReplayFast.packedGroup 3 0xbf805f8036e0b9200db80c78036e034200db85238036e0a4e00db80d88036e037a00db83688036e096600db83388036e0ec600db81058036e0412065e805fc02ac017f0045005fc000c017f0573005fc1364017f0021005fc26cc017f026b005fc2774017f018b005fc15c4017f0575005fc0214017f0487005fc192c017f04eb005fc123c017f062b005fc0a0c017f0229005fc07e4017f0665005fc036c017f0167005fc02ec017f00bf007cc01c401f30091007cc04b401f30115007cc027401f300fb007cc15c401f30575007cc15cc01f30577007cc199401f30285007cc094401f30085007cc09d401f3048f007cc1c2401f3091d007cc20fc01f307bf007cc1acc01f30629007cc159401f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e70022c138c008b027f0022c0d3c008b04330022c230c008b001f0022c2764008b096b0022c22ac008b055d0022c231c008b05610022c16640ac900218001800860a12002182738008609d6002182b98008609b200218487800860de6002182bb800860aea0021826e800860042004580c58011613ba00458022802ae047a00ab8055802fe0386) (ReplayFast.packedGroup 0 0x22c04b4008b00990022c025c008b05710022c15d4008b00850022c13a4008b))))
def a12 : List (Nat × Nat) := [(16,0x7101f20f004e82440fa041), (34,0x1c40a083cc1c00c0057027010007d02080b804001f), (84,0x7101e60f0070030015c08003e818008202d), (93,0x7101f20f006c02bc15a0a8050024812208e), (102,0x1c40a083cc1800ae04001f40e206102080b4040019), (110,0x7102820f305702b013c04902080c0058019), (112,0x7101fe0f907983c01c20ae)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb81b68036e0c9200db800f8036e12d600db80478036e012e00db804c8036e025a00db84558036e13b209208022c192c008b0045006dc01ac01b5004582b8801160aea0045804280116090e00458247801160232004580228023a01b70571006dc15d401b70085006dc121c01b7064b006dc13f401b704f9006dc123c01b7027f006dc15dc01b70091006dc03e401b70097006dc026401b7012d006dc192401b700ff006dc05a401b704db006dc130c01b701a5006dc036c02d701b90450405a60c92016982b8805a60aea01698042805a609d201698273805a609c60169813f805a6067e01698328805a6073e0169800f805a613b2016984b5805a60ab201698455805a6118e016982ae805a60b32016982b28158201b70693006dc159c01b70563006dc157c01b7055b006dc155c01b7090f006dc15dc01b70575006dc15cc01b704db006dc130c01b701a5006dc196401b70845006dc08e401b70867006dc0aa401b709c9006dc0364109d0045802280ea2017f0021005fc15c4017f0575005fc0214017f0487005fc000c017f064b005fc123c017f027f005fc15cc017f04d9005fc15dc017f062b005fc0a0c017f079d005fc071c017f00a7005fc0244017f0097005fc04b4017f00db005fc02fc02d3045100b4c1a1402d3040300b4c10dc02d3036d00b4c00fc02d3003b00b4c276402d3096b00b4c2dbc124100bf82b8802fe0aea00bf8042802fe090e00bf8247802fe0c9600bf8053802fe012200bf804f802fe013600bf82bb802fe017e0169808c805a602720169801d805a60152016981ff805a6083a0169801f805a60e420169826d805a60156016984388185202730571009cc15d402730085009cc121c0273048f009cc192c02730091009cc027c0273009d009cc026c02730693009cc159c02730563009cc157c027304eb009cc09d4027304f9009cc243c02730577009cc25240273032d009cc1554027309f5009cc21ac02730721009cc156402730871009cc19540273033f009cc1574027300ab009cc158402730927009cc18a40ac9011981a78046600760432805fc15c4017f0575005fc0214017f0487005fc123c017f064b005fc029c017f0091005fc04b4017f009d005fc025c017f010f005fc02fc0233086b008cc0464015100bf8325802fe0ae200bf82ba802fe010a00bf8243802fe091e00bf8048802fe012e00bf8096802fe021e00bf804f802fe013600bf82bb802fe017e013981ff804e6083a0139801f804e60e420139826d804e601560139843881852017f064b005fc15c4017f0575005fc0214017f0487005fc123c017f0091005fc025c017f012d005fc043c017f009f005fc026c017f0275005fc09fc017f0577005fc0464017f003f005fc1c84017f00bf009cc21c40273033f009cc0a44027303db009cc0364027309d9009cc1c0c0273096b009cc2dbc0273088f02dc404660a12011982748046609ce011982718046604fe01198379804660aea011982b980466065a011983278046605a6011984ec8046612d6011982ac8046602da01198463804660aba011980d8804660ac201198124804660aca011985b781662017f0577005fc136c017f0571005fc15d4017f0085005fc121c017f048f005fc192c017f0091005fc04b4017f009f005fc026c017f0097005fc13a4017f04e3005fc09fc017f05bd005fc13ac017f0275005fc13e4017f003f005fc1c84017f00bf008cc02ac02330871008cc1aa402330a1f008cc249c0233062905054043e0a12010f82748043e09ce010f82718043e04fe010f83798043e0aea010f82b98043e069e010f82198043e05d2010f84618043e13b2010f84b58043e02da010f82ae8043e118e010f80d88043e0ac2010f81248043e0aca010f85b78166201b70571006dc15d401b70085006dc121c01b7048f006dc15cc01b704d9006dc000c01b7062b006dc0a0c01b7064b006dc029c01b70091006dc027c01b7009d006dc026c01b70021006dc08dc01b7027b006dc036c021f00a90087c03fc021f04030087c2aac086d00ff8324803fe0ae200ff82ba803fe010a00ff8243803fe091e00ff8048803fe025a00ff804e803fe0aee00ff8385803fe01fe010f818b8043e01b20b48807fc15d401ff048f007fc04b401ff00fb007fc21fc01ff027f007fc1a0401ff0099007fc15c401ff0085007fc09d401ff04f9007fc011401ff08ab007fc016c124100a782a68029e014e0402806dc04b401b700a1006dc025c01b70573006dc136401b70003006dc18ac01b70283006dc008401b70571006dc15d401b70085006dc121c01b7064b006dc142401b7027f006dc08dc01b7027b006dc189401b700db007fc114401ff0685007fc100c01ff0437007fc0f3401ff036d007fc192401ff0b6d007fc00fc01ff09d9007fc25ac01ff099504904036e025a00db804f8036e013600db804c8036e012e00db82b88036e0aea00db80428036e090e00db83258036e04ea00db827c8036e091e00db813f8036e0aee00db807c8036e0c9200db806d803fe067e00ff8207803fe07d600ff81cf803fe003e00ff806c803fe13b200ff8381803fe12d600ff801f803fe0e4200ff8455803fe111e00ff8438803fe124e0920807cc0f1401f3062302194036e025a00db804b8036e0aea00db806d803e6062e00f981e2803e6075200f981c5803e613b200be806dc026401b70571006dc15d401b70085006dc192c01b704e9006dc139c01b704e3006dc09fc01b70045006dc188c01b70aa1006dc231c01b700bf006dc0cb401b7064f006dc007c01b7096b006dc156401b708ab006dc157401b70599006dc15940ac100bf82bb802fe09b600bf804f802fe013600bf82b8802fe0aea00bf8042802fe090e00bf8325802fe04ea00bf827c802fe04fe00bf801f802fe0e4200bf8438802fe015600bf8493802fe0c5200bf82b2802fe0ac200bf82ae802fe0ab200bf82aa802fe0dae00bf84b5802fe16de09208055c04540157009f0055c026c01570b4b0055c091c16cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c5007fc142401ff0adb007fc13a401ff04e3007fc09fc01ff05bd007fc13ac01ff0275007fc13e401ff00db007fc03fc02d700fb00b5c016c02d70acd00b5c1a0402d7087f00b5c18a402d7092100b5c2d7c02d700e30505403fe0ae600ff82bb803fe038a00ff8284803fe0de600ff819f803fe05c200ff80c2803fe029a00ff80b6803fe0eca00ff80d8803fe04ba00ff8407803fe04c606bc806dc13ac01b70573006dc136401b7090f006dc15dc01b7024f006dc136c01b704c3006dc1b6c01b7061b006dc20d401b7026b006dc084c01b7026f006dc145c01b700c302a4401160ae2004582ba80116010a00458243801160c96004582478011604fe004580228036e08a200db83428036e079a) (ReplayFast.packedGroup 2 0x5ae0c96016b82bb805ae0ae6016b8054805ae05f2016b820e805ae09b6016b8261805ae034a016b84228219a01ff0571007fc15d401ff0085007fc121c01ff048f007fc000c01ff064b007fc024401ff012d007fc045401ff00e9007fc027401ff0097007fc15cc01ff04d9007fc15dc01ff))))
def a13 : List (Nat × Nat) := [(34,0x1c407983c01c00ae054827813809104001f4082018), (83,0x1e60f005702a0082031), (85,0x2820bc05702b4122080038819c08203e01b80c005e029), (95,0x3880f9078038015c0a804881f4082018), (109,0xe205c01f20f305682a412208604001c40c2030), (124,0x1c4079838015c09e04001c40c0030), (127,0xe203e41c00a904f827012208003e81c40c204101800bc040018), (135,0x1c40be04701e60e006002f81700ae04f827010007d02080b8040018), (140,0x3cc1c00ae04e010405c021), (156,0x1c407982b815009c04882000fa07102080c005e01c), (180,0x38817c08f04701e60c0056027813808003e818408202c), (181,0x1c407983c01c00be05702a412208003e8180082018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10382b98040e03860103819f8040e0caa010380cb8040e033e010380668040e0eda010380ab81a3a017f0577005fc15cc017f0045005fc070c017f0003005fc016c017f0021005fc13ac017f027f005fc1364017f090f005fc15d4017f00bf0081c29dc0207018f0081c0684020706cf0081c291c020708070081c06cc0207050f0081c219c0207082b0081c0be4020702a90081c0b84020705c50081c1924020700d905a4402fe008a00bf8001802fe00b600bf8010802fe0ae200bf82ba802fe010a00bf8243802fe0c9600bf8284802fe091e00bf813f802fe0ae600bf826c802fe0c5600bf83ce802fe017e010381b38040e05f2010381ff8040e00e6010380488040e012e0103804c8040e025a010380878040e078a010380178040e10f601038081804e613b206aa8087c15dc021f05730087c070c021f090f0087c1bcc021f01650087c0614021f016d0087c06c4021f074d0087c0654021f05230087c12f4021f014b03ba4040e0a16010382ba8040e0ae20103800f8040e00360103847a8040e0a56010381318040e08920103810d820c2017f0571005fc15d4017f0085005fc121c017f064b005fc123c017f010f005fc1924017f003b005fc151c017f032d005fc0d7c017f00bf0081c01cc020700bd0081c03ec02070b410081c040c0cdd010f8087804e600e200248087c15c4021f05750087c0214021f04870087c123c021f064b0087c023c021f00e90087c15dc021f05730087c070c021f00a90087c0594021f05470087c02fc021f00d90087c2414021f02330087c0334021f02e10087c105c021f01850087c05b4021f00bd0087c1d3c021f0263028f4033602ca00cd82bb803360ae600cd80e1803360a1600cd827580336121e00cd83798033609b600cd80cb80336033e00cd84fe80336038200cd83b680336099200cd80bf80336032a050e805fc0594017f0577005fc15cc017f01c3005fc243c017f02a9005fc0cfc017f0655005fc0614017f016d005fc250c017f019f005fc2c3c017f052303a6400960ae2002582ba80096010a0025824380096091e0025832580096011e0025804d80096004a00bf806c82d22004b00250196402a6025a00a9804c802a6012e00a982bb802a60ae600a980e1802a60c9600a98275802a602d200a9833f802a6148a00a980cb802a6033e00a9810d81b32008b00030022c016c008b00210022c15c4008b05750022c0214008b04870022c192c008b048f0022c09fc008b00450054c02a4017f0451005fc1a14017f036d005fc00f4017f096b005fc11a4017f008f005fc025c017f0095005fc25b4017f07f90490402a60aee00a982b9802a6000600a98325802a604fe00a9826c802a600b600a98022802a6047a00a9841d802a60f3a00a980e3802a6004200a982b8802a60aea00a98042802a6090e00a98247802a6017e00a98066802a606ce00a980548043e083a010f801c8043e12d6010f82348043e09b6010f832c8043e011e010f83448043e012e010f841c8043e12da010f81248043e14be06aa8066c092c019b00210066c15c4019b05750066c0214019b04870066c000c019b064b0066c13ac019b048f0066c15cc019b04d90066c243c019b05770066c00f4019b008f0066c025c019b012d0066c0334021f02530087c20f4021f006b0087c136c021f04c30087c0d3c021f06870087c242c021f06db0087c09bc106900cd82b8803360aea00cd804280336090e00cd824780336000600cd832580336007a00cd804780336025a00cd808a80336013e00cd804a80336012e00cd80668043e04ea010f827c8043e04fe010f82bb8043e01fe010f819f8043e081e010f806c8043e12d6010f847e8043e08d2010f84858043e1202010f84308043e0ff2010f807a8043e00fe010f84908043e0e560926807fc092c01ff0573007fc136401ff04c3007fc069401ff0687006d402fe00b600bf82b8802fe0aea00bf8042802fe090e00bf8325802fe091e00bf813f802fe014e00bf8048802fe012e00bf805f803fe06ce00ff8219803fe07fe00ff801c803fe12d600ff8234803fe12da00ff801f803fe14be06aa805fc15c4017f0575005fc0214017f0487005fc123c017f064b005fc0244017f012d005fc027c017f0095005fc025c017f0275005fc13e4017f027f005fc15dc017f003d005fc02fc01ff0139007fc036401ff096b007fc23f401ff0469007fc242c01ff0901007fc218401ff07f9007fc03d401ff007f007fc248401ff072b0493402fe007a00bf82b8802fe0aea00bf8042802fe090e00bf8247802fe012200bf8096802fe013600bf804a802fe012e00bf813a802fe04fe00bf81a7802fe052a00bf81ef802fe07de00bf806c802fe12d600bf847e802fe08d200bf8485802fe16be00bf8480802fe0ff200bf807a802fe111e05b8802dc050c00b70145022840116017e00458010801160ae2004582ba80116010a0045824380116000600458325801160a1200458247801160ae60045826c801160de6004582bb80116008a005b80e28016e02d6005b802d803fe060200ff81b6803fe030a00ff80a6803fe02da00ff83b2803fe007600ff806c803fe036200ff812e803fe011e00ff8407803fe01d200ff813181f5200b70003002dc02fc00b70573002dc15dc00b70021002dc011400b701c5002dc05ac00b7005b007fc094c01ff083d007fc01ac01ff04db007fc130c01ff02e9007fc211410cd005b82b98016e09b2005b82bb8016e038a005b80018016e0a12005b856d8016e09d2005b82718016e04fe005b82de8016e0ae2005b82ba8016e010a005b82438016e0c96005b82758016e04ea005b827c8016e091e005b80488016e013a005b808a8016e025a005b806d8016e01fe005b808c8016e0076005b819f8016e00b6010f85668043e0c52010f82418043e10960a0a807fc15c401ff0575007fc021401ff0487007fc123c01ff0003007fc192c01ff0091007fc04b401ff0097007fc15cc01ff0577007fc071401ff04d9007fc03fc021d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1782b88005e0aea001780428005e090e001782718005e09ce001782748005e11c2001783258005e0a12001782838005e04ea0017827c8005e091e0017813f8005e0ae60017826c8005e04f60017805f8005e047a0017841d8005e0f3a001780128005e0b36001781b38005e0072001782348005e12d6001780478005e14c20017804b8005e012a0017808a8005e078a001784b68005e0a8e001783558005e08920017800b8010614be0041835f8010610020041812e801060a92004183c08010604d6004181098010607fe0041803980106008200a983fd802a601ea00a980798249a004b023d0012c15dc004b05730012c070c004b05710012c15d4004b00850012c121c004b064b0012c141c004b04eb0012c138c004b048f0012c243c004b06f30012c00f4004b008f0012c0274004b00250054c063c015301a10054c1b3c01530a470054c201c015308110054c0934015301b30054c143c015304d70054c20ac015302470054c02a402730071009cc03ec0f9d0025801e800960272002580388009202730571009cc15d402730085009cc121c0273048f009cc192c0273003d009cc023c0273012d009cc026c02730095009cc025c027304fd009cc13ec027304f9009cc09fc027300a9009cc040c027300d9009cc11a40273096d009cc242c0273096b009cc2d7c02730905009cc2404027307f9009cc03d402730233009cc160402730921009cc033402730591009cc2d2c07d5010380b28040e0aee) (ReplayFast.packedGroup 0 0x1780228005e00060017802d8005e0042))))
def a14 : List (Nat × Nat) := [(11,0xe203e41e00e004881f40e2041), (34,0xe203e41e00e005702440fa041), (45,0x1e60f007002040fa041), (102,0x7101e60af056827c12208c), (127,0xe205c01f20f305f02b415209104001c40c2030), (129,0xe203cc15e09f04e024405801c), (135,0x7101ec0b8057827c132091)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b82bb8006e0ae6001b80e18006e04a2001b80108006e0ae2001b82ba8006e010a001b82438006e0c96001b82758006e091e001b813f8006e121e001b851c8006e011e001b81b98006e07ca001b82b78006e0536001b804e8006e1262001b83148006e0aca001b82b08006e0aba001b82ac8006e0aaa001b82ce8006e0aa6001b82c48006e003600a980c7802a6034200a98367802a6148e00a984e7802a6100e00a98126802a600e200a98432802a61112057e800dc000c00370017000dc00a400370083000dc28e40037056f000dc24c40037027f000dc192c00370021000dc0dcc0037096b000dc15c400370575000dc021400370487000dc123c0037008f000dc04b400370097000dc276400370921000dc027400370045000dc15cc003704d9000dc26cc0037026b000dc1424003704eb000dc09d40037062b000dc1024003701f9000dc01cc0037001b0054c05940153010f0054c061c015303070054c02ec015304690054c239c015304250054c297c0153045f0054c03ec015307090054c247414dd001b80018006e002e001b80148006e0106001b80228006e1472001b82048006e00e6001b82b98006e09b2001b83158006e03f2001b827d8006e09f2001b84d98006e0e8e001b82b78006e1262001b83148006e0aca001b82b08006e0aba001b82ac8006e0aaa001b813f8006e0c96001b80108006e06e6001b84b58006e0ae2001b82ba8006e010a001b82438006e091e001b80478006e025a001b804b8006e13b2001b84908006e0132001b81328006e09d6001b813d8006e0cca001b831c8006e02ce001b85308006e003e001b800d802a6060e00a98290802a6031a00a98131802a6017600a98489802a6084a00a9813082d22010705770041c15cc010701c30041c142c010705090041c139c010704eb0041c13640107090f0041c1bcc010702290041c19d40107065f0041c19cc0107062b0041c1d04010707510041c1a74010702050041c063c010706cf0041c081c010702010041c06c4010705270041c1b440107014903b1400a6002e00298001800a601c200298022800a6028600288022c005c008b00210022c000c008b05730022c0db4008b04570022c28e4008b00390022c00bc008b03010022c0f34008b016d04ed400a600060029800b800a601c200298010800a609fa0029827c800a604fe002982bb800a60ae60029801480116008a008381258020e0152008381298020e107a008380358020e010600b9826d802e6098600b981a7802e6075200b98450802e6007200b9805c81712015300290054c000c015305730054c1364015309b30054c09ac015305710054c15d4015300850054c121c015306930054c159c015305630054c157c0153055b0054c155c0153064b0054c13ac0153048f0054c243c015300910054c0454015300a9005fc08f4017f0033005fc00e4017f06c5005fc263c017f034f005fc2104017f0107005fc0cfc017f0611005fc295c06b100a982b8802a60aea00a98042802a6090e00a98247802a6000600a98325802a6012200a9808a802a60ae600a9826c802a6136600a98135802a609d600a98487802a6015200bf805c802fe05d200bf8183802fe108200bf8083802fe05c200bf8308802fe14ae02f0805cc05b413b500a982b8802a60aea00a98042802a6090e00a98247802a6000600a98325802a6012200a98014802a60d2600a982b3802a60ac600a982af802a60ab600a982ab802a609d600a982b9802a609b200a98487802a6015200b98017802e6123600b984e4802e6075200b981ea802e603ea00b98420802e6147a00b980d28169a015306930054c159c015305630054c157c0153055b0054c155c0153090f0054c263c0153034f0054c2e1c06e50045801080116002e004580018011601c20045801480116048a004582b98011609b2004584d98011604d6004582b8801160aea0045804280116090e004583258011604ea004582478011604fe0045811b80116014e004580488011601360045804f80116022a0045809680116026e004580208011602360045841b80116172e0045830580116136200458314801160aca004582b0801160aba004582ac801161186004584fb801160c9e004585c380116020e004582a0801161666004583f8801160bf6004583de80116017200458423801160b6207e68014c000c005305730014c1364005309b30014c09ac005305710014c15d4005300850014c121c0053064b0014c13ac0053048f0014c09fc0053090f0014c28e40053008f0014c10ec005303730014c0f940053056f0014c0a6c005300970014c02540053012d0014c01ac0053096b0014c24c4005309d90014c18a4005309210014c1594005305610014c1574005305590014c15540053059d0014c154c005305890014c0104005302130014c1524005300290022c1a84008b04690022c03240d7d002982aa800a60006002982b9800a609b2002980fa800a613b6002980b6800a6147a0029831c800a6034a00298014819420083056f0020c24c4008306290020c1594008305610020c1574008305590020c116c0083043b0020c01ac0083009f0020c026c008305710020c15d4008300850020c121c008304e30020c139c008304e90020c2384008304fd0020c13ec008304f90020c15dc0083064f0020c2244008309f70020c1c84008308730020c1094008305830020c1634008304db0020c02ac0b1d001780108005e0ae2001782ba8005e010a001782438005e0006001783258005e0a12001782718005e091e0017813f8005e0ae60017826c8005e0de6001782bb8005e00b6001780228005e03860017800b8010608a2004183428010606da00418314801060076004184b5801060aca00418047801061192004182b080106012e0041804a8010601320041807480106025a004182ae8010613b2004182ac801061242004182aa8010616de00418396801060492004180d880106004a004181e68010602da004183508010608d207f88012c170c11e9) (ReplayFast.packedGroup 3 0xa98048802a6025a00a9808a802a6013a00a9800b802a609f600a9827c802a60ae600a9826c802a6136600a983a3802a603d200a98315802a603f200a9800d802a6048a00a98014802a6010600a98022802a604d600a98132802a6004200a98349802a60ace00a982b1802a60abe00a982ad802a60aae00a98275802a6121e00a98332802a602ce00a9805d802a6015200b9801c802e6005e00b984e4802e6071600b981cf802e6029e00b9807d802e608ee00b983b0802e6046607ca8054c1a4c015305670054c158c0153055f0054c156c015305570054c243c015305750054c263c0153033f0054c00cc015300fb0054c26b4015306b303df4006e0006001b800b8006e0052001b80418006e008a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4870054c192c015305090054c123c0153027f0054c15cc015304d90054c0244015301150054c04b4015301370054c02a40173010f005cc1b140173011b005cc182c017309b1005cc18a401730565005cc15840173055d005cc156401730555005cc1b5c017300390350402a60ae200a982ba802a6010a00a98243802a6091e00a98001802a60c96) (ReplayFast.packedGroup 1 0x43001b0010c000c004300170010c00a4004300830010c0114004300210054c15c4015305750054c02140153))))
def a15 : List (Nat × Nat) := [(11,0x7101f20f007002440fa041), (13,0xe203e41e009104001f4082020), (16,0x1c407c83c015009104001f4082030), (18,0x1c08d8611e079818407c03b010007c03a016), (20,0x7101f20f005702440fa041), (32,0xe205041fc0f305702a012208003f01c40d0041), (34,0xe203f81f20f004881f40e0041), (65,0xe203fc1f20f3078038415e091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298379800a605de00298316800a6006a002982a4800a6075e0029844c800a602f200298052800a60c76002980e0800a60f1a00298319800a602aa06448010c005c004300030010c192c004303f30010c08dc004300e10010c28dc004305770010c15cc004301c70010c109c004304410010c1424004304fb0010c1364004306f30010c0084005303550014c00a4008b004b0022c0bbc008b016d0022c0614008b0045002ac06c400ab09eb040b4012e0c96004b82138012e07e6004b811b8012e146e004b81aa8012e01b2004b802a8012e00d2004b82b88012e0912004b83498012e0ace004b82b18012e0b46004b84fb8012e0aea004b80438012e118a004b82b08012e0aca004b83148012e09d2004b82738012e04ea004b82718012e09f2004b82478012e04fe004b83128012e0aee004b82348012e157a004b858d8012e124e004b80758012e0d8e004b82088012e09b6004b80258015e0906005785628015e126e005784638015e0e56005782cc8015e049a0057803f8015e01020057851a821e2009704690025c0364009705710025c1224009705750025c2b1c009709290025c129c0097004b002bc166400af073504634015600d2005582b8801560aea00558043801560e420055809482402005302370014c005c005300030014c038400530a370014c192c005305730014c1364005305770014c071c005300210014c0d54005300d90014c109c005304410014c0fcc005300690014c15c4005306930014c159c005305630014c168c005309f70014c0a5c005304eb0014c0f840053090f0014c1564005305550014c1674005305530014c1624005303af0014c00a400ab02ef002ac004c00ab08b5055c400a600060029800b800a60c96002982b9800a609b2002982bb800a6038e00298070800a60042002981aa800a60ae2002981f9800a609120029811b800a6146e00298213800a6088200298284800a60a0e002982ba800a6008a002983c0800a604d600298014801560d8e04108014c000c005305730014c192c005300170014c1104005304270014c0384005302370014c28dc005303f30014c1364005305770014c071c005300210014c0d54005300450014c198c0053014f0014c1a0c005301e10014c13ac0053090f0014c136c005309430014c174400530029002ac015c0ec100458034801160ae2004582448011604ba004580fb801160a92004580788011601860045837b8011601ca0045807380116025e004585af824a2005300030014c005c005306830014c243c005304eb0014c15cc005304d90014c15dc005304db0014c250c005305d10014c13f4005305750014c192c005304410014c109c005305710014c021c005306930014c159c005305630014c168c005309f70014c0fcc005300690014c071c005300e10014c0084005303550014c0ebc0053001f0014c0154005305810014c13a4005304e30014c09fc005305bd0014c08dc00530a370014c1424005305070014c054c005300290022c1e04008b06630022c09ac008b01e10022c015c008b004502ea40156091e0055808e8015600aa005d80808177200af01e1002bc13ac00af090f002bc15dc00af0575002bc15cc00af0571002bc057c00af06db002bc199c00af01cf03c54011602a6004582bb8011609b60045806c801160c96004582138011607e600458034801160ae200458244801160d26004582b3801160ac6004582d18011613ee004582ba80116010e00458462801160ac2004582b2801160c520045827d8011609f200458247801160c4a004580b180116008a005783b38015e04720057858d8015e109e005782c88015e00960057802e8015e02260a9a8022c15dc008b04db0022c250c008b00690022c15c4008b04890022c2314008b05610022c1594008b05070022c13ac008b090f0022c1bcc008b05730022c05bc008b01750022c143c008b04d70022c1a54008b02470022c0674008b04b90022c28cc008b09290022c1e14008b062f0022c039c008b0803021e400a600d2002982b8800a6091200298283800a60ae60029826c800a60de60029812e800a603ee002980bb800a60a920029826b800a601e200298061800a6048e00298494800a601ce06f68010c192c004304270010c1104004303f30010c01a4004305710010c1224004306930010c159c004305630010c168c004309f70010c0a5c004304eb0010c0f840043090f0010c1564004305550010c1674004305530010c16240043050b0010c13a4004304e30010c13e40043027f0010c1bcc004305770010c15d4004305730010c1374004300210014c060c005308990014c05e4005300a50014c204c0053063b0014c07040053074d0014c289c005304110014c1a6c005306330014c08ec005302390014c21ac005302ef0014c08c4005300570558400860c9600218213800860882002181f98008600d2002182b880086091200218349800860ace002182b1800860b46002184fb80086052e002182758008607c200218487800860ab2002182aa800860b3a002182a9800860b12002182848008609f600218379800860ae6002181d7800860d060021800d8008605de0021800980086116a00218306800860d4a00218116800860cd20021840b806c200370577000dc137400370241000dc192c003704f9000dc15cc00370189000dc1a6c00370009000dc258c00370813000dc12bc003704b1000dc1e340037064d000dc077c0eb5001780018005e002e001b80148006e0106001b80228006e0286001b80018006e002e001b80148006e0106001b82bb8006e0ae6001b80e18006e09fa001b82758006e09f6001b84878006e003600218122800860042007180c7801c6034200718367801c6100e00718293801c60a1e0071829f801c6029200718297801c603c607628010c006c004302450010c000c004300170010c00a4004300830010c0114004304eb0010c15cc004304d90010c18ac004301f90010c008400e300730038c01c4015303eb0054c29140175) (ReplayFast.packedGroup 3 0x1b82ac8006e0aaa001b82208006e0a12001b82758006e09f6001b826c8006e121e001b83798006e07e6001b80348006e0042001b81228006e0036002981aa800a615fa0029806c800a60062002981d7800a602da002980d8800a6102e00298407800a613d600298131800a604060029812e800a603ee0029821f800a60a920029805e800a601e200298292800a6022e07d6800dc091400370003000dc038400370577000dc15cc003701c7000dc005c003704e9000dc138c0037027f000dc1364003704dd000dc00a4003704bb000dc006c008b0a270022c18fc008b0179033c400a60aee0029826e800a6048a0029811b800a601c20029851b800a60ae6002980e3800a60c9600298285800a609b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c50010c1584004305650010c139c004304e30010c0984004300d70010c034c0043043d0010c1664004307850010c2bac004301d30010c1204004304850010c11ac00430aef0010c23ac0afd001b811b8006e002e001b80018006e01c2001b851b8006e0aee001b82b98006e038e001b83258006e084e001b83498006e0ace001b82b18006e0b46) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5710010c15d4004300870010c0a5c004304eb0010c0f840043090f0010c1a4c004305670010c158c004305a30010c1564004305550010c1674004305530010c16240043) (ReplayFast.packedGroup 0 0x10c01940043))))))
def a16 : List (Nat × Nat) := [(11,0x3880f907802440fa041), (13,0x1c407f83e41e00ae054024410007d), (16,0x1b683880f3076034019e0c004602100fa071030817408002f016808003e019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83458006e0112001b81428006e0436001b80f08006e141a001b85178006e01f6001b823b8006e0e86001b85768006e003a001b806b8006e0036002180ae810f2003b0477000ec15d4003b0571000ec0224003b0489000ec123c003b0625000ec2b9c003b0acb000ec2b0c003b0ac9000ec1664003b04a5000ec231c003b0927000ec01441501001b84628006e0ac2001b82b28006e09d2001b82738006e09c6001b81308006e01ae001b80698006e01a2001b821e8006e118e001b83c88006e0b32001b82e58006e15d6001b811c8175a002b0003000ac192c002b0017000ac1104002b0577000ac15cc002b0015000dc0a0c0037013b000dc110c003701c7042140056002e00158001800560c9600158213800560d26001582b3800560ac6001582d1800560ab2001582aa8005608820015827e8005609d60015827c8005604fe0015811b800560ae60015826c80056121e001582bb800560aea0015800a8006e0886001b851c8006e1082001b81228006e0822001b826d8006e0036001d8125800760986001d80d2800760cb2001d8450800760372001d8011800760056001d8343800760d12001d857e800760db6001d851b80076106a001d83ad8007603ce065a800dc109c00370441000dc110c00370107000dc09fc003708c5000dc158400370565000dc15d400370571000dc26bc0037011b000dc28e400370087000dc18a400370693000dc159c00370563000dc168c003703e1000dc09d4003704f9000dc123c00370573000dc1364003703f3000dc18ac003709f7000dc122400370069000dc1e74003705df000dc1a34003707bf000dc03cc00370927000dc2c8c00370479059240056002e00158001800560c96001582138005608820015827580056046e001582b98005609b2001582bb80056038e0015807080056146e0015800d80056002a001d812280076003a0021811e80086005600218208800860d920021840d8008610ce0021853f8008606aa0021801880086075e002180b6800860c76002180bf81d32003b0245000ec15dc003b0573000ec071c003b0693000ec159c003b0563000ec192c003b05a3000ec1564003b0555000ec1424003b04eb000ec243c003b02ef000ec2bf4003b001d0010c00d4004304dd0010c008c004305c90010c0ebc004304110010c05e400430adb0010c18ec004300fb0010c01940043074b0010c2014004302630010c080c004302610010c10fc004300bd0010c14a40043011703eb4005600360015811b80056002e001580018005601c20015851b800560aee001582b980056038e0015832580056084e0015814b8005609d6001581f080056121e00158349800560ace001582b1800560b46001582ac800560aaa001582ce800560aa6001582c4800560882001580108005606aa0015800a8011605de00458015801160822004583648011601f60045840d8011610ce004581188011600ca004580228012e075e004b80b68012e030a004b831d8012e02fe074c8022c0364008b0ab50545400ae0aee002b82b9800ae09b6002b8261800ae034a002b84228219a002b0237000ac005c002b0003000ac0384002b0a37000ac192c002b0021000ac0d54002b00d9000ac006c002b0577000ac15cc002b01c7000ac15c4002b0575000ac109c002b0087000ac2314002b0561000ac1594002b0441000ac1424002b04fd000ac13a4002b04e7000ac13ac002b04e3000ac13e4002b048f000ac09fc002b04d9000ac243c002b0469000ac00a4002b03af000ac2b6c002b00150015c093c005704db0015c130c005701a50015c19640057061b0015c1b6c005708a10015c1a24005702130015c20d40057024d0015c20e4005705490015c09bc00570a510015c0924005700c30015c26ac005708c70015c2a540b31001582348005601b2001582b8800560aea0015821380056010e0015814b8005609d6001581f080056121e00158349800560ace001582b1800560b46001582ac800560aaa001582ce800560aa6001582c480056118a001582b0800560aca001582748005609ce0015827180056091e001582088005613ce0015807d80056151e001585488005614a200158463800560b32001582538005601960015843f80056158e0015844e8005602460015823e80056002a002b83f781a92005304690014c15d4005305710014c1ccc005300130014c213c0053062f0014c00ac11e90021800d80086046e0021800b8008600060021807080086146e002182bb800860ae6002180e3800860c9600218213800860d26002182b3800860ac6002182d18008608820021827e8008609d60021827c8008604fe0021826c800860aea0021826e800860046002182e4800860822002183a18008613ce0021807d8008600520021801080116047a0a7e8014c192c005305770014c15cc005301c70014c008c005304110014c0194005304dd0014c1724005305090014c060c005301790014c2b6c0053063b0014c1d2c005308050014c098c005302030014c09840053043f0014c02f4005305290014c045c0a3d0021800b800860006002183258008605de002182208008600ca0021807d800860ae60021826c800860aee0021826e800860b920021811b80086146e002182b8800860aea0021804380086118a002182b0800860aca002182748008609ce002182758008609c60021824780086121e002181d7800860d060021800980086150200218463800860052002182a2800860eee002180108011602a2004580f08011602ba004580aa801160cce0045828780116039e07888014c09ac005302130014c1524005300c30014c033c005309ab0014c145c0053062f0014c045c0fb1002183258008605de0021807d80086046e0021851b80086118a002182b0800860aca002182738008609c6002182ba80086091e002182b88008604ba002183bb8008603c200218010800a600520045824080116090a0045856680116024e060e8014c122c00530acb0014c1aec005305990014c048410fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b826c8006e0aea001b82b88006e05de001b83168006e0a92001b800d8007606aa001d806c8007608d2001d800e80086075e002182a380086087e0021805e80086152e00218546800860b32002184638008611fa0021807282b52003b0575000ec15c4003b008900144006e0c96001b81f98006e0882001b80a08006e0aee001b82b98006e0386001b81288006e052e001b82758006e07c2001b84878006e0d26001b82b38006e0ac6001b82d18006e0ab2001b82aa8006e0b3a001b82a98006e0b12001b84628006e0ac2001b82b28006e0c52001b827e8006e09d2001b82738006e04ea001b82718006e09f2001b813f8006e0aea001b82b88006e09ba001b80518006e142e001b81d78006e0d06) (ReplayFast.packedGroup 2 0xec1a4c003b04f9000ec15cc003b0241000ec1a6c003b0189000ec258c003b0813000ec12bc003b064d000ec095c168d001b80018006e0c96001b800b8006e0882001b811b8006e002a001b80418006e146e001b80a08006e118a001b82b08006e0aca001b82748006e09ce001b82718006e0ae6))))
def a17 : List (Nat × Nat) := [(10,0x3880f907802b812207d), (13,0x1c407f83e41e00a804c02440fa020), (14,0xd0e1c407e03cc1c00bc05c02bc1580a804e826412204e), (21,0x7101e60be05682a4132091)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298498800a6007e00298033800a60c5200298049800a60aca0029804a800a601360029804e800a60ac20029845b800a61432002982ae800a60a92002982ac800a603e6002983d4800a60aaa0029822a800a60506002982ce800a60aa6002982c4800a615d200298029800a60de200298231800a6120a00298411800a612920029805281092004705710011c15d4004700850011c121c0047048f0011c15cc004704d90011c006c00470a390011c04fc0047001d0011c26cc004709650011c09ac004705490011c008c005300330014c0e2c005303a90014c00fc005300670014c0014005300910014c026c0ee1002382b98008e09b20023800e8008e1366002381358008e04ca002382b88008e0aea002380428008e090e002383498008e0ace002382b18008e0abe002382ad8008e0aae002382758008e121e002381748008e0572002384cd8008e057e002381438008e05a6002380178008e13ea002382cf8008e00ce002383928008e135a002382c98008e01220023823c8008e08f6002382c48008e013e0023837e8008e0c6205ec800ec02dc003b02f9000ec00dc0571001b82758006e121e001b821d8006e07ca001b82b78006e0536001b82048006e060e001b81ea8006e1262001b85bc8006e0c52001b82c48006e0aca001b82a98006e0ac2001b82ce8006e0aba001b82ac81552002f0015000bc000c002f0509000bc13ec002f0573000bc1364002f06f3000bc15dc002f01c7000bc089c002f06b9000bc14f4002f021d000bc087c002f0017000dc19cc003705c1000dc05b400370185000dc06c400370817000dc12dc003704b503b14005e002a001780018005e0ae60017826c8005e044e0017835c8005e0aee001780e38005e0a7a0017810f8005e043a001781358005e0b9a001781318005e0e82001782b88005e0aea001780428005e090e0017839f8005e0c96001782858005e09fa001782478005e046e001783798005e1076001781038005e04020017833f8005e103e0017833b8005e0d920017833d8005e102a001780e08005e047e0017800c8005e002e001b80198006e05d2001b81698006e05e6001b800881902002f0487000bc005c003700990049400660c7a0019803680fba002f0809000bc1f0c002f02e9000bc004405e500158001800560c960015827e8005609d60015827d80056046e00158487800560aee001582ba800560ae60015800b80056002a001980e1800660032001b82218006e1472001b81228006e0036001d80c7800760342001d836780076148e001d8403800760a4e001d80d98007610ce001d8287800760a62001d8010800760292001d829780076146e001d80f181d8a00370003000dc192c00370017000dc006400370443000dc28e400370245000dc09fc003708c5000dc158400370565000dc110400370575000dc15c4003709af000dc04ec0037011b000dc022c00370015000dc18a400370509000dc13ac0037048f000dc15cc003704d9000dc15dc003703f3000dc18ac0037079d000dc07e400370663000dc07a40037001b000ec0bbc003b010f000ec2094003b014f000ec1a0c003b068b000ec08ec003b0167000ec2bfc003b00bb000ec1d84003b09b1000ec1044003b0233000ec049c003b00fb000ec11dc0f95001b80018006e0ae6001b800b8006e0c96001b82208006e07e6001b800c8006e04fe001b826c8006e0c56001b83ce8006e0d1a001b80fc8006e0ae2001b82448006e0886001b851c8006e048a001b84628006e0ac2001b82b28006e0aea001b84d78006e0276001b808d8006e002a001b83148006e09d6001b82478006e0c4a001b800d8007606aa001d801680076075e001d80b2800760176001d82088007601f6001d823b8007600de001d8583800760f7e001d82528194a00370003000dc15cc00370017000dc192c00370441000dc0fcc00370019000dc09fc003704d9000dc18ac0037079d000dc1a34003701f9000dc15c400370489000dc110c00370a39000dc0914003708c5000dc158400370565000dc15d4003709af000dc04ec0037011b000dc022c00370015000dc0a5c003704eb000dc0f840037090f000dc1a4c00370567000dc158c003705a3000dc156400370555000dc167400370553000dc162400370629000dc123c00370577000dc277400370a17000dc1a0c0037068b000dc2bfc00370167000dc26c4003700bb000dc049400370127000dc04ac00370411000dc11dc0037070f000dc2ba40f990019800a8006600060019832580066002e00198462800660ac2001982848006609d60019813f80066046e001982b98006609b2001982bb800660aea001982b88006601060019851b8006600360019800c800760042001d808780076075e001d8341800760062001d8142800760436001d81aa80076145e001d826e80072004305770010c15cc004301c30010c1a4c004305670010c158c0043064b0010c168c004305590010c1554004304eb0010c243c004302ef0010c2bf4004300350010c028c075d001b82bb8006e0ae6001b80e18006e09d6001b84878006e031e001b80d08006e0d9e001b84038006e0a4e001b82878006e0a62001b84158006e04360682800cc000c0033064b000cc005c00330441000cc08dc00330015000cc020c00330a37000cc050400330577000cc15cc003301c3000cc094400330297000cc13ac003303e1000cc243c00330693000cc159c00330563000cc168c00330559000cc15540033059d000cc154c00330589000cc231400330561000cc159400330509000cc13a4003304e7000cc138c00330575000cc123c0033027f000cc136400330571000cc0fcc0033001b000cc043c003303af000cc1a0c0033068b000cc022400330285000cc086c00330a0d000cc1b2c0033024f000cc1b24003300fb000cc11dc00330263000cc007400330355000cc03640033001f000cc1ad400330af1000cc1484003308ab000cc0064004305990010c231c0043011f0010c1a04004305f50010c048c13d9) (ReplayFast.packedGroup 3 0x4b80528012e0122004b838f8012e083a004b82c08012e127e004b838481642008b05730022c15dc008b01c50022c15c4008b05750022c0214008b04870022c1a4c008b05670022c158c008b055f0022c156c008b064b0022c123c008b02370022c243c008b02f90022c0ba4008b099b0022c0b4c008b003b0022c019c008b02a90022c0244008b00a50022c026c008b009d0022c027c008b0aab02d3400a60ae6002982bb800a6000600298325800a6002a0029800b800a60046002980e2800a60ae2002982ba800a6010a00298243800a60e7e0029812e800a60a1200298283800a609d600298247800a609b200298487800a614720029821d800a607ca002982b7800a6053600298204800a6060e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45832580116002a0045800b801160046004580e2801160ae2004582ba80116010a004582438011604e6004582718011609ce004582748011611c20045827e8011609f60045827c80116091e0045826c8011604f60045841d801160506004580228012e007a004b801c8012e0b36004b82198012e07fe004b822a8012e06ce004b80338012e0236) (ReplayFast.packedGroup 0 0x458014801160ae6004582bb801160006))))
def a18 : List (Nat × Nat) := [(10,0x1c407c83c012207d), (11,0xe203fc1f20ae05402440fa041), (12,0x3cc15c0ac054010406202d), (13,0x3880fe07982b815009e04c01f808203c), (14,0x1e60e004f0260082021), (16,0xe203cc15e0980488184080021), (17,0xe203f81f20f3078830015c0a804f02600fa041), (20,0x1c407c82b815009804881f4082020), (34,0x1c407c838015c0a804c02440fa041)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5490025c0014009700510025c01240097004d0025c017c0097007d0025c012c00ab07eb002ac01ec00ab0131002ac04cc00ab046b002ac1bf400ab07c1002ac01fc0f89005183258014607e600518177801460a920051800280146091600518448801460ee2005183e88014608220051812980146048e005180ad801460bae0051825f8190a009700490025c0494009709f303f5400a6002e0029800a800a6000600298284800a609f6002982b9800a609b200298379800a60aee002980e3800a6044e002982e6800a60d72002983a0800a60a7a00298496800a6043a00298341800a6043e00298100800a61076002980b6800a6030a002980d8800a6102e0029825b800a6096a0762800bc0054002f0003000bc1424002f04eb000bc15cc002f04d9000bc243c002f0577000bc005c005301c30014c068c0053003b0014c00a4009702110025c063c009706cf0025c19ac00970adb0497400ee0006003b800a800ee0aee003b82b9800ee0386003b8011800ee0e7e003b8284800ee09d2003b8273800ee09b2003b82ba800ee0ae2003b80fa800ee12ce003b8087800ee0d46003b83b5800ee050a0a088014c000c005300150014c005c005305770014c15cc005301c30014c008c005301a30014c1cfc005304e90014c139c005304eb0014c138c00530029001dc091400770b03001dc1a8c00770165001dc2c3c0077003b0025c07b4009709650025c1d8c0097075f0025c12ac0dd9003b8487800ee0aee003b83bb800ee0d2e003b80f5800ee0c8a003b83a5800ee0ec6003b82558148a005300030014c0054005300170014c15dc005305730014c070c005300230014c15c4005305750014c0214005304870014c1cfc0053025d0014c192c005304eb0014c123c005304d90014c28e40053056f0014c1024005303070014c24c4005306290014c1594005305610014c1574005305590014c00a4007709b3001dc25940077026b001dc152400770005001dc258400770093001dc01b400770651001dc291400770197001dc252c00770a41040f400a600060029800a800a6002e002982bb800a60ae6002980e1800a600460029851c800a60ade00298498800a6060e002982b8800a60aea00298042800a6090e0029839f800a604ba00298325800a609ce00298271800a6091e0029813f800a609b20029841d800a608aa002983bb800a605060029810a800a6011e0029804b800a6012a00298014800ee0146003b81b9800ee12d6003b8234800ee11fa003b83fc82482005301eb0014c0c1c005305770014c15cc005301c30014c09cc0053064b0014c13a4005304e70014c13ac005305750014c15c4005306a30014c1dac005303d50014c0a14005301670014c0864005307230014c2c0c005308af0014c252c0053071d0014c076c005301bd0014c06cc0053079b0014c08e4005306990014c0754005301d703d14008e044e0023810b814f2002f0571000bc15d4002f0085000bc121c002f0003000bc15cc002f0015000bc1cfc002f064b000bc123c002f027f000bc1364002f00170011c0844004701a90011c24b4004709b30011c0a0c004702270011c008c005305430014c2bdc0053014d0014c0914005301890014c1e5c00530a390014c023c005303730014c09240053056f0014c1154005300970014c04b40053096b0014c2dbc005309d90014c24c412410023800a8008e00060023800b8008e125a002381138008e0506002380d48008e0422002382b88008e0aea002380428008e090e002383258008e09d6002382478008e046e002382b98008e09b2002384878008e0aee002380f58008e02a2002383d58008e0f2a002383cb8008e0996002381238008e098a002381248008e0356002380c88008e0a1e0023833d8008e048a0023851c8008e011e0023821d8008e084a0023804f8008e1016002380318008e009e002381378008e0a3a002381388174a002f0571000bc15d4002f0085000bc121c002f0003000bc15cc002f0015000bc1cfc002f064b000bc1424002f04e9000bc139c002f04fb000bc1364002f06f3000bc15dc002f00170011c008c005301f50014c259c005305490014c00a400770245001dc012c007701c5001dc05b4007701b1001dc205c007704b7001dc12d40077080f001dc1ffc00770263001dc1a5c00770119001dc079400770763001dc1d8400770253001dc069c00770233001dc00ec00a303ff0028c115400a3041d0028c046c00a3013f0028c11dc00a3093b0411400ee091e003b80a2800ee00760051804880146065a0051819f80146013a08228025c0914009705710025c15d4009700850025c121c0097064b0025c13a4009704e30025c09fc009705770025c00e4009700450025c019c0097002f0025c1374009704bb0025c277c00970a270025c091c009701bb0025c251c0097009b0025c1884009702830025c04fc0097014502f5400be0c92002f81b3800be005e03c48022c0ffc008b003701c5400e608660039801b80ea2005305710014c15d4005300850014c121c0053048f0014c28e40053043b0014c1024005304550014c019c005301450014c024c005300970014c026c0053012d0014c251c005302470014c277c00530b5f01b94008e002e002382b88008e0aea002380428008e090e0023800a8008e0006002383258008e091e002382b98008e09b200238011800a6005200398022800e61366003984b2800e613ba00398135800e60a9200398362800e6027e00398025800e60072005181a780146065a0051801f8014600ce005180028014601220051804d81dc20097013f0025c15d40097011b0025c15c4009700850025c121c009706930025c159c009705630025c157c009702750025c123c0097027f0025c243c009705730025c0ba40097099b0025c0afc009702870025c0b4c009702a90025c27d4009700670025c02440097071f0025c1c940097009f0025c02840097012d0025c04dc009704830025c11ec009708b10025c2214009709d70025c1fd40b71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b857e8012e141e004b80f58012e1132004b80528012e0c76004b831a8012e0822004b84f38012e04a6004b849f8012e137a004b849e8249a005b05710016c000c005b06930016c159c005b05630016c192c005b00170016c168c005b09f70016c0fcc005b02ef0016c122c005b00290016c110c005b0a390016c0914005b05750016c109c005b00870016c0a5c005b04eb0016c0f84005b090f0016c1564005b05550016c1674005b05530016c1624005b08c50016c1584005b05730016c0054005b073f0016c0974005b02370016c1364005b06250016c15dc005b03af0016c1a0c005b00350016c004c005b002d0025c079400970a370025c0d54009709b30025c2594009704dd0025c09ac0097) (ReplayFast.packedGroup 2 0x12e0ae6004b82bb8012e038a004b83258012e0886004b851c8012e048a004b82ba8012e0236004b82138012e118a004b82b08012e0aca004b83148012e0d26004b82b38012e0ac6004b82d18012e0ab2004b82aa8012e09ce004b82758012e04ea004b82718012e09f2004b82478012e046e004b84878012e146e004b83bb8012e027a))))
def a19 : List (Nat × Nat) := [(11,0x1c407c82440fa041), (17,0x1fe0f907983c417c0af), (20,0x3880ff07c82b812207d), (22,0xe203e415c0a804f026012207d), (23,0x1e60e004f0270082021), (28,0x3cc1c00ae04f010405c021), (29,0x3880f9057826412207d), (34,0x3cc1c00a804f0104050021), (37,0x1c407f03cc1e20e006c82b813e09804881f4080026)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f0000c00a40003002d0000c00c40003097b0000c00d4000303190000c246c0003038d0000c0f3c000303790000c209c000305550000c27d4000307210000c0004007705a1001dc156400770871001dc154c0077055d001dc162400770561001dc2d7400770565001dc014c0077072b04aa400d60ae200358243800d612f600358394800d6121e0035835d800d6110600358235800d61372003582c4829d2006300a10018c0264006300970018c15b4006309310018c1b84006305670018c158c0063055f0018c243c006305750018c15c40063099b0018c1b4c006302fb0018c0aac006302bb0018c27d40063001f0018c1a44006305f704ba400a606a200298175800a608d20028800ac0054006305770018c1ca4006301ef0018c07c4006304ed0018c0894006305730018c0744006308210018c0974006301c70018c0884006304d90018c137400630a110018c05f4006300170018c0a0c006307a90018c1d44006304d50018c13d40f49001783798005e0aee001781128005e09ba001782b98005e038e001780be8005e0382001781268005e0ae2001782ba8005e010a001782468005e090e001782888005e0006001780478005e001a0017804e8005e02b6001780aa8005e102a001782828005e10620017827a8005e0f4a0017811c8005e00520017800b800c6115e003181db800c6071a0031844b80e82005302eb0014c22bc0755001582bb800560e52001580f78005603e20015827680056044a001582b98005603a2001584108005604ba0015858580056038e00158110800560aea001582888005600060015826c800560f360015826e8005602c2001580be80056001a00158141800560f52001583a88005609aa0015827a81e8a001b05770006c0894001b06f30006c1374001b05730006c071c001b017d0006c0704001b024d0006c15c4001b05750006c1444001b048d0006c0214001b07290006c2c2c001b025f0006c0054001b04870006c00b4001b00930006c005c001b00290006400b600d6002d803381012001b05710006c15d4001b00850006c121c001b048d0006c15dc001b05110006c023c001b04dd0006c0054001b000d0016c114c005b062301e3400a60aee002980be800a609ba00298112800a60e52002982ba800a6091a00298288800a60ae200298138800a610620029827a800a60a6a002983d1800a6047200298457800a6079e0029808480ef2001b00950006c25ec001b009f0006c1b7c001b05fb0006c1474001b07b70006c0e34001b04070006c010c001b000d0014c1aec00530b5502ff4005e013e0017804d8005e0ada001784988005e0dc2001782b38005e0ac6001782af8005e0ae2001782ba8005e010a001782438005e121e001781818005e1336001781828005e05820017816a8005e00d6001784fa8005e0af6001783908005e13f6001783958005e10ee001784388005e149a001784a98005e04e20017830c820c2002b056d000ac24c4002b0487000ac0bac002b08c3000ac10e4002b0435000ac0eac002b055d000ac051c002b067d000ac2d54002b0561000ac22bc002b0565000ac11b4114d0003811b8000e0ae60003826c8000e0aee000380018005609d60015832580056002a0017800b800a60052002d80e1800b60346002d801d800b60046002d8221800b61472002d8122800b60042002d8581800b6146e002d8351800b61366002d80f6800b612ca002d80b2800b60422002d8587800b60ec6002d83af800b6095606ec8014c000c0053064b0014c005c005308c50014c1584005305650014c18a4005306930014c159c005305630014c168c005305730014c00540053073f0014c1424005304fd0014c13a4005304e70014c13ec005304f90014c15d40053048f0014c09fc005302370014c1364005306f30014c15dc005305710014c109c005300870014c00a4005b04430016c28e4005b011b0016c0914005b002d0018c07d400630af70018c28dc006303f30018c27dc0063013d0018c00c4006b01c5001ac05b4006b01b1001ac205c006b04b7001ac12d4006b080f001ac098c006b0697001ac0794006b0763001ac1d84006b0253001ac069c006b0233001ac24f4006b0411001ac279c006b0731001ac1604006b09bd02c8400c6046e0031851b800c6048a003182b8800c60aea00318325800c6084e00318043800c60d26003182b3800c60ac6003182d1800c609d200318271800c60aee003181d7800c60d0600318018800d603ca003581aa800d612c60035826e800d60976003584ef800d60c9a00358414800d6144e003582e7800d602ba0035811f800d60376003583ad800d60ec200358004800d604a60035811a800d613ce05e08016c000c005b064b0016c005c005b00290016c110c005b0a390016c0914005b06930016c159c005b05630016c168c005b05590016c1554005b05730016c0054005b073f0016c139c005b04eb0016c138c005b02370016c1364005b090f0016c15dc005b02ef0016c00b4006b0211001ac06a4006b09b3001ac28dc006b0777001ac00d400930afd0024c07ac009301510024c0ebc009304dd0024c17240093063b03b1400b60ae2002d800b800b60006002d8325800b605de002d8245800b60052002d8221800b61472002d8122800b60aea002d808d800b6084e002d8043800b60d26002d82b3800b60ac6002d82d1800b60ae6002d800a800b60e7e002d812e800b60a12002d827d800b609b2002d8379800b60aee002d81f9800b613ee002d801680126038a00498025801261366004980f68012612ca004984ee8012604d6004982a48012606aa004980028012608d2004980268012600920051809a801460fd60051811d8014600f2005184748014603620051821f80146102e0051825b80146021a005183a78014604c6051a8026c192c009b03f30026c15c4009b02ef0026c122c009b05770026c2244009b07710026c1f44009b04110026c094c009b02470026c136c009b05d70026c171c009b01590026c12b40eb5) (ReplayFast.packedGroup 3 0x1580e88005609da001584108005604be00158112800560ada00158498800560dc2001582b3800560ac6001582af800560ab6001582ab80056002a00498000801260506004983d4801260ef2004983a880126099e0049858c8012609ee004980e0801260a0a004983d0801260a02004980d88012604760049801d801260086004980168012601260049804a8012601320049804f8012611260049801a8263a008704390021c051c0869003b8181800ee028e02fa8000c15b4000309310000c1b84000305670000c158c0003055f0000c156c000305570000c1ca4000305710000c15d4000300850000c1234000304870000c15dc000305110000c243c0003008f0000c0254000300990000c026c0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b0024c1554009309f50024c1c84009305590024c21c40093055d0024c1584009305650024c2554009300ab0024c21f405c500158394800561616001582bb800560ae6001580e380056044200158140800560ae2001582ba80056010a0015824680056090e001582888005600060015826c80056121e001583798005604ba001580f78005603e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9b0024c15b4009309310024c1b84009305670024c158c0093055f0024c15c4009305750024c0214009304870024c243c009303030024c266c009302eb0024c0b540093) (ReplayFast.packedGroup 0 0x24c027c0093))))))
def a20 : List (Nat × Nat) := [(0,0x7101f80f007002b815009e04e026010007c02d0160082020), (1,0xe203e412207d), (6,0x7101fe0fc07c83c81e00db06a02b815009e04e826011808003e0160082020), (10,0x3880ff07c83c81e00d906482b815009e04c0244082020), (11,0xe203fc1f80f907903c01b60d406602b81500a004f02741300910400160082020), (20,0xfc06002b813c09c04c02000f805802080f006e02e), (22,0x3f01e00a803e010406202f), (24,0x38814107e038015c0a804f027013007c02d00e0040018), (26,0x71025c11e08c03f013809803e0160082030017808003e019), (29,0x7e03c01c009804081f0082018), (33,0x7e03c01c00ae04081f008202e), (36,0x1c40a083f01e00bc05702a013009104001f0082018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5783728015e0e42005783fc8015e00020057823b8015e08f6005780658015e0742005785b3816e2001f002d0007c15c4001f05750007c0214001f04870007c1234001f05770007c1444001f008f0007c0284001f009f0007c0264001f00950007c025c001f056d0007c1ca4001f00350007c003c00af04ed002bc097c00af0055002bc188c08a5005582b8801560026005582ba80156010a005584878015611f6005580638015612ea0055836a801560dd60055806f823d2003f0571000fc15d4003f0085000fc121c003f048d000fc15dc003f0511000fc023c003f0099000fc025c003f0351000fc10d4003f03ab000fc00a4003f001f002ac1bac00ab0013002ac037c0a410031804c800c6012e003182b6800c6126200318370800c60ace003182b1800c60abe003182ad800c60aae00318394800c60ae2003182ba800c6010a00318243800c6121e0031817d800c605d600318155800c6051200318160800c6057600318018801560b3e0055839a801561212005582c98015608de005582c481bf2002305730008c1364002302210008c0054002307ad0008c2434002307290008c2c2c002305710008c15d4002300850008c1234002304870008c15dc002305110008c000c00230011002ac0a0c00ab003b002ac010c00ab07a9002ac1dfc00ab002d002ac143400ab0093002ac025400ab0099002ac026c00ab009f002ac028400ab0115002a400460aee0011826e800460006001182b980046002a00118486800460ada0011826c800460442001183d6800460e5200118585800460ae2001182ba80046010a0011824680046090e0011828880046121e0011837980046011e0011804a8004601320011804d80046013e0011805080046022a00118024800460022005781358015e041a0057827f8015e04da005780258015e005a0057802a8015e0a1a005782608015e126a0057826b8015e048e005784948015e0802005782028015e119a005781fb8015e0ab2005783088015e0182005782ae8015e020a0057828b8015e0ac20057807b8015e12aa0564802ac000c00ab002d002ac15dc00ab090f002ac083400ab04ff002ac088c00ab026b002ac137400ab0729002ac2c2c00ab0573002ac071c00ab06f3002ac014c00ab01c1002ac05f400ab04ed002ac003c00ab03cf002ac0f1c00ab07fd002ac0ef400ab053500ff4014e005a005382bb8014e0446005381358014e0e52005385858014e0ae2005382ba8014e010a005381268014e0e7a005380cc8014e10620053829a8014e009a0053843b8014e007e005382008014e0ffa04048026c0fec009b0891020c4012e0ae2004b82ba8012e010a004b82438012e091a004b82bb8012e0a22004b80478012e01d2004b804a8012e0006004b82b68012e1262004b84618012e0872004b821a8012e0756004b8025801360aba004d847d80136126a004d82b080136085a004d82b2801360182004d848182532002300030008c15cc002300150008c2434002305770008c1374002305710008c15d4002300850008c121c0023048d0008c14440023008f0008c0124002300a10008c027c002300990008c02540023056d0008c24c4002306e10008c159c002305630008c157c002304d90008c0884002307ad0008c1ca400230b0b0008c08dc002306250008c1e04002309190008c13540023004b0008c00b40023000d0008c0134002304ed0008c003c00230a9f0008c0e34002303cf0008c1554002309f50008c22cc002307210008c15640023055d0008c1584002305650008c2554002300ab0008c21f40741000f812d8003e0ada000f84988003e0ae2000f82ba8003e010a000f80098003e001e0011820080046119a0011847d8004611ee001182ac80046114e001182ae800460aca05608007c15c4001f05750007c0214001f08eb0007c004c001f025b0007c15b4001f09310007c1ca4001f04870007c243c001f06250007c00fc001f0a670007c01ec001f02350007c0044001f000f0029c128400a70053002ac232c00ab03e3002ac112c00ab0299002ac23dc00ab05ff05414014e0a6a005380f08014e0a72005380e680762009b05770026c1374009b05730026c071c009b05710026c15d4009b00850026c000c009b06f30026c0894009b017d0026c0704009b024d0026c0144009b04f50026c20c4009b02710026c013400a706df01c6401460f4a005180b081e8a009b05710026c15d4009b00850026c1234009b04870026c15dc009b05110026c243c009b02710026c14e4009b06df0026c1be4009b001101fd400360006000d8394800361616000d82bb8003609ba000d82b8800360aea000d804280036090e000d8246800360a22000d8047800360092000d802580036005a000d804f800360136000d804a800360ada000d8498800360dc2000d82b3800360ac6000d82af800360ab6000d82ab80036046e000d84878003612f6000d80068013609da004d812d80136002e004d854f80136071a004d81e78013606f2004d82aa8013613ea004d839080136116e004d82d0801360ab2004d8438801360aa6004d82ae801360b12004d82b08013615d2004d82b28013600a6004d839582552002f0571000bc121c002f0575000bc0214002f048d000bc15dc002f0511000bc023c002f0095000bc25ec002f009f000bc0264002f056d000bc1ca4002f090f000bc004c002f08a9000bc1aec002f046b000bc29d4002f0589000bc154c002f0975000bc23dc002f06230229400360006000d80068005e02ba001780b08005a009705710025c15d4009700850025c121c0097048d0025c15dc009705110025c023c0097009d0025c026c009700990025c0254009704dd0025c15b4009709310025c1b84009705670025c158c0097055f0025c15a40097090f0025c230c009705a90025c10e4009709570025c10d4009703ab0025c0fc40097055d0025c004c009708fb0025c01cc009705610025c23dc00970a7d0025c1594009708a30025c233c009705990025c056c16a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x90f002bc0c6400af091b002bc0e3400af028d002bc0f3c00af03d3002bc0f1c00af0379002bc11a400af08fd002bc27d400af0929002bc224400af07f9002bc000400af0871002bc091c00af03a1002bc032c00af05b9002bc136c16cd000f80018003e0ae6000f800a8003e121a000f83948003e1616000f80088003e0ae2000f82ba8003e010a000f82438003e091a000f82bb8003e0a22000f80478003e0062000f800f8003e005a000f808a8003e013e000f804d8003e012a000f804b8003e09b2000f81108003e0f5a000f83128003e0f02000f848c8003e099e000f82698003e04ee000f80078015e0632005781c68015e051a005781e78015e07a6005781e38015e06f2005782348015e11fa) (ReplayFast.packedGroup 2 0x1560ae200558009801560aea005580428015611ee0054802bc15c400af0575002bc021400af0487002bc123400af0577002bc144400af008f002bc00c400af001f002bc00b400af0115002bc027c00af009b002bc025400af0097002bc15b400af0931002bc1b8400af0567002bc158c00af055f002bc1ca400af))))
def a21 : List (Nat × Nat) := [(6,0x1c407f83f01f20f2078035015c0a804f02741300910400160082020), (7,0x7101fe0f907903c01d00c905702a013c0980488200082020), (8,0x3880ff07c83c81e00c905702a013c09d04c0244082020), (11,0xe203f01e00e0057026010007c02c0158082030017808003e019), (15,0x1c407e038015c09e04e026010007c02080b8040019), (24,0x1c40a083f01c00ae054027813809803e0104040018), (37,0xe203f01f20f0070032415c0a804f027412208002080b8040019), (38,0x2500fc06702b015007c034013806e02f), (40,0x1b80bc04e8268128091), (41,0x38817009704a01fe0fc07c83c81e00eb07483901a80ab05401f008202f), (42,0x3b5071023c11c08c02700c2059020808003e019), (43,0x1c407e03c01c00ae054027813809804882000f806a034010404001e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x729001ec2c2c007b000d001ec2884007b0031001ec15d4007b048d001ec15c4007b0085001ec121c007b0577001ec1444007b008f001ec025c007b0095001ec007c007b0033001ec00b4007b00e9001ec027c007b009b001ec15cc007b0221001ec1364007b003f001ec00f4009f04cd0027c133c009f01b70027c06d4009f04db0027c013c00a702630029c14dc00a707d90029c1f5400a709190029c07c400a700b50029c098400a7026b0029c1e9c00a708910029c07240829004f80188013e0aee004f82b98013e038e004f82b88013e0aea004f80428013e0a22004f83618013e1062004f811d8013e04e2004f84498013e0dbe004f802780d02007f056d001fc24c4007f0577001fc15cc007f01c7001fc1ca4007f0575001fc1444007f0571001fc0cbc007f08cd001fc11a4007f08fd001fc224c007f0559001fc1fe4007f023b001fc1574007f0561001fc1594007f0459001fc229c007f08a5001fc0354007f0537001fc2184007f023f0361400f60006003d8394800f61616003d8510800f60062003d82ba800f6091a003d82b8800f6010a003d8243800f60aee003d8288800f6011e003d804b800f6012a003d8019800f6005a003d808a800f601d2003d804f800f60136003d82b9800f6038e003d8110800f609b2003d8379800f6116e003d8117800f6006e003d826f800f609c2003d8286800f61232003d80f8800f604d6003d8494800f6048e003d8240800f609ae003d83fc800f60f6a003d8278800f60476003d80d8800f61626003d83c5800f604b2003d80f0800f60fa6003d83ec800f6007a003f824a800fe12e6003f84b4822fa007b0571001ec00fc007b0575001ec0214007b0487001ec1c84007b0871001ec1ff4007b0a9904a9400de0aee003782b9800de038e00378110800de0e52003782b8800de0aea00378042800de09b200378379800de0a6e0037801b800f609da003d80b9800f603de003d80d8800f61626079e801bc15dc006f0573001bc071c006f06f3001bc15c4006f0225001bc0604006f01c1001bc20c4006f024d001bc09c40dbd003382b6800ce126200338487800ce0aea003382b8800ce06a200338461800ce12ae0033821a800ce07e200338234800ce11fa003382ae800ce0ff2003382b0800ce0aca00338453800ce11720033806a800ce0fde0ae8800fc15c4003f0575000fc0214003f0487000fc1234003f0577000fc1444003f008f000fc027c003f009b000fc0c0c003f02eb000fc0b54003f0049000fc01ac003f04db000fc0b8c003f004f000fc11dc003f0891000fc202c003f0111036f400360e52000d8585800360006000d80068007e001e0015800a800c2001f000f000fc00f4003f003301e34003e05f6000f801b80aea001b07290006c2c2c001b05710006c15d4001b00850006c1234001b04870006c15dc001b05110006c000c001b000f0006c0034003f0031000fc007c00a7003b0029c010c00a7002d0029c024c00a700050029c051c00a7005301e7400c60aee003182b9800c6038e00318110800c6103a00318486800c611f200318456800c609ea0031827781dba003f0571000fc15d4003f0085000fc121c003f048d000fc15dc003f0511000fc023c003f009b000fc0254003f0031000fc007c00af002d002bc001400af0057002ec0ec400bb038d002ec033c1431005782b68015e12620057804f8015e01320057804a8015e0ae2005782ba8015e010a00578009800d2001b000f0006c1ca4001b0b0b0006c15c4001b05750006c0214001b048d0006c121c001b05770006c1444001b00030006c0054001b000d002bc00ec00af0043002bc00b400af0093002bc001400af0147002bc014c079d0005822980016088a000582008001601e2000580028239a00a705710029c15d400a700850029c123400a704870029c15dc00a705110029c024c00a7009b0029c025400a7056d0029c24c400a701470029c004c00a704470029c28640809001582bb800560ae6001580e3800560442001584868005611f20015843a80056115a001580fd8005609e6001580ee816ea001b05710006c15d4001b00850006c121c001b048d0006c15dc001b05110006c023c001b009b0006c0254001b04dd0006c003c001b07290006c2c2c001b00030006c0124001b00110006c00b4001b000d000ac0ec4002b038d000ac0f1c002b00cf050c400360006000d8007800360ae2000d82ba80036010a000d824380036091a000d82bb800360a22000d80478003609ba000d8024800360022000d8016800360ada000d84988003601d2000d8394800361616000d8029800360026000d800680056002e0015800a8015e0982005785518015e047e0057813080142002700c700094014e0c4604528009c15c4002700130029c026400a700950029c15d400a708fb0029c23dc00a700cf0029c229c00a705650460400560ae2001582ba80056010a0015824380056091a001582bb800560a22001580478005601320015800b800561156001583118114a002304290008c10e4002303f10008c0014002300730008c03c411cd000f83948003e1616000f82bb8003e0ae6000f80e38003e0442000f82b88003e0aea000f80428003e091a000f82438003e0a22000f80018003e09b2000f84878003e0de6000f800a8003e121a000f83d68003e0022000f80078014e0506005380218014e0f52005383bf8014e005a005382678014e0a1a005381068014e01260053827f8014e01360053804f8014e022a005381118014e00a6005783a88015e03820057840c8015e0bb2005782548205a001f00110007c000c001f05730007c0054001f090d0007c15b4001f04d90007c0884001f07ad0007c1ca4001f0b0b0007c15c4001f05750007c0214001f048d0007c121c001f05770007c1444001f090f0007c023c001f00970007c0254001f00990007c027c001f00310007c007c001f002d0007c003c00af026b002bc083400af04ff002bc09b400af0057002ec00d400bb0055002ec188c08a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d8394801360aee004d82b8801360a6e004d801b80136099e004d826d80136134e004d83c08013603fe004d8135801361122004d80268013e0ffa0422801ec000c007b) (ReplayFast.packedGroup 0 0x4d83d680136005a))))
def a22 : List (Nat × Nat) := [(2,0xe205041f80f0070032015007c03000c0040019), (6,0x7101fe0f907903c015c0a804f0260122041), (7,0x3f01c009e04c01f0082021), (8,0xe205041f80f006402b815007c02080b8040019), (9,0xe041c40a083200c205901f008003e019), (10,0x3880ff07e83e41c009e), (15,0xe203f01e00ae054026012208003e0104040018), (24,0x3880ff07e83e41c009c), (25,0x1c408e04601f80e005702a013807c01e00b8040019), (27,0x71025c0ff07c83c81a80c905e02b815009f02080c005e029), (30,0x7101fe0f907903c01920ae05402601220800308160082020), (31,0x38811c08c03fc1f80f207002a013e09c04c01f00c205802080a0040019), (38,0x7102e012e09403fc1f80f907b03c81e00d806a03241700b705702a013e07c030810405e029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1498 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1498 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1498 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1498 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1498 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1498 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1498 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1498 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1498 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1498 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1498 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1498 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1498 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1498 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1498 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1498 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1498 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1498 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1498 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1498 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1498 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1498 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1498 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1498 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1498 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1498 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1498 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1498 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1498 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1498 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1498 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1498 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1498 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1498 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1498 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1498 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1498 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1498 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1498 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1498 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1498 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1498 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1498 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1498 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1498 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1498 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1498 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1498 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1498 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1498 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1498 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1498 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1498 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1498 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1498 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1498 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1498 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1498 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1498 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1498 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1498 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1498 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1498 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1498 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1498 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1498 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1498 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1498 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1498 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1498 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1498 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1498 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1498 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1498 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1498 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1498 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1498 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1498 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1498 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1498 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1498 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1498 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1498 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1498 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1498 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1498 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1498 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1498 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1498 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1498 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1498 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1498 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1498 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1498 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1498 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1498 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1498 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1498 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1498 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1498 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1498 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1498 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1498 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1498 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1498 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1498 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1498 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1498 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1498 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1498 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1498 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1498 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1498 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1498 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1498 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1498 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1498 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1498 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1498 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1498 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1498 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1498 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1498 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1498 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1498 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1498 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1498 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1498 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1498 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1498 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1498 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 45, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1498 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8429) : outRef i%2≠0 → outRef i/2<1498 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he99_115 : i<7360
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
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
      · by_cases he115_123 : i<7872
        · by_cases he115_119 : i<7616
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8429 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8429 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8429 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8429 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8429 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8429 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8429 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8429 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8429 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8429 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8429 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8429 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8429 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8429 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8429 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8429 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8429 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8429 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8429 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8429 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8429 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8429 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8429 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 26, newAt (1472+i.val)<8429 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1498) : newAt i<8429 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
