import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8005fe47f246e434386f715ace19154cf1f1570e023f6c55f3834f0d7f8dfa57e283947e91f89397ce5b7e8df8834c4d272fc4534228c4eb28e087a2d39fa27e1cb4d1c61f860bd8266242c2637e1471f053c71014c438b04f037c0dd83750be42e60b941f407f41f107a81e904c0129 else (if page < 2 then 0xc1c3064dd940b807c20e083536d083136a4da53644d8c15e4e4c0ec4dd40e94db936c805600d800dff87f99fcb7ef9fa87e34b922e4d0162e98b95415cbe44580be741192442fa904a49ecbec413115e2d98ff22d5d1272d70fe847b0b603fb91178009fca7e9df8c23ace4623d4916 else 0x401d4d05348f353cd0f3e51b15f53cf146a5884e2d38c93fc8089ffc7fa5fcf7f05fab7e44b6b2df8b6d5315543530556a530ca5b2949462296556751808bd22f08c44fd057f15dc5764fc057a15e545c15f057b52d45754fb13eb15e14595161f900dc43a80e9d4c80e7c3a552de020)) else (if page < 5 then (if page < 4 then 0x6ab9ad95ea57a76b697a664d9925648585863318c663698ce63258c7613584b6029812603580c5e3978c5e2d78a4c6d31d4c8931e4c8d32981ca068809a01c805200a4a0d28581c60678095f9455b520e44c2065813602380660077ff5fea7f41fc27eb1f923ff50084028ffc402d4d4 else 0x74d9dc474e9d816d7d1d247391c96dc5acf44050f543bd9db6799d0d6755cb867a5d3372f99d672f59e472d1c9372458e5638dceb61d9873738d82572257bb5ee57b872299be6e5db156665bc86c9599c66a1b0c6ba1b6e6351b966365b696ad58676d99b65619981c605dab26069add) else (if page < 6 then 0x67d99f967c9e6d67d5e957a51eb7646d4aa526949b528149e52714e053a14eb53a94ed53b1e9963a98e979118e87909e41639de4078fde3e79fde8261e9e817a0182d60b1e3b78e9e3678d53886fdd34a4d3d3454d4d34d4d513484d393526f79d386f59d3b7609be574f5bd8760dbdd else 0x3034b802974925232c7331b1c5820ea430b0a1021478a1e2b7d0de2c7d11f52780de04781de057829f107d01e067755ddf7bf5ef17bbdef07bc9d907b9df2b759dd6875a9f2c7519ebc7af9d457afdd1d7471ea97351cda79f5cd9705dbed7ac9eb46fc9eb67b89bac6eade9f6d41edf))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xff83fc0fe83f60fd43e90fbc3e60f903e20f803df0f783da0f443d60f3c3ce0f303ca0f1c3c60f104b60ee83bd12943b8126843e0eb43ac4c61e324d856e45b5d6c75ab96aa5a3968959fd66f5901633589d61a583559355f9570557d50751b54014a2d24d45bd06f39c8e3734f8cf8 else 0x3a88e943a045f53264b292c68b0c2bf85dd2a649fb17509ec274c970212c5c120c08221f8c7ab16e45b612ec4b812b04a8127c49812704951234491122848811ec47811d445c1180459116044b1140447111844110f044010e443810dc43510c842f12dc41910704a6105c49b1004406) else (if page < 10 then 0x1e7879d1e6079c1e50786213478220f48231de076d1dd076a1da07661d887611d8075f1d407571d347481d0073f1cf865a19495b656ac64d569548e190148118f863c4f653cd4f153bb46f062346bd1a54669187437d0d1431d0bb3f0060f3ec0fa63df86033b98edc3b445fc3af05fa else 0x262498525fc98325ec97725d497425b897225a8968259c965257c95925749562534947275093524cc93224c092b24a89292498852213884020f883520cc820209081d206c80c20248021f847e61f787da1f407d71f387cc1f287c81eec7c01ee07b21ebc7a91eb47a71e987a31e8479f)) else (if page < 13 then (if page < 12 then 0x372cb312cb0b1c2c24b0e2c0cafc2be8af92bd4ae62b8cae12b1cacb2b10ac32ae4abd2ad4ab42ac4aa82a94aa42a8caa12a58a9b2a4ca922a44a8f2a30a8b2a14a892a04a752cacb1b29b4a0327f89ee27989db278c9d827449ce27309b926d89b42684999265c9952634992262c98a else 0x3a80ea53a74e9a3a48e973a40e8f3a38e8c39f8e7b39e8e7939dcde43784dd63730dbf36e4db73644d7d3604d7a35bcd553530d4b3514caa32895b732695a6523cc905208c8e32313c64ef0c71469919b4380c6643490c83f08c5a3ec4fa73bdcc4c3b74c463b48c45310cde030f4dd4) else (if page < 14 then 0x47051be46c51a346a11a04661195464d185460918143910e143510c343290c042e50bd42d90b442950a1427d08c424108942210843f1cfc33eccfa83e78f933e5cf903e2cf7c3de4f783d88f583d5cf553d2cf503d20f443bf0ef83ba0ede3b54ecf3b4cecc3b28eba3ae0eb73ad8eb5 else 0x34ed6054df537c248d56b559873054fd3794de00012930f2a47808b638891121b18cf71af06c133cd16c1b00cf1456d0811afd07e41ec0e233a0c3e30c06b208f8238054c13d04bc12803140ba82fd6b3596165457015ba569d494524148351f547851514505109438509d3c94ee53b6)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x7b6971a6e99d146e7ddee6e95d137705ba17441dc06d25ccb76bdd7f6a9dac471e9aba6af9c766af5c7576b175571b5c477101c3570d1ab16a0da3168bd87961ad85e6165853614584e5ef97ad5e797925e4178d5d5d7375cada5561c18635ed97a35e4d72c5c8167439c4e705891620 else (if page < 17 then 0x4d0d8a370c1c2468a5a25673d91468f9df57ab1ea637a0b9c2e3c6d3237da526050b8a71f8fd979ad70c3f616ee2f302a72ee075c2f2103340a1aca66396ea786d3ea75cdf487d1df467a35f357c91c31715dc567ce1c557ca9f277c85b7b7a29ef97971a266a65a947bf9a937b99ee1 else 0x3c10ded4754c2d30b15ce544d4ae216d5e858114550eac5b3599561e587c04e59c9e0d52a56d55b160bd82d20ad82b20ab82a60a8829e0a682960a4828e0a1828003b157888a133d11d5f7199a4f89be34741da172b9bda6321de66c19bfd52b05287880b8643d11cd644d7826789dfe)) else (if page < 20 then (if page < 19 then 0x128f1a565835448b0c1162211d33c4589f5b283130d7c6d00c620af52ac06d5b2c17d13044bd0c680c61610f0f0aedaa90a19c615dc56fb620170201acbd3756170f5c21bc36ac0e28414dc6c43ddb116ef0ba22d190d33a58bbe7695b863cb984560ed780166001316b40164418fcf else 0x2e950146f05ca62ebc8677a495a0786124e4fe13ed2e795ea01a84615338f0337b15370ccde9067c0b8b78742ac0ab96300ad924672902d878502b266b98dd0cf96f80d5d1665ce8edb53257095bf9248740d7102ef059640154006dfcb7422fdcfd72a5ca84001f4a5390f1d44084be) else (if page < 21 then 0xd28245529d21a3f55c2a06498a561b03525ba12415c2dd2649084fb64a180837d946723b60b15ff1abf68858cd5dc0b492830a0f21748b9604575a52a1df76ddcbfa19d4a345b1066d76a8e3e013150900dc4cb2169dd67428056620db193739d047aa9f4b628949d71fc2cd5989532 else 0x5f6ddf977e9dfc641d90064317845fa5caa62d18b15bd16fa5bd9d0577d9d8a5f9584078898b37c016d45d901b60608062160191c6a703d782e0cb5131565a0514c165b4c396477914257203361149225114d5c91031b1e0a3d6ce689d5c44cb43342e6d0150d6cb8c778d25d3328a32))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x65c66663c82a019f42a905d58f567b17d05ce1d3f62d97f376697de6a8589a6265bb5749dd29067189d6261e1074bdbb66be176b5fad7f15fbdc85611d8af737dca265958be76adda67689da46d85f0977fdde96c081c36e019035f1d9106445c807b05d550b557cb5f19885755d6e6 else 0x6e79e1f7501c875df577e60f1ce0610577f5c6583676e97785c5901b2e644cd2e20e255c60b442ecd8f021ac89c19e502c158850d198cff740b8b695e14da5074923600083552f2d4f02f34bc932e4ccb06f81ba0b3c2df49812610c9c32e0ce503253c503940d50360d3c35d060c28d) else (if page < 25 then 0x458cff83ea88f7571dd300c3d7670601ce11b34dfb3310b8719bc26c21b122807181a13c4c2b4379901137f41c05e9134432d88650a2cd1e0488681622dd85747dda9701013e051184966b5b606c9186174a0c4d4179b016b4188e679d7ee645d0fa5f3019f6881cb676d1dcd7855ccd else 0x52554971521ee8441453c5c295da14b9cbf543852d2ce830375483420c794d54cdcb9f47c1c4c05d1afa37dc4f538d1c00072826b095176857f0b837b3cf513d48a0e2170f0547593e452bd4573c18def52c1565475d1083f44758355c1fe6561c5a5afc8dc134550f718c2b13e61a4a)) else (if page < 28 then (if page < 27 then 0x2165235351093b15a45881ef480e141483c5d2c9ea2c6083a14ec56806e4ef5040c6731714d5b00b9254228150d227db51156455b14100660a9429d3f0402c5789a1e14946642e585e70e004d914c054a1329519018cbb2148831513858486a88054095cd09032014682e54b8736cb94 else 0x62498ef3facbc110103d40fb01c534e4d38688c4c239b44c86bfd63c6c3850e303d4a1151453a1d5159c304077230495cc06304ef3a00ae82ba8583496925249dc4e91cd8d9249d4565141c5130a65cb35c3590d01e05640688080135c12714181ac07688282b7854b48d1be24ecd3b4) else (if page < 29 then 0x26103583fd018835c44621f9c78a1f08065139124926892734d2cd66766c52114e407214415e706cc9384490e891f18f225f34e882770ed92ca16633dcdd3c3004bda2f7cbff3c8532b2f7905d2f0d46425a502d0d6997563c596c0774a2b2f14ccd58002193830191063818b00f0556 else 0x830008e45a5ca514bd0207995091440cbb63700b97225d4b91024bdd43ecfd60f6040b0f0cb9d579959810287ae3c6d33f13e9b43149c31d2e4053245954dc0c700756ce532414d935615b87c702707ea63cc7e97d2527449d9023491d01e11456fd061d4d91f0d27f)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x2eb84de643c8904ca0ee02245b8b3c945384c953272d6c4c36cc59ef14ea0e04ca84f15c304e0416889a3c85a382becf2471b100152f8c0852fd80814dc66a83814c92e860e0284d4a3206d0678380bac5294baa4cada3975404df83815d64c9932c00005122ea0b4a2ea4bab4d904cd else (if page < 2 then 0x1d00a6153b60e05c8c68983820e083820e0838051001c51e48380f2245ba0e083820e02e7cbc883804bd135e0e012f20e083820e05c8077a44114b12e9d1768380a625c860e041a089d838073a22a0eb22e40f2d134cba00675c4c529e0e083804475f88b91416cb921a2106b60343d2 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0132c28783820e00a4a0e011104f814360e083804d58380867135a0e083820e03a88eb183820e083808a26d69c0045be0e02ed877b)) else (if page < 5 then (if page < 4 then 0x83820e0838172783820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e04a0a0e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e030320e083820e083820e083820e0838106983820e083820e083820e0838056e83820e0) else (if page < 6 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e062ea0e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0) else (if page < 10 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0)) else (if page < 13 then (if page < 12 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0838111283820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0) else (if page < 14 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083806ea83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else (if page < 17 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0)) else (if page < 20 then (if page < 19 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e08381b2883820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e073120e0) else (if page < 21 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0) else (if page < 25 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0)) else (if page < 28 then (if page < 27 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0) else (if page < 29 then 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0 else 0x83820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x137097cdc2533708fcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b7102080c4023c4082031014c101880a4023c4082031016c101880b40230406202d014f102080c405f0406202f008c101880bc0530406202f016cbc2532f08ccbc223f80bc05600f9684665a111d603b01680afb01780b40572908cca42239c06e02f013ee02f014809e040c2041010e102080840238408202100cc101080640238408202100ec101080740338408202100fc7c2331f088c101f808403f7c03e01b00bc742237403a01b006f601f00d802fb00f8074037f00e806c01719088d701b807c02fb807c02e007dc03e01900bc101880840233c05e01f007cf00f803c00f3c05e011007cf00f804401f7807c02200f9a02d00e80366807402200db403a011006d1024804401324052019004c9014804401324032011004d20190088026480a4012007c8044012007,0xac50aaf0a990a830a1f09bb0957092908fb08cd089f08710843081507e707b9078b0775075f0749071c070606f006c20695067f0669063b060e05df05b105830555052704f904cb04b5049f04710443042d03ff03d203a5037903630335030802db02ad027f0251022301f501c8019a016c013f011100e300b50087005a002c0000) else (if page < 2 then (0xda04d0228036e813408a00dda05d02681175813c09a04ba485074812408a009b2049022802748164092045a2049022802748144092045b205102481174812408e045b204902381167812408e007ae04f024811f1409a045002e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203c01c00c00418208102080c704082031010e08204082039c102080e40438204101c80c70410204101ee0810407a021c102080f40638208102080ff0408203f010e0810407e031c102080fc073fc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3b097cec23f3b08ccec2233a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c8035f80ec05601b,0xbf00bc20b940b660b380b220af40ac60a980a6a0a3c0a0e09e009b209840956092708f808c9089a086b0855083f0829081307fd07e707d107bb07a5074106dd0679061505b105820553052404f504c6049704680439040a03db03ac037d034f032102f302c502970269023b020d01df01b1019b0185016f015900f50091002d0000) else (0xe206f03380bf881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137e81c40da065e206d03580b7881b40d604dfa07103681af881a4092029e206903380a7881a40ce049b08506c212db084a6c211fb08476c2119b08446f815c09e01ffe06102f807f0817c09e01ffe06102f813ff81840be057c205f02b813ff81840be05bc205f02d813fe81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d813708164092019b20570248067081640ae019c205902b8127881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04dc205102781369e111a703380dc05e028013c08c00ecf037813c01f9e05f027803f3c0de05f027e7813c08e00fcf028813c01f9e06f028813e9a141,0xae40ab60a880a5a0a2c09fe09d009a209740946091808ea08bc088e0860084a0834081e080807f207dc07c60798076a073c070e06e006b206840656062805fa05cc059e05700542051404e604b8048a045c042e040003d203a403760348031a02ec02be029002620234020601d801aa01940130010100d200a30074004500160000))) else (if page < 5 then (if page < 4 then (0xd904c825c12b4209f04c825edc13e097043db826412e087b704f826412f3e09904b821f7c19e09f047e782bc12208fcf04f824411f9e091047822ec415a091046d0827412208dcd056827411b9a0ad04882373413a091046d6827412208dcd04882341173a091046822e84132091044e482a4122089c904c8244113520990488226a4132089043e48244112087a9048822410f32091044821e040e2061020c081f40c20418103e81c40830207f0308106040fe071020c081fc0fa041bf85c6fe161bf8506fe13bbf84defe12ffe07b02f80fff81ec0de03fbe85c6fa161be8506fa111fe07b035816ff81f40f603bfe07702b80dee2161b8853ee2141b884eee212fb884b6e2129b8847ee211db88466e2111fe06f02780bff81bc0ce02ffe06f03580bf881bc09e02ffe07103780bff81c40de04f,0x9a80979094a091b08ec08bd088e085f0830080107d207a307740745071606e706b80689065a062b05fc05cd059e056f0540051104e204b304840455042603f703c803b2039c03860370035a0344031602e802d202bc02a6029002620234020601f001da01c401ae01980182016c01560140012a011400e600b8008a005c002e0000) else (0xc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7fa05f02f01760b2055026be817c0bc05d82c815403afa05f02f01760b204d00ebe81780bb05902a813403abf05d82ac137ec0be05c02dc1640a604b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806de20b10548247c41620ad048f883041620adb105682a4123820b105682a7c41620af048f883041620aff105882bc153620af0548247041620af054d882bc15a091b105782b4153de0af055829ec415e0ab053f682f415a08ded05682ac11b7e0bb05782aeec15e0ab045d782b415608bbb05782b4157d20a90538226c415e0a9053db82bc14e087b7054829c10f5e0a9053821edc15e0a9053f08304142091e1060828413b820a104e82668413a099048f0830414209fc1050827c1334209f04c82468413e09d048d0827c13a099df05f827c12fbe0bf04f826f7413a095046ee82f414209ddd050827411bba0bd04e826f7413a09b04add827413608bdb04f82741377609f04e826e7c13a09b045ec8284132089d904c8254113b20a104c825764132097044ec8284132097,0xcf80cc90c9a0c6b0c3c0be60b900b3a0ae40ab50a5f0a0909b3095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1c20d10668247c41a20cf048e8833c192091f1068833c193a20cf0668247c41a20cf066f0834419e0cdff077837c19fdc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e0276f833c11e04fef067831c09fde0cf065813f7c19e0cb027f7834419e04fdf068833c09fc20dd0688337b419a0c5046ee833418a08ded06e833418ba20cd0628237b41a20cd062ee834419a0c5cd065831411bda0cd06583177419a0cb062e883341960c5d10678334197d60db066832f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227641920c5044f483441920c5d9068832418bd20c90638317641920c7062ea833418a04580030417c0bc05c02c01410106082840830106082c4083820b10508106020c105e81070417a0b1020c041820bf020e082fc142041c105f82c4083820bf05e8107fc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d82bffc17e0bb05bff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09f,0xcfd0cce0c9f0c700c410c120be30bb40b850b2f0ad90a830a2d09d70981092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803810351032102f202c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xa1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c017120098083e41e20c18083f41f20c18083f41f20f18083fc1f20c18083fc1f20f18083fc1fa0f9ff077837c17ffe0f706f82fffc1ee0ef05fff83ec1be0bfff07d83dc17ffe0fb07b837ffc1f60f7077c041fe0df05fff83ec1b60bbff07d83ac177fe0fb075836e020f90748367e41ea0e906cfc83dc1d20d9f907b83d41b3fe0f907b82dffc1f20f706bff83e41ee0e7f107683a4163e20ef07482c7c41de0ed058f883bc1da0e9ff077833c15ffe0ef073833ffc1de0eb067f883bc19e0afff07883bc19ffa0ed06682b7c41da0cd056fe83c41da0cdf90748324153f20f107482a7e41e20e9064fc83a41ce0a9e106e8364143fe0df067827ffc1be0d7067ff837c1b60cfff070837c13ffe0e106f833ffc1c20df06bfe837419a09de106e833413bc20dd06d8337e41b20c904cfc83841b20d7,0xa900a7b0a660a510a3c0a270a1209fd09e809d309be09a9099409640934090408d408a408740845081607e707b80789075a072b06fb06cc069d066e063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1e009e04801c003c010ce04f024009c01e00864027812004800f0042b813c09001700780215809e04800b003c010fc04e02400f801c00879827012001c00878027012007000e00433813809002700700219009c0480120038010ba04e024007401c00857027012002e00e0042b013809001600700213c09c0480078038010fc04c02400f80180087982601200180084c02400e601800878026012007000c0043381300900270060021900980480120030010ae04c024005c01800856026012002c00c00426012002300c0043f012609003e0043f012007c0098043cc12001300878024c1200700087802400e001300870024c12006000856024c12002c0084e02400380130084c024003001300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7cc0e7e2071ef037f681b7ac0d7d2069e7033ef817f740bbb605bd902ce881473409b92049bf01fde80f6e407362031ab015d480a69c04f4a025,0xb410af80aaf0a660a1d09d4098b094f090608bd0874082b07e207990750070706cb068f064605fd05b4056b052204e604aa046e043f040303c7038b034f031302d7028e02780262024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1740ac04980e80596c0ac04980d80595c0ac04980b8059e60a8014004f80126060011fe027812607c00f78027812607000f70027812606000f67027812604e00f67027809c01e009d6027812602c00f7e027012607c00e798270038013f004e024c0e001cce04e024c09c01cac04e024c05801cfc04c024c0f8018fc04c01f0030013e004c024c0c0018ce04c024c09c018ba04c024c074018ac04c024c058018ac04c00b00300139c04c0070030013fe07982400fc010fc07982400f8010fc04801f00e6010f307802400e0010f004801cc0e0010fc07002400f80600087983801200600087803801200700300043f019c09003e0138021e60ce0480138021e00ce04801c009c010f30660240098010fc06402400f80480087803201200700240043381900900270120021f80ba04801f0074010f305d0240074010f005d02400e003a0087002e812006001d0043f015c09003e00b8021e60ae04800b8021e00ae04801c005c010e005702400c002e0085d02b812003a0170043f015809003e00b0021e60ac04800b0021e00ac04801c0058010e005602400c002c0086702b012004e01600432015809002400b00215c0ac04800b8058010f30540240050010fc05182400f8010fc04801f0046010f3048008c021e00a304801c0021e0090038008c021c00a30480180021f809e04801f003c010f304f024003c010,0xfdd0fa10f650f290efa0ecb0e8f0e530e170ddb0d9f0d630d270cf80cbc0c800c440c080bcc0b900b540b180adc0aa00a640a2809ec09b00974093808ef08b3086a082107e5079c0760071706ce0685063c060005b7056e052504e904a00457040e03c50389034002f702ae0265021c01e001a40168013900fd00c10085003c0000)) else (if page < 10 then (0x5b02b01300360160062b815809801700b0031f80a804c01f0050018f30540260050018f005402600e002800c5602a013002c0140063f014609803e0063f013007c0118063c01460980380063381460980270062b013002c0118063f013c09803e0078031e609e04c0078031e009e04c01c003c018ce04f026009c01e00c64027813004800f0062e813c09801d00780316c09e04c00d803c018ae04f026005c01e00c56027813002c00f0063f013809803e0070031e609c04c0070031e009c04c01c0038018c804e026009001c00c5b027013003600e0062b813809801700700315809c04c00b0038018fc07981f0027e60f0038004ff01c009303e0183801260730307983800c0013f0070024c0e0060fc067024c0f804efc06701f009c013f0067024c0e004ef006701c009c013f30660130027f80c804981f0091e00c804981c0091c00c804981800919c0c80498138091f80ba04981f0075e60ba01d004fc017409303800eb8017409303000eb3817409302700eb2017409302400ebf016c09303e00dbc016c09303800db8016c09303000db3816c09302700dbf015c09303e00bbcc15c02e009f802b81260700177002b81260600176402b81260480177982b0058013f0056024c0e002ce0056024c0c002cce056024c09c02cce0560138058013c8056024c09002cc80560120058013,0xf8f0f460efd0eb40e780e2f0de60daa0d6e0d320cf60cba0c710c350bec0ba30b5a0b110ac80a7f0a3609ed09b10968091f08d6088d0844081507e607aa077b074c071006d40698065c062005f105b50579053d050104c50496045a041e03e203a6036a032e02f202b6027a024b020f01d301970168012c00f000b40078003c0000) else (0xce05b027009c03600e5d02d813803a01b0073f015c09c03e00b8039e60ae04e00b8039e00ae04e01c005c01cc8057027009002e00e5d02b813803a0170072d815c09c01b00b8039f80ac04e01f005801cf3056027005801cf005602700e002c00e7002b013806001600733815809c02700b0039900ac04e012005801cb6056027006c02c00e7e02a013807c0140073cc15009c0140073c015009c03800a0039580a804e00b005001cf004e01c004601cce051827009c01cfc04f02700f801e00e4f02700e601e00e78027813807000f00733813c09c02700780396c09e04e00d803c01cae04f027005c01e00e56027813802c00f00727813802300f0073f81e609803f0063f01e609803e0063f013007c0398063cc1e00980380063c01300730380063cc1c00980300063f019c09803e0138031e60ce04c0138031e00ce04c01c009c018f30660260098018fc06402600f804800c7803201300700240063381900980270120031f80ba04c01f0074018f305d0260074018f005d02600e003a00c6402e813004801d0063f016c09803e00d8031e60b604c00d8031e00b604c01c006c018ce05b026009c03600c6402d813004801b0062e816c09801d00d8031f80ae04c01f005c018f3057026005c018f005702600e002e00c6402b81300480170062d815c09801b00b8031f80ac04c01f0058018f30560260058018ac04c01cc058018f005602600e002c00c6702b013004e01600632015809802400b0031740ac04c00e8058018,0x113c10f310aa106110250fdc0f930f4a0f010eb80e7c0e330dea0da10d580d0f0cc60c8a0c410bf80bbc0b800b370afb0ab20a690a2009d7098e0952091608da089e0862082607ea07a10765071c06e00697064e060505bc0580053704ee04a50469042003d7038e034502fc02c00277022e01e5019c0160012400db009200490000))) else (if page < 13 then (if page < 12 then (0x3801500a303000a3f81e609e03f007bf01e609e03e007bcc1e009e038007bf01c009e03e018003de60e004f018003de00e004f01c00c001efc06702780f804e00f6702780e604e00f78033813c070027007bcc19809e026007bf019009e03e012003de00c804f01c009001ece064027809c04800f7e02e813c07c01d007bcc17409e01d007bc017409e03800e803dc00ba04f018007401efc05b02780f803600f7982d813c03600f7802d813c07001b007b8016c09e03000d803d900b604f012006c01efc05702780f802e00f7802b813c070017007b8015c09e03000b803d9c0ae04f013805c01ec8057027809002e00f7e02b013c07c016007bcc15809e016007bc015809e03800b003dc00ac04f018005801ece056027809c02c00f6402b013c048016007ad815809e01b00b003d5c0ac04f00b805801efc05402780f802800f7982a013c02800f7802a013c070014007ab015009e01600a003df80a304f01f003de00a304f01c003d9c09e027008c03dfc0f304e01f8039f80f304e01f0039e60f004e01c0039e009c03981c0039f80e004e01f00c001cf307002700c001cf007002700e006000e7e033813807c0270073c019c09c0380138039e60cc04e0130039f80c804e01f009001cf006402700e004800e67032013804e0240073cc17409c01d0073c017409c03800e80399c0ba04e013807401cc805d027009003a00e7e02d813807c01b0073cc16c09c01b0073c016c09c03800d8039c00b604e018006c01c,0x112210e610aa106e10320fe90fad0f640f1b0edf0e960e5a0e110dc80d7f0d360cfa0cb10c680c1f0be30b9a0b510b080abf0a760a2d09e4099b0952091608cd0884083b07f207a90760071706db06920649060d05d105950559051d04e104a5045c042003d7038e0345030902c00277022e01f201a90160011700ce009200490000) else (0x3f01740ac03e00e8059e60ba05600e8059c00ba056018007402cc805d02b009003a0167e02d815807c01b00b3cc16c0ac01b00b3c016c0ac03800d8059c00b6056018006c02cce05b02b009c0360166402d815804801b00b3f015c0ac03e00b8059e00ae05601c005c02ce005702b00c002e0166702b815804e01700b32015c0ac02400b8059fc0f305401f8051f80f305401f0051e60f005401c0051e60e00540180051e60ce0540138051e00ce05401c009c028f306602a0098028f305d02a0074028fc05b02a00f80360147982d81500360147802d815007001b00a3cc15c0a801700a3cc1580a801600a3c01580a803800b0051c00ac0540180058028b605602a006c02c0147e03cc0f8023f307801c0047f80e005181f00c1e60e0030008fc01c00a30380183f019c0a303e013bf019c07c027008fc019c0a3038013bc019c070027008fcc19804c011f0032014606002467032014604e0247982e8074023e005d028c0c003ace05d028c09c03afc05b028c0f8036f305b00d8047e00b605181c006dc00b6051818006df80ae05181f005de60ae017008fc015c0a303800bb8015c0a303000bbf01580a303e00b3cc15802c011f002b01460600167002b00c002c011e702b014604e0166702b009c02c011e402b009002c011fe02a014607c0147982a0050023f0054028c0e0028,0xf820f390efd0eb40e6b0e220de60d9d0d540d0b0cc20c790c300be70b9e0b550b190add0aa10a650a2909e009a40968091f08e3089a085e082207d907900747071806e906ad067e0642060605ca058e0552052304e704ab047c0440040403c80399035d032102e502b6027a023e020201d30197015b011f00e300a7006b003c0000)) else (if page < 14 then (0x1fc0f305d01f8075f80f305d01f0075e60f005d01c0075f80e005d01f00c003af307002e80c003af007002e80e006001d7e033817407c02700ebc019c0ba0380138075e60cc05d0130075f80c805d01f009003af006402e80e004801d70032017406002400ebf81e60b603f00dbf01e60b603e00dbcc1e00b603800dbf01c00b603e018006de60e005b018006de00e005b01c00c0036fc06702d80f804e01b79833816c04e01b78033816c07002700dbcc1980b602600dbf01900b603e012006de00c805b01c0090036ce06402d809c04801b7e02e816c07c01d00dbcc1740b601d00dbc01740b603800e806dc00ba05b0180074036c805d02d809003a01b7f03cc15c07e0177e03cc15c07c0177983c015c07001779838015c06001778038015c07003000bbf019c0ae03e013805de60ce057013805de00ce05701c009c02ef306602b809802efc06402b80f804801778032015c07002400bb801900ae030012005de60ba05700e805dc00ba057018007402ece05d02b809c03a0176402e815c04801d00bbf016c0ae03e00d805de60b605700d805de00b605701c006c02ec805b02b80900360177f03cc15807e0167e03cc15807c0167983c015807001679838015806001678038015807003000b3f019c0ac03e0138059e60ce0560138059e00ce05601c009c02cf306602b009802cfc06402b00f80480166402b00e604801678032015807002400b3801900ac03001200599c0c8056013809002c,0x10e110a51069102d0fe40fa80f5f0f160ecd0e910e480dff0db60d7a0d3e0d020cb90c7d0c340beb0baf0b660b2a0ae10a980a4f0a0609ca0981093808ef08b30877083b07ff07b6076d073106e806ac0663061a05d10595054c050304ba0471043503ec03a30367032b02ef02b3026a022101e5019c0160011700db009200490000) else (0x69033809f781a40cfb40ca045d2065022df02d806fd817c0b77c0ba05bb205700bdf02c815ee815408b640aa045fa04101ec101e8076080f405b0407a03b8203900cc101c80a6080e406fd402bd404b28057d00afa025ea039e402bc8097d01cf5019e6015f4067d80dc0676809400b680a404b5808e7011f4032015d8034017e00d005c700b801e7007801e7004801fc0120078a00d002c50048017b51d5ff81f80f303f01f3f81e60f003f01c3f01e60f003e01c3f81e60e003f0183f01e60e003e0183cc1e00e00380183f81e60ce03f013bf01e60ce03e013bcc1e00ce038013bc019c073038013bcc1c00ce030013bf81e60cc03f0133f01e60cc03e0133cc1e00cc0380133cc1c00cc0300133cc19c0cc0270133c01900730380123f019c0c803e0138091e00ce06401c009c048,0x98309620941092008ff08de08bd089c087b085a0839081807f707d607b50794077307520731071d070906f606e306d006bc06a906960683066f065c06490629060905e905d605c305a40585056705460526050604e804c704a6048e0452041603da039e0362032602ea02ae0272023601fa01be01820146010a00ce009200490000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0xf306af203501980c80628213f417a09dfd05e82b6f415a09dfd06082f70417a09dc105e82b7f417a0bbbd05d8276f41760adc105e82efe4172099f905c82a7e41820b9f905c82dfd01780b80590290129ea095f5052d28256f412b7a0a5b904adc8296f4173520a5042d682a414b660a3ab051d3828e941473a09904ad9824e5c1272a093cb055822eac13608bcb047822e6c11e08bcb046822eac11a08b9b046822f1c14e087c704b821e9c11e087c7044821e9c11208797044821f1414a085c5046821714112085a3049d1822e4c1174608793043c5821e2c10b0e085ee073f606b015ef03580afd81bc0d7bc0da06b,0x784076f0726070406e206c0069e067c065a0638061605f405d205b0058e056c054a050104ec04d704c204ad04980483046e045904370415040003eb03d603c1039f038a03750360033e031c02fa02d802b6029402720250022e020c01ea01c801a6018401620140012b0116010100ec00d700c200ad009800840063004200210000) else (if page < 17 then (0x2020f30608290128041dc05c827413408cff07903bc1c80cf0514001f20f607903a81b00a90517c83c81c20da06c824bfc1e40df06a033c125dc0cf05f02bc1520a6048f702f81600af053023be41c20c104c824e000ff07b039c1c20cf05f7f03c01de0ea073033b8a0e5066d4024c05140060020008203e0180082800c0040010407803801780823c04f01f008003e01a00b4780b205701f008003e01aff070830413e093c80540260126089e206e03601840bc058028010405a020f507402c01520a6b802000e206c030813c06002fe283341939e0af051024811e084b802000e2068030813c06002fbb051027c13608604258010006102f01700a00208003081700b005001e008003a0140064001fc0f407603081780b005001f00830416209e04c00b005001e00c5800c205e02e01600a0020b802000e206c03401400617004001c40dc06c0278134061bc0be050027c134096a9050026412c094048d102481140860427083781b80d806803078a04d024f982cfec1e7ee0f3f5079fd83ac197f60ed075f783a41cfe40ea0730390145e60a3eb051f983af9c147e60e7eb073f98397ec1b609bfb06d832fec1ba0dbd906b831fc81b40d606a024bcc127b6093f306deb824fcc1afb60d7,0xe660e1c0de00d970d330cea0ca10c4b0c020bc60b6f0b260b030ae10a8a0a2609cf0978093c09000884084807e407c10778071406cb067405f7057a051704c00469040503bc0373033702ee02cb02b602a1028c027702550233021101d501c001ab01960181016c01570142012000fe00dc00ba007e00690054003f002a00150000) else (0x2fd174415802cbf45d105400a32f18d417403aba45a9051008ae8169c144022e046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04c0063971c0c1cc0e40330193961c5c1cc066d606870660132c015541240900090042bf1554124012eac74107801c3ab1cb41d406ae5e0ea0355540450210014004eae0f203971419c0c0e2830009ddac1fc07eed60fc03e756397f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bfd54043021000c004fc04001f40f407403881b80a003c01680468013606002d8082037018009803e01980030816009a03c0100074028011bf02000fe07d0370178076037b804f827413209604479834019e0c806282c013a099048f983200910007f83cc19e0bb04ff982f817609f04e80ebe41e60e806c02e3cc1e00e906402a3fc1e60cf057827fcc1900c504e824411bfa0f30760370179e60e006c83201310007f83841b80cf0668283cc1dc0de068033c1940c802750010007102080f80780380100046000f9079836018340038818408203e01e00a4041e60b805b82bc12c036f305e02ec15e09a01d7702ec1600af053023b981ac0c8063821bc419e0be05782a81230007f83cc1dc0be,0xe3e0e0c0dda0da80d760d440d120cc60c940c620c160be40bb20b660b340b020ad00aab0a6c0a470a240a0109dc09b7099f0987096f0957093f0927090f08f708df08c708af0897087f08670828079e072006b0064c060305930571052704de04a20466042a03e103a50369031202af023e0201019d0154010b00c20086003d0000))) else (if page < 20 then (if page < 19 then (0x1c80d406401b80bc04e02200900280097c09602000fa07103781ac078030016f983800d40660320182b810007103701b00a003e01800bc04c00ebe02000fa0740360170079f80e406f03501980c804e017008b7017809d04c8244119e60be05e02ec15403ab882000fa07a03880ec05e02dc104e826813208cff07c83c81dc0e406a033c1820be05102480fd5c090037014007c03701800bc05202000c804401d5c08003e81c40dc05001f00ec06002f016803a300f907b03a017009803c01d407002000c805ab812006e02800f807603001780b404001d008803b761abffc1dc0db068033c19a0c6027554042013c05e00f0027f83e41e40ee07203781a80c105f028812407ea804800e006002d014809804001d0088038011a00cd0580288140099049024411c010d006682c01440a004c824812208e0420042200900278124060029010004401d2005001e00c004001d00d004401c005cf05d02b813c09c03901c40c004f026011407603001780b404001f00e80500257c09602000fa07a03880f007602f016d602700ea03c01800b405402000e8068019e60bc05c02901292005001e00c004001d00d005002200e00673831c1700b005482933415a0a2049023410ddc0d0066832017c0b005782a014409d049024411c084d006682a41440a0049024411c08cee05f02bc15a0a9051024811c084aa8084027807c01e004e0068030016009e04e024411c08c0107c83c41dc0ec06802c3c419e0cd054828814009204882133c144092048823c109fc0f3070037c13de60c504e026012b7007802000e206e0280124082029f305402400e2041018f983141580a8052f982f81700b704f026006de60e906c02f01700a905002741330007f83cc1c00be04f50018008003f810407803701050018008002080f006e02000ff983c017c0b805782a40e0036f305f02e015e0ac05480d80596007002000fe06102c013c092020f907983c41b00b8fc07003741b40d404e5c01e008003e81c40d005002080b7a81b40cc065822b6817409e04d822b5819c0c8063821b901a80cc06402d01580a80220097202d01580a8022009002800c004b481c80b405602a004a12022009002800c004c6c5f905b00db1b17e415c02e,0x197518f9187b183217a8175116e21699165015ec15b01519147513de134612a2128a122711db114410ad10300fa60f350eb80db90d3b0cb10c750beb0ba20b590aa80a3809c8097c08ff08b6084607fd07c10785071406cb068f063905c9057f051b04b7045403f10380034402fb028a024e021201d6016700f800ae006400320000) else (0x14006001c408203e01e00e0041e00c004001c40dc06c028010407c03c01c00c3f81e60ce04f7c83cc1b00c805b82a2000fe07d03881840bc04d01d80827813005e02480f8076037010007c03a019fc07983c01da0cc8003cc1da0e005c02c40f00700307e83cc1e20cd060eaf0e285f81fc0f304001fc0fa06e02f012407ddac1e60f105c01840b2049f307802400a204f024d041e008003881b80c205e028013408a03001070307981fc0e206f0325d2079824010804f00f803c009e60c105782b4074010e060f303f81bc0c804fbf00f305600b2fc03cc150028e283f81e607e02ac7813c05e02080dc04001f00c803bf01e60e006e8333cc182091e004001fc0e206102c013c08203c01c00c005e020f907983a01b00c18003e81840bc05002080f003a0140067e03cc1e009c04001c00c205e028010402800cf306602b00fa071036c001f40c205e02800f003a0190067e03cc13804101ef141e60c105f02dc15c0a8fc07802b00fa07103701840a004d02080f005a00cff07c83cc1920c1bc03b01b807c03a0190065c82c015a0aa04e8247cc1da0c5054029411b1e04f017807c03b010007c03a00ed006402c01500a004c0244118084ae05401a007c03b01c00dc06002f01680a401de60b604c0104073a00c50580280122085f307603801820a90460180059e60e003881bc0c8060027f9827c12208f0427983401920b0050027412208e0427982e815804101ef983c01da0cc05679833c1920c5058028013a09104258010006102f01700920450105f81fc08003f81f40e406e03201780a803e01b8088025c0c1e607f037819005fcb8db46af0e283cc0fe077024c001fa0f30700304139abc1e606102f815003ff20f307803801700a804c01840920198003f41e60f006282f01590007c83cc1e00c10544001f20f307802e0151f80f303e01c40de064017f0235783cfcc19e0be05e02ec15c0ac027dc0100071037013c09a030016f982f81700b705702a006de60d006482c015a0a00488238108010,0x170d16a9161215e3159a152a14a0146413f313b7131d12c4127b11e31197113110e8109c106a10380ffb0f8a0f4e0f2c0e880e4c0dcf0d380cef0c7f0c430bec0b480b0c0ab70a6e0a2509b4094408ad0871082807c5076f073306c30687064b05db057704c50479041303c9037d030002a9025f021501bf019a013700d3007d0000)) else (if page < 21 then (0x1800ae04001b808203e01800bc04c0200075702400dc05001f00c005e02d010004401c00be282c414204ee282ec077d58e0617004001c40d805002280c005ffe0f2077839015e0a2aa811004802100a004f02280c00400110047a837014009d0467702f81600af04d822f0015c080037010407c03c01c00c005e0260076402a01300890430213f019009c024010407b9e0a204f824811e0848003f41e60f1056f002e815806002080f6b00f403e01d80c005a02a010007c03a011ce057027812608ff90708364126090044d401fc0d004f01f00ec07003701800bc05a029e2819409b3a05d00f8076039015006b811ac7141520a20490244114089e4066032018a095ff07d03e41e40e105f02dc125d40da06582b412208dad051024812208d04358010006102c013c09202000fdd0079827003969813801cb4c09800c70030010006102f01700a004101f00f0033c80d40660314152091044f983141780b805482170417a0a10277f83cc1dc0de05f79833019609bf30700270120041010c6013005802b80e006e02000c8052c00e004001f40c205e02c008003b69c1f80f303e46013005801c00dc04001f00c8052000f907983a01717c09602000fa07a038810407802d0157202d015006e02200c805c014004f307001800b405602a554005001800918030812407001900a0046e803cc130018fd07983b01b80bbf107603a01a00cf05782b65c0ae03901b80c803e01b80c005e02d011004801c004f306783341520a00488238119e60bc05b829013a099e283cc1500650147e03cc1da0cc0567f03801be0da06b033b5883cf701780a004e8268119dc0de067833418c08e0276782f81600af055029bc015808003881b80d805001e00c005a02400670307983c00e1c507983c00e0055,0x145d13d3133c130c12e91269122011931157110e1077102e0fe50f9c0f5f0f160e8c0e500e070d700d4d0cf60cde0c880c4c0be90ba00b570af30ac10a9c0a7709ed0997094e091f08e308b4086b07fa0789075706e606a9062b05bc0573054104ea04b8047c04260374031102c8028b024f020601ee01a5014f0106006f003d0000) else (0x3601700a004c82501110007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0be050027c13408ec6053025811c088043dc02c01520a60520223c01d20e60720320151d80bc05802b415408cec05e02c015a0a404656027012008d04502133015809c0480234109980ac0480234114084fc07803b41d40e40564001fe0f306782fbe41e60f106c02df6018209d04c8223a81740ac055822bf41f40f906e0307b01820ad0548232000fd07d03b01b9dac2000fa07b03b81bc07ee2832410b1803a8160040019004440120050016808002200e00455400f804401e004f006603200c2051008d70278126090047eb1049dd00608284126018008740381e002a010006802080f807803801800a404c024ba00930480043c41dc0ec074032415e09103847807c037010007c034011003fb01f80f007703781a80c80560117f83e41ec0ee070833c17c07eae0560278126090016003ef80fc04001fc0fa07403600f0077c505b80de000f9070837819a0c506082640c174023c0a204f015c09e03e011008003200eb604800d80217e8ba217c07883a01a00cf05782000fa074030817009a03ce106082d81200360084001c20de06c033418a0a00305b02400c203601800840210006082f816009d04ccf02700bc05c01f00f004001f00e806801c00c8003fc1f60f907903ac1bc0d405f02480fdfe0f2070837c1a80928003e41e40e106f034019a0a00490183fc1f20f2072035019e0c1051028412407e020c7813c05702780f804001f00c803bf81e00c003f81c40dc06b02f014008203e0180083f818008003f81d80dc05e02080f80780380186002b810006e02080f807803801800bc05400ea001fc0c204101e00e006002f0104001fa0fa07a033418a0bc8003f81e80e206e03601a00bc05001f5601c40dc06c034014007803001680a80496007001f40e206102c014004001d,0x162e15e5159b1551150714be1475142c13e3139a1351130812bf1276122d11e4119b115e112210e610aa106e10320ff50f9c0f790f2f0ecb0e8c0e430e070def0da30d8b0cf40cc20c5f0bfb0b8b0b280ad20a610a3e09cd094009110850080707a3074d0703066c05e10598051a04830412036e02d7024001cf017800fb00710000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x11802c00e004001900a00223005801c008003201600a6783241600a004c824411d1c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c8801400600200088030011da0cd06282c01400910474001e20ec06782bc1236e0af0548290122088d0062828012208e042c001fe0f3067830415fe20cd06082b415408cf106482e015a0a90444001f20f607a0324171700a004e826412c088dc05e028013a09a04a6e02f013a09a04a02337014009d04d0250119fc0c005f82d815c09efe06002fc1740b60577803bc1d40e606702ba30058010006402c008dc05e028013a0940465e028013a09a04a0232020fe07e03c01c00c0fe07803bc1d40e60577f030017e0ba057027b801800a104f02701315c09e048023c114086e805c02a414c0a40447402e01600a90530223a01700b00548290111ec0ee074039c18c0a6ca055026811c08c045f602c015a0aa0520233e81dc0ec0758328155e00c005882b81580a8f006002c415c0ac0487603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f407403601710007c83d81d00d805c7d03781b80db065026a000ff07d03d81dc0de8003fc1f40f607702fa000fd07d03d01b80bce006c83581a80c804c4a00d00300148098011c00dd06d035019809cde05f027c1340960476802c012208e0460222f81600af055029811ddc0b005782a814c08eee05f02c015e0aa0534001e20ee07603a01a1e20ee07603a01a00b09601b006002d0150033401600a00488238111a00a00488238118088d0058028012208e0464001e20ee074034016190098048022410c084,0x12bd1266120f11b91162110b10b4105d10070fbd0f740f2b0ee10e980e4f0e050dbc0d730d2a0ce10c980c4f0c060bbc0b730b2a0ae00a970a4e0a0509bc0973092a08e10898084f080607bd0774072b06e20698064e060505bb0572052804de0494044b040103b8036f032602dd0294024b020101b8016e012500dc009300490000) else (0x1e20cd05682a413bfe0f90798360183fe0f3078830415fcc0b605702a014fcc0ae054029c10dcc0b6054029c10d740ae05602ac115d40ba05702b0157d40ba05702ac115cc0b6057029c10dc80ac05402941097409e04e026c115f80fb0750368175ac0b604c025c10da809c04c0254109f808003e81d00e206e0308134078030c004001840bc05c028010407c03001040010407c03c01c00b403a01a00a0046e810007a02080f007603701800a80418008003881b80a004902080f8078029de06782ec1440a004f826c132084a002000e204101e00dc05a02000fc001f40e8071030817809a03c0106803341600a905102801240910475d01e809e03b01b807c03a019b002000c205e02781240400198c01a409204501c0080032014b8033c100071036017c09e030a001fc0c204101e00dc06001196010405a02a01200740231802480e004001900b0052e0071034018409e041017dc010007103601a009e030b001f40c204f026810403f9e0c9053025811c088043da00f00690330190090028a401a00b005002481180117c04001f40f407403600f21002800c00400120060024b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925006801c00c00520240044a007003001480980480089601b007803001680900194c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c,0x158d1551151514d9149d1461142513e913ad1371133512f912bd128112451209118c110f109210150f980f280eb70e470dd70d740d100cac0c480be40b8d0b360adf0a880a3109db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 25 then (0x16c09804981040737004001fc0e206c034010405fc506402b812606a03300bb8a13a03d00f807803b01b806b5783801260608003c41d80d006782c015f1e01f00dc03e01a00c804401dc506682178814009e03e01780a804001100700232c15c0ac055c6013005802080740320169402a00d003701780b405328038819c06e03001480928007d038810407c0290104600b0037010007c032014a080ec06002d01000740171804c016006e01f00e8066f808003e81b00c205501e4a006e03001780b40520088c016006e02000f80640117004001c409e04d01780b63805c01e007c03a0190067c83241520a6052022005140060020008203b01b80c25807d03880ec05e02d014ca006e03001680a404c008f306c02f816e09904a021fcc1820be05b827c13204194012407003001480980491e027810406e01f00d006620049018008002200e0065c40ec06e034019c08c026b0811804c016007002000f1c02e00ec04001f00e8053cc19e0c5058028012208cff07d03e41dc0c105bc001e20ee074034015bfa0f907b03c41d00b8f907083781b80d00504a00d0030014803c00f1802c007c032011003de02bc15a0a9046022fb015e0ad0520274123c5079830417c0bb04d6c02f416e0a004f8266ec1600ad05202441170007f83cc1e00be0574b00d803c01800b4047e60f005702b00820318003e41e60e005c02638a0f306082dc14c096ec05e02b41520910464001e20ee06682b4123ce0b805802a4148088ee05f02bc1540a90477982f816e09f04c80dbc419a0ad04882381111802c010403a0190047902e816c0b30497602ec15e0ad054c001fa0fa07602e6000fd07983341770007c83cc1920c1f907983c41820a9,0x1395135912f5129e123a120811b1114d112a10ae107f10280fd10f7a0f230ecc0e750e1e0dc70d700d190cc20c6b0c150bbe0b670b100aba0a640a0d09b6095f090808b1085a080407bb0771072806df0695064b060205b9056f052604dd04930449040003b6036c032302d90290024701fe01b5016b012f00f300b60079003c0000) else (0x1dc0de068033c1940ae051024812008d042013bb81bc0d0067832810e04e9701b809e03e01b80c005e029008c001f20f30740362000f907503a01ce0e405f02e016e0a901b4a00d004901800a404c011af051027c12408f04270307201c80d406603258010007f030815c092020008fc83c41dc0d005b82bc153c081e605a02b0152c008003081780ae0490100046e8028813c09200f5f010007d03a013408a03c006ff83e41e20ee06803241611e02d813c07c03b010007c01d4104001c40dc0500248114060020008803ab8146071037813ff01e00e005182040834106782000fa071030814009e04d0180082fc08003f81f40dc05e02080effc1f20be05b828e2004f018008002200c0047a02f01700a304e0263701b007603701800bc05a0298003e81d00e205c01e00b404001d00d0047a0028c0e206a03480a7fc1c20dc06c03401412803881940700300148022b00dc04f01f00f007603001780b404001d005c7007803b0100074028011005eae0e282175707140cb8d01800ae05601b008203b01c0090041bb01b40d606a5f905b02b806c02ec6c0b605700d805d60413801cb0209800c5d305600b31b82e807597c190048d120ce0276ae0660132fc02b00597e0150028d5c0ce0276db06d016b2e02e80758d016c036c680ae01757f04e0260038018bf40ac05400b0051900a304800a4032009f905c02c01520a304c024381828fa083f014607c8f01840ae03e01b808003e01a8c016005201f00c8058023c08d5e05a02b0153f01e00ea07202f01600ad05502923803c01000740340190066b006702b809c02ee1066830413a093,0x129d120611b0113f1102107710200fd70f8b0f270ed10e920e2e0def0d8b0d350cd10c460c0a0bc10b360ad20a960a3f09f60994090a08be0875081e0787072306fe06d90659062705e805a90584055f053a051504f004cb04a60481045c0437041203ed03c803a30364032502dc0286026e023c01d80181014200d2007b003c0000))) else (if page < 28 then (if page < 27 then (0xba00a204c0062f808003e81cc0d803cc680ec05d80b8058028ba40a204f027003c01cb802000fa0710370134060011bf03f810007f03e81b80c005a02a013807c03b01b807802555415c0a204c024805c018aaa0c8051026012404800c554088031410804f024811406002000e8046e803c01440980380063d018a0bc05c02c8132085aaa0f207802881380920380072aa83c81e00a204f02480e001eba4555078028813009203800625806c02680f006002d0120046e008003f81c40d604d01800465003801800a4046008aaa0fc056028812407c016554026804401a0068882000e206e028012408a03801800800320148c016007002000c804f2e03e417c09601d00d805c028e8007202d01580a801200500180097e04001fc0fa06e02d813c07d6004001fc0c20570280080033da8b4e0a202d01580a96004001f40c20550280080033f20f307883241337c09602000fa06102680bc05a011be04b010007d036018409a0300168047f81f409a03b01800b404001d008d54027804401e0048003081780a004d01e008003a014006554088014009e045018008002200caaa0fc05702880f802ed403a01700ac02400a0030013b51abc0d406603277033c18a0bb05b82c015e0ad051024aaa050410006102f013c09a04501800800230006102f01600a0038010006402c014c003f81f40c2050027813408203801800826c0b601f00e006e026009df81fc0cf04001fc0fa06402a013c07c037011004801f1c03e813407802000e80640236004001f40c2058026808002328034012406e03001780a40231802c012407002000c8050023abc1b40d606a01fc0c205f02a554017804401e004fc04001f40e806102f016c0a003b010554088014009e04901800b404001188013c092030010006402200e9e02f016009e04901f00dc03e019008dd828013a094046022f341760a004f827412955025c0ae037010407c03701800bc05a01100700122005002780c005a020008802e5c04f01f00ec06002f016809a20050018008002200e002c400a004f01800a4040011003f6a381f983800fe06002f815009f0007c83cc1e20a9a003000fe04101e00e0060020,0x18c81896184c180017b417501691163815df1552150614b0144a13e4137e131a12b6126c121311d4113c10f2108c10190fb50f510f050ea10e650df40d760d070cc80c4b0bd80b8c0b2a0aeb0a6e09e1096408da088307d1076d070906a5064105db059c051f04ac044803cb038203390292022e01ca0173010f00f700a100640000) else (0x1e40e106b02ec14009d04902334015a0a905102801240910475f810007f03e818409e03e01d80bec008003f81f40c204f0268082e9028813c09000f0042e9028813009000c0042e9028813809000e0042fd17442500ac05400dc06002600463405702a006e027c6c5d105702a006e027f207083741ac0cd0495d00510248120010c680ae05600ec0575f8120010f907983c41c00c105c0263ab1c5c1e607f03881bf241700b704f82741332c03600f006002d0120074023c80e006d03501980c804c016008bb81d80de06e036c1a00cf06682881240900274b00d804d01e00c005a029008ff03e81b00c204d01d80c005a024008dd2051027013001c00c70033815c07f03881bc0c15541c00ac05102480c002c0115d2051027813001e00c55507002b814409203000b8045ac41c0060f0076038016808003e01d00c80580220089400dc06002f01680a4032011aaa0ae056028812402e016555064028813c092024007ad3832014409e024007bf81f80f9060028802397438a17e07f03cc10007f03e81b809e03ee0617e07f039010007f03e81900bc05702780fbf01e609903f81f008203fd5c5540e284400a004f0180080032011f305f026007401e00e0063cc1700b704c81fc08203f0147983c01700af05481fc0e004101fdc0100071037019c092030008c001f40e206e02680c004001d008d540880140092030016808003e011e204901b80c005a02901000440199a0bb05802bc15a0a9f907383201600a90520260120084ee05d82c015e0ad04f823aaa0538220084037017809e04d02280c004001100275638185c010007d03881b80c804901800476d1abc2300f907083641a8054010007c032008e406402d01580a804c0240114024004aa804901f00f0076037010007c03a019008c600ae0490100064010007aa8110027812406002000e80463005702480dc04001900455400c8044014009f9078028012607003000638a0f004f01c009804800f4a00e204901b80c005e029008df010007f03e81d00e206b01e7d03781b80db06502ec13fac0cba1c50260123570714098048,0x1801179e173b16ca1666161a15ce1582150f14d01484143b13fc13bd1398134212f612ad124911da114310df106310170fc10f5b0f0f0ea90e840dfc0d980d3f0ce60c9a0c510bc40b2a0ad40a5409fe099b092b08c7085707e40775072c06bc066605bf05320498041c038f033802d2027b023c01e6018f012b00c7007100320000)) else (if page < 29 then (0x17007f03f01e60f0066027009e04101800730015c08003f813c08203e01e00e006e03001780a401dfc0f305c02b815004101f80bf8a14107f03f01e60f106682f016c0a805201a009e04101f00e006002f00800238a17e07f03f01e60a8027810407c02f0147142fc0fe07e03cc120080037013c07c010e285f81fc0fc079826010006e02780f8031fc0f305c02b808203f0140063f81e609f02080fc05e018f3057013c02200f00244009e04901800bc040019008fe03cc15804101eff03cc15c09c02080fc039fc0f306602b809804101ff141e60ee076834019e0c806082f41600af020fc83cc1820ae03800b8051fe0fd07c83d81920b8aa811004802100a004901800bc05a020008ca00e204901c00c0052024008d54088024010805002480c005e02000e80440091007803381580a204f02480e005002480c004001e008f2e38183e41d20a903301923006102a80e0040019004555051027813809200f0072fc08003f81c40ce05e01f00dfcc1e00ac054010406202cf307802a01300410188063cc1e00a802080c405bb00b804e8264122088f305702b015004101880b2020f907982700f806000e4041f20f305601f00c002caaa0fc051027812407c00f6b107801c3f01e00e005702040f80410177f83e41e60f105f02bfcc1c009e04e0104043e60e00540278082028010f9838015c09e02080b8043e60e004f0260082021f305702b015004101880b7cc1e00e004081f4083e60e0057027008202e010f983c015c0a802080c6c008003e81c40c20570268082f808003e81e80e2061026f902b014409c04901a80cc0640160072e008003881a00ce06102780c25c07103700f806e02f014803bc419a0a9051028013e092048e803241600ad051028012409104778833415e0a20500264124091aa802900c8028013700b003e41ec0f407002e00fa07103701840a00300100076c008003881840b805b02780825807d03880ec05e02d01275638181f40e206d03355408c0260070030014809804001900b00500157004001c40ce05001800bc053c40d804d01e00c005a0290100044011f40a004d01e00c004001d00c80440114006e030017808003e01900a00440115500a003701800bc04001900a00440140080025702000fa071028013c07c03b01800bc05a011,0x1a3519aa18f918961796170b168015f51592153c14f3148f145313fd13a7130f12b9127011e3117f10e510330fda0f830f2a0ec60e700e1a0dd10d880d320cdb0c840c2b0c060ba30b5a0b110abb0a650a1c09c6097d092708de087a082307a6074206de067b060b05a8056904aa044603ef03a3030902a5022901ad013100970000) else (0x32e97402000ff07983c41d20c105c02d815c0a204c824810808003e81840b0049022810407003701800b80440200090044011fe0fc07c83cc1e20e0066830416c0ae042020009204502080c005e0200027982d815004101cf141fe0f306082dc15c0a8b002000c205e02c0124040011e283f01f20f3078033415c0410184001f20f30740380191e60cf05b02b8140099042013c08203f01b7c83cc17c0b705702a006d4007e03cc1c00a8038818008203e0107f03cc15006102f8150051c081e60c004001f40c205e02a014009204101f00c004180080030817809e04902080f005e02000cf0207981840be054027f141fc0fc07c83cc1e00b805701c409204101800a0040010f307002b013c0410160087fc1e60b704f826406dc0c2e00fc07982000e2064028013c092030017f9838019e0cd064031415208e0208084032010f3070033c19a0c806282b815208402080b8042010f3070033c19a0c806282a41300840208084030010a003f01e60e0060026010006002080c0041c0c1f80f303881b40cc064fc07983800e206d03301900c160079838013c090040016009e0490100042f80fc079838015c09804001d00e204101f80b4031c5c2e00fc07983c015c08003881900a004f024810406002df907983801820bf054829812c088020d801fc0f3070027813808002c012404001c008f141e60c8063830416e099b003f81e60e005b027810005802480d8040011a083cc1c00cf04001c40c804f0248114060020008803a800fc079830015c08002080fc06e0300107141fe0f3070033c15c08e02080fc042011f305f02e013c09802080e7fc1e60cf05f023c09fe60e00678300100071032013c09204502080f8060020008803bcc1800ae04001c40c804f024811408203e01800b40400110027e03cc1e00d905e02e81700b605802b815a0a904cfe03cc1e00e004081c4083e60e004f0104042011e283e41e60e1020f983c01580410188047e41e60f005c8104062018aa81c509d04d80fe07a03380f807803b01c00dc009fc0f907982e408203f00c79834019a0af054828012208efe07982e015e0a904c010407e018e2c1c5079ff03cc1980b6026010407ffc0f307802d80e004101ff170b803f81e608003881a009e0490187e03cc19a0af054810407bc50a083f81f80f307802000d004f02680f8061c507f03f01e60c0048019008203e01c00c00210007883a81a00cf066832018a0af054026012208e0424a02000f307883b819a0a804e01a007003000e0040011c5c1fc0f303881bc09fc507f03f01e60c004c01b808203e01c00c0031fc0f305b02b808203f,0x1dda1c491b571b1b1ac41a6019ef19a5191b18c5184717f1173d16b3166715a815521509146f13d813341290120511ac114910be10190f580edb0e430dec0d540ca20c170b8c0b360aed0a22095708b3085d081407d7078e07380691063b05d80568054304ed0497041703c10329029101df012d00e100490000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1916 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8384 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x20000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800a020000000002014040040204001120000002010002220181400500060100
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8385 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8385 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8385 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8385 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8385 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8385 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8385 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8385 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8385 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8385 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8385 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8385 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8385 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8385 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8385 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8385 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8385 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8385 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8385 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8385 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8385 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8385 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8385 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8385 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8385 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8385 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8385 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8385 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8385 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 60, refAt (1856+i.val)<8385 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1916) : refAt i<8385 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8385, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1916) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8385, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1916
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb67834c82d9e0e7e0b67863482d9e174e0b67837282d9e07060b6783f08099a163b0371013c428ae0ebe0a2b8681828ae0e3a0a2b83b4828ae01860a2b8063828ae019a0a2b8067828ae156a0a2b81b8809e21337005f04cdc2364133708d704cdc3bb4133703bb04cdc0ef41337085304cdc229c133700db04cdc0364133700dd04cdc3a941337099b0515c28ac163b0b1d05b3c1d7c16cf0b67067ac33d41b7306c106dcc1b0c1b73076906dcc053c1b730d0106dcc058c1b730b8706dcc2f341b73039706dcc14541b7307e7048b433d61d4a0cf581dd833d6077a0cf58429833d6114e0cf5806c833d601b60cf5802f833d611ae0cf5806e833d61dda0cf5846c833d613360cf58515833d6163a0cf583af833d616ce0cf5867a836e6071e0db9804c836e61dce0e80867ac208c19eb0dbd067ac235c19eb03bb067ac0ef419eb0853067ac229c19eb00d9067ac3a9419eb0865067ac058c19eb0b87067ac0e5c19eb00f3067ac2b7419eb0917067ac1f3c19eb07d1067ac03c41cf10b87808c82e1e175e0b87848c82e1e1dba0b87846a8341a16cf06bd05b3c1c7416cf071f05b3c1da416cf00a105b3c340416cf01bb00c342c7607760b1d81de82c7601b20b1d875282c760cb60b1d832582c760cc20b1d877182c7601420b1d855782c76037a0e768515c229c14570a0d0515c2334145708c90515c2314145708310515c20bc145708230515c0d7c145703270515c2b7c14570eeb0515c2c941457038f0515c0e841457039d0515c0c54145708650515c031c145700cd0515c033c145701630515c28ac163b0aaf058ec1d7c163b0b1d05b3c240416cf06bd05b3c22ec16cf011905b3c2ebc16cf0bcd05b3c35fc16cf039705b3c1f9c122d0b1d855782c76156a0b1d808c82c76175e0b1d85e682c76072e0b1d807982c7615ba0b1d848b82c76163a0b6783f382d9e00920520855ac20cc156b082f055ac110c156b05f5055ac305c156b001d055ac2e54156b0695055ac0dd4156b073f055ac31a4156b0ba7055ac1b7c156b0383055ac1f8404cd0aaf832d82abe02320aaf85d782abe179a0aaf81cb82abe09f20aaf83f38245a145703710515c39b41457011d0515c09e414570b830515c196c145705b50515c03cc1491099b84538266e1006099b83ff8266e1046099b81c28266e0fca099b86818266e122e099b81af8266e072e099b858f8266e1b7a099b81bb8266e1ce2099b84328266e02c6099b80dd8266e0f0a099b80c381af20f0b080b03c2c208c0f0b0a4903c2c24640f0b05fd03c2c113c0f0b0225070e4061e0ffe018784038061e10060187865d8061e102e0187838e8061e0e3e0187847a8061e1a0a018780c58061e1b72018786a88289200bf0eed002fc214c00bf08a7002fc3a9400bf03b1002fc1f8c00bf0367002fc300400bf0a2b002fc0e8400bf0187002fc017c038301c103c2c07140f0b01c90392407060e3a01c180e081c7a00bf0281002fc274c00bf0077002fc062400bf03bb002fc0ef400bf00db002fc037400bf0ef1002f40a060d7a028180e481b0200ef0443003bc07240899005f81168017e0092005f805b8017e0156005f84e98017e1016005f80048017e1a4a005f80268017e00be0077803e801de1a5a0077813c801de00ee0281809680a060392028185c180a06145e0281868f80a06116e08e4803bc01dc05030adf0388409e61cda0952803bc18ec00ef03b7003bc20bc00ef027d003bc0a2400ef06f7003bc17d400ef0743003bc005400ef0079003bc01dc04f30b87013cc2ec404f30025013cc1e141569022d836f808b6039206e480c4c196c031301c9032f4061e1dda018783f18061e06ce018787528061e1bc6018781168061e1456018781d08061e122e018781cb8061e1802018784e98061e0752018781dd8061e077a018784298061e114e0187806c8061e100e018784018061e0ffe0187877a8061e030e018987308062619360189835e806260d8601898213806260ebe0189846180626118e01898465806261a42018987778062602c60189806280626071e018984e183a02030f09d300c3c0eec030f03bd00c3c214c030f08a700c3c036c030f00d900c3c201c030f080300c3c202c030f07ff00c3c208c030f0e7b00c3c061c03130de900c4c110c0313044d00c4c10440313044f00c4c22ec0313075f00c4c22fc031300c500c4c230c031301bb00c4c231c031308cb00c4c262403130d2100c4c266c13d90187873d8061e072e018781dd8061e077a018784298061e114e0187806d8061e01b2018781c98061e141a018784668061e1192018784628061e1182018784058061e0756018784118061e19ea018780628061e0ea2018783af8061e1de60187832d8061e0cbe0187847e8061e0cc2018783018061e08f2018787718061e1dee018784e18061e04f2018780968061e11ee018780de8061e02ae018780d68061e0502018783298061e116e018782da8061e19ae018785578061e11ca018786d48061e0312018780c38376a045b038d0116c1d8c045b07690116c2714045b0e690116c1bf4045b022d05b3c1f0416cf01e705b3c098416cf0b4f05b3c2d9c1df7026f0153433d6072e0cf581dd833d6077a0cf5806c833d6019e0cf580b1833d61dee0cf583af833d600120cf58692833d619ea0efb85d183bee07060efb81c083bee1df20efb84e183bee18360efb814a83bee03fe0948877cc201c1df30803077cc1ffc1df306e7077cc32741df306df077cc230c1df30eef077cc231c1df30d21046543bde0cb60ef7877183bba1deb0eed077ac1f8c1deb0917077ac0e5c1deb0367077ac28ac1deb0c01077ac3a941deb0de3077ac274c1deb03a9077ac0eec1deb03bd077ac214c1deb08a7077ac03741deb0c71077ac28341deb08cd077ac23241deb08c5077ac202c1deb0823077ac3bc41deb0ef3077ac3bd41def0cb7077bc24041def0e61077bc326c1def0495077bc18641def06bd077bc1b041def0427077bc22ec1def0009077bc3bdc1185) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x831002fc20bc00bf080b002fc208c00bf005f013cc235c04f308d9013cc266c04f303b9013cc0a0404f301c1013cc3bac04f30d03013cc0c9c04f30adf013cc0e8404f30189013cc2c9404f3038f013cc1d7c04f3039d013cc0c5404f30a2b013cc072404f308d3013cc17ec04f30d07013cc262404f308cb013cc231c04f308c3013cc22fc04f308bb013cc2c7404f300c3013cc1d8c04f30e69013cc327c04f30c17013cc0a2c04f30de9013cc08b404f3027905b3c01341a490b1d814082c76003a0b1d841882c76105e0b1d80e082c7607720b1d859282c76073a0b1d868182c7603120b1d83af82c7610660b1d806382c76019a0b1d806782c76172a0b1d81ba82c76163a0b67803b82d9e182e) (ReplayFast.packedGroup 2 0x26181bf80986103e026184e9809860fc6026181b3809861bc60261860080986146a026183e0809860fe6026184a480986125202618130809be0646026f80f3809be054e026f8575809be12da026f83db809be04de0bee802fc3bb400bf03bb002fc0ef400bf0853002fc229c00bf00dd002fc3a9400bf))))
def a0 : List (Nat × Nat) := [(47,0x1c507e03e41e60cd0570104060020), (59,0x3f01e60e00480204082010), (195,0xbf03f81f80f307002000c806002a013c07c02f), (196,0x3f01e60e00540204082028), (224,0x1fc0fc0798380102041), (278,0x3f01e60e005b0204082036), (304,0x1f20f3078838019a0c506082b8082021), (320,0x3f01e60e0057020408202e), (962,0x5801fc0f3078838019a0a904c82000c20580278124040010), (1367,0xb003e41e60f107002a010005e0278124050020), (1370,0x25011e08003e41e60f1077038019a0a804f01a00c005e02780f807003001780a4040010), (1475,0x5801fc0f307002000c205802a013c092020), (1915,0xb003f81e60e005402000b005402480a0040011), (1916,0xb003f81e60e005b02000b005402480d8040011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a10131c031404c70b8b0131c1d7412390261838d809860dbe026185c5809860eba026180ce80312036b071500dac10f4036b071700dac1c44036b068f00dac04bc036b0175042c4017e18e2005f84298017e1d4a005f84188017e105e005f840f8017e1016005f84118017e0762005f81de8017e1dda005f81d48017e00be01b581bf806d604c201b5846b806d611b201b5817a806d6036a026381dc8098e008e026380e08098e1a06026381938098e164a0263818a8098e05c20263816d8098e1c62026387538098e1c6e026383f38098e00ee0263844d8098e1152026383e08098e182e026385838098e13e2026384948098e039a026385988098e12920263841c8098e0fda0263810a8098e17e20b3a80dac3bb4036b03bd00dac3a94036b005f00dac0984036b08d900dac0bd4036b08d700dac0eec036b085300dac229c036b00db00dac0364036b082300dac09bc036b027900dac36f4036b01b50131c1d7c04c701870131c010c04c702630133c0e3c04cf0e810133c3a7413050263802f8098e1d4a026381dd8098e077a026384298098e114e0263806c8098e01b6026387768098e04c20263846b8098e11b2026381378098e04f20263817a8098e1046026386de8098e036a026383af8098e030e026380218098e06fe026381318099e1936026783608099e1c66026787158099e0d860267828a8099e1186026783b48099e126a026780a78099e118e026780608099e0d56026784658099e03760267866b8099e13be09888131c31c404c708230131c202c04c703bd0131c3a9404c70eed0131c017c04c702610131c236404c708530131c235c04c7026f0131c09e404c70dbd0131c0eec04c708a70131c036c04c702f50131c06d404c7075f0131c3a2c04c709330131c036404c701870131c010c04c7037f0131c28ac04c709550131c098c04cf0e690133c030404cf03bd0133c3a9404cf08530133c3bb404cf005f0133c098404cf08d70133c236404cf026f0133c09e404cf08230133c36f404cf03bb0133c229c04cf00db0133c0bd404cf01b50133c1d7c04cf0e8b0133c31c404cf080b0133c24cc04cf037f0133c036404cf01870133c010c04cf0a2b0133c255404cf02630133c1f9c04cf00cf0133c035404cf01bb0133c266c04cf00f50133c099c051709830145c0a2c08cf06e70233c1b9408cf0c9d0233c062c08cf0dbb046140a2e0ebe028b86af80a2e1cd2028b802480a2e189a028b869680a2e0d36028b834c80a2e1a560e7c8133c1d7c04cf0d5f0133c39a404cf03bd0133c24a404cf03bb0133c214c04cf08a70133c036404cf00db0133c235c04cf01870133c010c04cf0a2b0133c00fc04cf08d90133c0dfc04cf08330133c20bc04cf081b0133c0a2c04cf04670133c2ab404cf01f70133c099c1353038304d4c2fdc135307a304d4c2e8413530b6104d4c1cfc0ad9046783af8119e16ae0467849a8119e0b52046782c28119e0b4e04678233826a61a560e7c84cdc033c133703bd04cdc3a941337085304cdc3bb41337005f04cdc0984133708d704cdc23641337026f04cdc09e41337082304cdc36f4133703bb04cdc229c133700db04cdc0bd4133701b504cdc1d7c13370e8b04cdc31c41337080b04cdc24cc1337037f04cdc03641337018704cdc010c13370a2b04cdc25541337026304cdc39a4133707e704cdc00fc1337003b04cdc266c135309a9050ac260c142b0a15055ec1a64157b0c690372428ae11ae0a2b8741828ae0316054484c1c2ab413050a1580dd82856141a0a1584668285611920a15850a828ae0dce0a2b864e828ae0b0a0a2b86fd828ae126a08fa850ac06ec142b00d5050ac033c142b075f050ac0124142b0c69050ac34b4142b0611050ac1a6c142b0d2b073e426a61db209a98634826a61dce05d884cdc0ef41337092904cdc1d7c1337037f04cdc20cc1337082f04cdc206c1337028b04cdc266c13530aad04d4c07dc1353026704d4c0e0c13530bf704d4c1e8c13530abd04d4c2d841353073f02b64266e16ae099b849a8266e0b0a099b8634815b2126b07c1068940a2e1c6e028b85ac80a2e1692028b83f682852030f06bd00c3c1c74030f071f00c3c1da4030f00a100c3c0304030f01bb00c3406d606fe01b581dd806d6077a01b58429806d6114e01b5806e806d618e201b58506806d6119a01b58464806d6118a01b58460806d6101601b58411806d60cb601b58325806d611fa01b58301806d608f201b5871a806d6082201b58330806d6008601b5801f806d611ee01b584d4806d61cde01b580c5806d609f201b582af806d6116e01b5873b806d60f8201b584aa806d611ca01b580da80a2e1a26028b813180a2e12ba028b832980a2e0c92028b802882e1204f302f5013cc0dfc04f30a0d013cc233404f308c9013cc231404f308c1013cc20c404f3082f013cc202c04f30823013cc0d7c04f30327013cc2b7c04f30eeb013cc2c9404f3038f013cc0e8404f30315013cc0b8404f30e35013cc3a9c04f30e37013cc1d7c04f302790145c00ec051705fb0145c100405170ce70145c1da405170c170145c226c051708ff0145c030405170b070145c1cfc051700cf0145c0da41745027983af809e61c6e02798753809e606fe0279838e809e60886027983b4809e6182e0279844d809e601820279876c809e6160e02798067809e60e7e027981b482e8a04df03bd0137c3a9404df0eed0137c017c04df02610137c236404df08d70137c0dfc04df03bb0137c214c04df08a70137c037404df0c710137c283404df08cd0137c232404df08c50137c230404df08bd0137c200c04df080b0137c1ffc04df08230137c0e1404df07e50137c340c04df09350137c245c04df035f0137c28d404df0b1f0137c36f404df0bff0137c0ddc04df07c10137c3b4404df044f0137c110c04df040b0137c0f3404df041d0137c39c404df018b0137c00ec04df08f90137c39d404df04010137c22e404df01b50137c344c04df08e70137c10bc04df095d0137c01441709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8330133c20bc04cf071b0133c1c7c04cf08f50133c110c04cf09e50133c098404cf019d0133c031404cf075d0133c1b7c04cf027f0133c08cc04d502618097809861712026186d683b22036b07e300dac274c036b08a700dac20c4036b082f00dac200c036b07ff00dac2fec036b0bfd00dac0d84036b028700dac0e5c036b0b1f00dac263c036b0eeb00dac2da4036b088100dac2be4036b092300dac3124036b0e8f00dac094c036b03a100dac0e9c036b039d00dac089c036b02a700dac2a74036b07e900dac1fc4036b0a3500dac06d404c309e90130c098404cf02630133c2ebc04cf01a10133c2e2c04cf091d0133c02440df50263836f8098e012206f68130c098404c70baf0131c058c04c7) (ReplayFast.packedGroup 2 0x9be114e026f8096809be033a026f8064809be1262026f8145809be074e026f85c5809be04de091c8145c200c0517081b0145c2824051708710145c1eac1109026f829f809be0bf2026f8003809be02720c588133c274c04cf07ff0133c201c04cf08030133c32ec04cf))))
def a1 : List (Nat × Nat) := [(47,0xe283f01f20f306682b8082030), (195,0x1fc0fc07983801800ae04001900c00540278104070030), (218,0x7f83f01f20f307003341900c10578200082030), (304,0xb803f01e60e004001c40dc0640300124060011), (305,0x3cc1c00ba05b018008203f), (307,0x1fc0fc07983c01c00c105c02bc152080032018009204101f00f0060020), (311,0x5041fc0f3078038019e0cd06402f81700b005782a413c09804702000d006102700c0040011), (316,0xff07e03e41e60f1070033c19a0c806283001500800278104060021), (325,0x3cc1dc0de06783341900be05802bc11c04e), (1178,0x19a0bb050027c13a099), (1217,0x7141e60be05c02dc15c0a8), (1301,0xe283f81f80f3060026008203e01c00c005e018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9708017c214c005f08a70017c04b4005f08030017c1ffc005f0b1f0017c0e5c005f02a30017c0a6c005f029f0017c0a94005f03bb0017c0ef4005f00d90017c20cc005f082f0017c031c005f00cf0017c058c005f0ef70017c2ea4005f075f0017c0024005f039b0017c2dcc005f0b830017c0db4005f07350017c0dbc005f028b0017c00bc0ee70ef903b9c222c0ee7026b03b9c07fc0ee7038303b9c21fc0ee703810623400be10a6002f8453800be025a002f80b1800be175e002f81ce800be0776002f81de800be01b2002f806e800be18e2002f8405800be1036002f8411800be155a002f801781dce15e60773857b81dce03ea0773841c81dce17ea077383db82c520c43071b0310c099c0c43019d07724090e1d4a024384298090e00be024380da8090e0fc6024384e98090e141a024384668090e1192024384628090e1016024384118090e1d1e024381298090e0486062181c78188604fe06218361818860ee60621848e818860c820621831081eae0dce07ab837281eae120607ab804b81eae014607ab845d81eae0d9607ab867381eae11ee07ab83f481eae1b4a07ab861481eae12e207ab845181eae148a07ab848d81eae06f207ab81c381eae028a07ab800781eae12960ccc83b9c0e3c0ee7025303b9c3a3c0ee70aad03b9c02740ee7009103b9c026c0ee70e9303b9c1c940ee706ff03b9c17f40ee707e903b9c36940ee70c2903b9c25c40ee708a303b9c1a6c0ee7037903b9c0e1c0ee705a903b9c003c0ee7014503b9c252c199906c381c781b0e0e3e06c3804e81b0e0c8206de813fc0e3c04ff044f013fc027404ff064105534099e0ffe026784038099e10060267865d8099e0e360267838f8099e11ea026782218099e13ca02608121c017c04870e8f0121c3a94048708530121c06d4048707e30121c274c048708a70121c20cc0487082f0121c090c04cf00c50133c1d4404cf075d0133c099c04ff0aa7013fc09fc0d87023301354099e1d4a026781dd8099e077a0267806d8099e0fc60267813381b0e01b206c3840381b0e100606c383ff81b0e025a06c380a981b0e123a06c3832081b0e0dce06c3837281b0e193a06c3846181b0e118e06c3846581b0e131206c3869081b0e13ca06c384f681b0e037e06c385c481b0e1b5a0eca8320c20cc0c83082f0320c08cc04d5027b8373809ee193a027b877c809ee1186027b80d0809ee118e027b85c5809ee1196027b84f28262202a7081f00a9c201c02a7028500a9c09fc02a7027b00a9c0a6c02a705d900a9c1b8c02a706e700a9c1b9402a70c9d00a9c1b2c02a7088f00a9c054c0c8308c30320c06940c830d1d0320c0e5c0c8308c70320c211c0c830ca10320c2ebc0c8308cb0320c26640c8301ad0320c361c11bd046783ae8119e0fc6046784198119e105e0467860e8119e13620467814d8119e0466026a8121c3a94048708530121c229c048703bb0121c0ef4048700db0121c017c048707e30121c06d404870e8f0121c099c048709d30121c0364048708070121c200c048707ff0121c06ec0487026f0121c090c08cf07190233c1c5408cf07170233c328c08cf09890233c348408cf09e504f6409be0776026f81de809be01b6026f806c809be100e026f8401809be1016026f83ff809be1046026f8224809be089e026f8226809be1bd2026f845d809be117e026f8461809be118e026f8465809be1312026f8690809be13ca09ec8121c3a94048708530121c31c4048703bb0121c0ef4048708a70121c0364048700db0121c017c0487026f0121c202c048708230121c2144048701630121c031c048707e30121c06d404870e8f0121c099c048702530121c20cc0487082f0121c04b4048702430233c0e8408cf00f50233c03c408cf0eeb0233c273c08cf0b730233c2e0c08cf0ba90233c0a9408cf029f0233c0a6c08cf036d0233c1cd408cf039b0233c0a2c08cf04670320c3be40c83023301354119e10a6046784538119e025a046780b18119e175e046781ce8119e01aa046781dd8119e077a0467806c8119e01ba046786388119e1046046785568119e005e046785798119e15ee046785eb8119e06ea046781018119e1682046781c18119e0f520467837d8119e0dfa046785408163a005f012d0017c058c005f0baf0017c2ea4005f07730017c0334005f03ab0017c3afc005f01450017c00bc08cf06410233c132408cf05fb0233c2adc08cf0c8d048440a2e0f820b508121c229c048707e30121c06d404870e8f0121c099c0487012d0121c09bc0487080b0121c208c048708510121c06ac0487019d0121c0354048700d10121c094c048704670121c2164048703a70121c304c0487093d0121c21c40487028b0121c0e1c048703830121c08cc048702350121c24c4048708390121c089c048702430361c1edc0d870af50361c0dd40d8706c303d5c1ea40f5706e303d5c1b9c0f5706e503d5c19d40f5701a5051441ea60eba07a983a1801e20d8706fb0361c19f40d8706fd0361c05d41081046780b18119e114e046783f18119e036a046787478119e04ce046784018119e1036046781428119e04fe0467814d8119e1262046784478119e072e0467875d8119e08ce06c381d381b0e141206c3844281b0e0f5606c383d281b0e0f520ec08137c202c04df08230137c214404df019d0137c229c04df07e30137c06d404df0e8f0137c099c04df02530137c274c04df08970137c307404df09cf0137c0a9404df029b0137c0e8404df026f0361c11240d87044d0361c04ac0d870b8b0361c244c0d8703a70361c24f40839026f8405809be1046026f8428809be114e026f813781b0e10b206c381d381b0e10e206c3811981b0a10b3012d042cc067410b30b8b042cc119c123906c3840181b0e101606c3841181b0e182606c3843881b0e046a06c3841c81b0e17ca06c383db82bd208cf012d0233c06ec08cf019d0233c058c08cf03ab0233c2e2c08cf0a030233c18fc08cf04c70233c1c8408cf07230233c267408cf0cef0233c052419d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12f00aec05a402bb009d00aec028c02bb027b00aec31240be9002f84e9800be0776002f81de800be10a6002f8453800be01b6002f8310800be005e015d822480576089a015d82088057604de015d80dd83192005f029f0017c0a6c005f07350017c200c005f08530017c1ffc005f0b1f0017c0e5c005f03bb0017c0ef4005f08a70017c0364005f00dd0017c2834005f08cd0017c2324005f08c50017c2304005f080b0017c208c005f002f00aec031402bb075d00aec1d7c02bb0ef300aec23f402bb060300aec11e402bb0ef700aec3b8c02bb088b00aec312402bb08f700aec339c02bb015d03b9c0dd40ee708b703b9c2e540ee708e5056441cd60ec6073583b481cd61cd20735837e81cd6047e) (ReplayFast.packedGroup 2 0xbfb009d02fec02440bfb009b02fec19840bfb05fd0310c1bfc0c4309710310c228c0c4303870310c08fc0c43062103b9c16a40ee7069b03b9c05840ee7073f05e241886155a0621804e818861d260621839281886150205a880aec274c02bb071b00aec1c7c02bb065b00aec110c02bb))))
def a2 : List (Nat × Nat) := [(23,0x38a10107f03f01e60f0070036419a0c105c02bc15008002080f8060020), (169,0x7141fc0fc07c83cc1e00c105f82bc100074030814009204101f00f006c020), (174,0x1fc0f307803801820be054026410006403001600a804902080fc060020), (289,0x1c507e03e41e60f006683041520800270104060020), (307,0xb803f81f80f307803801200800320180092030), (311,0xe285f81fc0fc07983c0120080030812407c010), (317,0x7f03cc1c00b604001c40d006402c01500a004901b00c0040011), (319,0xfe07982e015e0a9048010407e010), (325,0x1b80bc050027413208c), (563,0xf907983801820af0548260082039), (766,0x38a0fe07e03cc1e00e005f02f015e0a803081600a004101f80dc040011), (800,0x3cc17c0b805b82bc152036), (865,0xfe07983801700af054818008203f), (922,0x3f01e60be05e02bc08203d), (980,0x9b02d808203e01d80dc04c016)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b7847b806de120601b7845b806de111601b78135806de11ca01b781ba806de03f201b781c1806de127601b7861f822d2036b081f00dac206c036b0bbf00dac2e2c036b0e2100dac1e04036b08eb00dac3b2c036b08e100dac2624036b072700dac232c036b08d300dac231c036b076900dac230c036b00bd00dac22fc036b075f04ed4066e0232019b84058066e1046019b87478066e1826019b849e8066e017a019b81c38066e0e9a019b83ae8066e123a019b83208066e0cea019b83728066e0bb2019b80ba8066e1226019b85d28066e01e2019b80b08292202bb08a700aec046402bb032f00aec0e3c02bb0a3900aec0b6c02bb02d700aec0e7402bb089d00aec20bc02bb082d00aec206c02bb081700aec058c02bb019d00aec014c02bb0bcd00aec2ebc02bb099f00aec0e5c02bb00f100aec0e6c02bb015d00cdc2bb4033709f900cdc2cac033707e700cdc139c0337009b0290405761016015d84118057610a2015d840f80576102e015d860980576127a015d8570805761662015d83d7805761072015d811a8057610e6015d822480576089a015d848981072015f038f0057c1c74015f05f50057c02bc02bb076900aec026c02bb019d00aec1b7c02bb00bd00aec1f8402bb064100aec1d7c0cb5010d84328043602c6010d80ce80436015e010d808c8043602ba010d80868066e01e2019b80b28066e175e019b876e8066e1d960bc880aec046402bb0a0300aec1c8402bb0edd0770404360232010d843280436033a010d840f804361036010d85df804361716010d8710804360f02010d80848043611d6010d87658043611c2010d87708043611a60726805ac20c4016b082f005ac20b4016b0b2d005ac2c94016b0397005ac0e74175d00af838d802be135600af808d802be171600af85c4802be02ca0ec88029c067400a700c70029c047400a700530057c02bc016b00f1005ac03cc016b0b83005ac005c016b010d005ac2e2c0bf100af80b1802be1dde00af8524802be021600af875c817e200a7071b0029c26ac04c1002f802f800be1d4a002f80178014e0382005385fd8014e1c5a0053875481c82005f07e30017c274c005f005f0017c0eec005f03bd0017c214c005f08a70017c036c005f00d90017c31c4005f0ea50017c200c005f081b0017c1ffc005f08170017c06d4005f01ff0017c00bc00a7037f0029c02bc00a700a90029c28d400a702270029c0a1400a70053005ac2bb4016b098f005ac273c016b02a3005ac2c7c016b0243005ac1f04016b0c49005ac24d4016b03bf005ac21fc016b019b005ac24a4016b0443005ac113c016b044d005ac2a9c016b042f005ac079c016b026f005ac0694016b096d005ac06e4016b0379063c4014e1046005384058014e18e2005384e98014e044e005386798014e050a0053851a8014e0fe6005381bf8014e103e005384038014e10060053840d8014e077a005381dd8014e04a6005381538014e00a600b581df802d610d600b585078057200a709d30029c089c00a70a350029c02a400a700b50029c02bc00a7037f0029c0eec00a703bd0029c214c00a708a70029c036c00a700d90029c037400a70c710029c283400a708cd0029c232400a708c50029c230400a708bd0029c202c00a703ab0029c205c00a708230029c066c00a704430029c113c00a7044d0029c37a400a7040b0029c0f3400a7043d0029c3b4c00a7026f0029c22ec00a708f90029c3b3c00a701b70029c06e400a708bf0029c22e400a707c10029c312400a709350029c230c00a708fb0029c239c00a7087f0029c2a9c00a708c70029c1d0c00a701a50029c1f2c00a708cb0029c3a7c00a700850029c107400a709890029c014c19e1019b84e98066e044e019b81be8066e146a019b80548066e015e019b81bf8066e0ffe019b84038066e1006019b865d8066e0082019b80228066e0a76019b82608066e0e36019b838e8066e0e3e019b847a8066e04ce019b86248066e126a019b84f28066e037e019b80cd809360dbe024d837b80936115a024d86ba809360e86024d80d2809360eee00828113c3a9c044f04430113c00ec080101ff83f1807fe18e201ff8429807fe1d4a01ff81de807fe077601ff81b3807fe1bc601ff8600807fe04b201ff8121807fe05ea01ff81df807fe065201ff863a807fe03fe022787318089e050a0227811380a9a048708070121c200c0487080b0121c206c048708230121c27ec04870a0f0121c0a1404870cf30121c089c04870c490121c2bcc04870af70121c07d4048708390121c2fd4048707b7058a407fe13f601ff8498807fe05ea01ff8194807fe112601ff8162831d2005f0ea50017c214c005f005f0017c06d4005f0c710017c207c005f08070017c200c005f080b0017c206c005f07ff0017c205c005f08230017c0ef4005f03bb0017c00bc03ff03bf00ffc27ec03ff086b00ffc283c03ff028500ffc33cc03ff015d00ffc2bb403ff098f00ffc273c03ff02a500ffc0a8c03ff0b1f00ffc2bdc03ff087100ffc312403ff01f505fa405761046015d84058057619e6015d8142805761006015d81298057610e2015d811980576046a015d841c8057614de015d858c8057615e6015d80fe82f92005f0ea50017c214c005f005f0017c06d4005f07e30017c274c005f08030017c206c005f07ff0017c205c005f02430017c2bb4005f098f0017c273c005f029b0017c2c7c005f002f00aec057403ff044f00ffc027403ff00a300ffc2a9c03ff0c4902004057610a6015d8453805760776015d81de8057601b2015d806d805760536015d81cb805761006015d83ff80576163e015d80178057602ba01ff8151807fe053e01ff8638807fe106601ff8417807fe101601ff8411807fe025a01ff82fe807fe04f601ff8445807fe1d7a01ff8624807fe04d601ff80fc807fe03fe024d84fd809361262024d841c8093610fe024d8428809361412024d815d809361252024d812680bae05d6062184a18188605960aea813dc3a4c04f7064f013dc05a404f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xaf0074c0dfc01d302270074c38c401d30e370074c0bdc01d30e9b0074c1f9c01d3089b0074c22a401d307c10074c2bb401d3098d0074c38d401d30b070074c094401d30b2b0074c073401d302030074c24a401d30e690074c2b8401d303970074c20e401d308850074c252401d302bb0074c345401d302ef0074c2cc401d3039d0074c0d3401d3039b0074c085401d30b3b0074c092c01d3026d0074c03a402bb003b00aec046402bb0bad00aec176402bb05e100aec058c18a100e9838d803a6135600e98131803a602360bd88057c0cbc015f089d0057c202c015f08230057c2144015f08a70057c0434015f038f0057c28e4015f039d0057c02bc01d301190074c057401d3019b0074c03a4036b019700dac0684036b0baf00dac0e5c036b08a100dac227c036b0e8f00dac304c036b093d00dac02f4036b038700dac1d34036b075d00dac2474036b064100dac19d4036b06e500dac05d41749019b83e78066e0716019b839a802f201d308a70074c02bc01d301190074c0e3c01d3082f0074c20b401d308030074c206c01d307ff0074c205c01d3019b0074c2bb401d30b2b0074c0e5c01d30b1f0074c2ebc01d300e900dac1c84036b065d00dac1da4036b075f005e403a6023200e981c7803a6141a00e98466803a6119200e98462803a6118200e98419803a6105e00e98405803a6104600e980da803a601ea00e98074806de02d201b782da806de11fa01b78652806de0c0601b7823c806de0136) (ReplayFast.packedGroup 2 0x15f005f0057c00bc015f08d90057c0cbc015f089d0057c202c015f0c710057c208c015f08510057c235c015f03bb0057c0ef4015f08530057c229c015f00db0057c0364015f00dd0057c3a94015f0e970057c20cc015f082f0057c20b4015f081f0057c200c015f081b0057c205c015f))))
def a3 : List (Nat × Nat) := [(23,0xe283f01f20f30668304082030), (41,0x5041f80f3078038019e09e040019009e04902280c0040011), (87,0x38a0ff07e03e41e60f00668200082030), (90,0x5802000ff07c83cc1dc0b804001840a0020), (134,0x71707e03cc1e00e0067830010006402a013c09204502080f8060020), (205,0x5001f80f306002f81720af0400104060020), (255,0x1c507f03e41e60f1066830415e041), (275,0x1e60e004f0240082021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4108032c01bc00cb00650325402160d7a008580328110a00bf002f002fc029c00bf00ad002fc02e400bf07e3002fc274c00bf0389002fc214c00bf08a7002fc3a9400bf0a0d002fc233400bf08c9002fc231400bf081f002fc202c00bf0817002fc208c00bf00af002fc1fc400bf005f0042c080c010b02150042c022c010b044d0042c37a4010b044f0042c1124010b09e10042c09bc010b08bb0042c24ac010b012b0042c29e4010b01a50042c06e4010b07cb0042c321c010b03870042c0214016707490059c1d0c016701530059c19041205008b84e98022e042a008b80578022e0fe2008b80538022e015a008b80598022e0712008b84298022e114e008b86388022e103e008b84058022e102e008b84118022e00e6008b80378022e0e42008b83918022e0cba008b83e58022e1b4a008b86438022e1292008b837d8022e070e008b81208022e06e6008b80d28022e1072008b811a8022e15de008b80e98022e0f42008b829f8022e1836008b85108022e0dc6008b8045808b60e860084810ac0814042b0427010ac019c0891020580398081600ca06be8101c1c6c0407007302214017e13a6005f80578017e0fe2005f83f18017e0712005f84018017e0ffe005f85fe8017e06c2005f858f8017e131e005f802f8080e0f96020381438080e12920203810280a9a015f0ea30057c1074015f006d02244017e0712005f860f8017e1846005f83f88017e04fa005f814183aaa005f03bb0017c0ef4005f08530017c229c005f00dd0017c31c4005f0ea50017c20c4005f082f0017c017c005f002f0057c235c015f08d90057c02bc040703b90101c070404070adf0101c22740407032f0101c0e3c040702910101c0a3404070b250101c08b4040702d70101c1d740407019b0101c340c040701890101c07e4040702270101c01dc0407011d0101c080c042b01c9010ac1bf4042b05fb010ac1d8c042b00e9010ac031c01850203838e8080e0bea020383b48080e036a020380638030a03f3080b00fcc208c03f3085100fcc207c03f3015d0744406d6141a01b58466806d6119201b58462806d6118201b5845e806d6088601b584f18254a03370e2d00cdc3aa40e4100af8405802be00be00af8638802be104600af8017802be11b200af8428802be077600af81de802be10a600af8453802be01b600af8752802be141a00af8466802be119200af80578066e1b7a019b80da8066e05ea019b81948066e033601f981bf807e603ce01f98113807e6088601f986f4807e6146a01f98227807e6008601f9845d807e607c201f9845f807e6126a01f9847d807e6012e01f98745807e60eba01f9854f807e6051e0c1080f3c096c03cf0b71049b4066e00be019b80178066e11b2019b80da8066e0652019b817a8066e015e019b84058066e18e2019b84118066e10a2019b846b8066e0776019b81de8066e10a6019b84538066e01b6019b806c8066e1d4a019b80f38066e03f2019b81018066e071e019b874e8066e03360215809c8085602c60b868101c0ef404070ea50101c214c040703bb0101c229c040700d90101c017c0407002f0101c235c040708d90101c202c04070c710101c208c040708510101c02bc040701b50101c036c040702f50101c0ca4040701e70101c07e4040707e50101c1f9c0407038b0101c36f4040708650101c3a2c040700cf0101c058c0407025b0101c2e1c040709370101c04e4040700f10101c03cc040703230101c13e404070ba30101c1cfc0a1501f98411807e61b7a01f98453807e6100601f98405807e60ffe01f9848b807e6072e01f9858f807e6170e01f980b1807e610ca01f980fc8080e04060215810a8090e044a0e18810ac1134042b0411010ac113c042b0769010ac1d7c1a01020381948080e05ea020381018085604b60215849b80856115202158169824e2040704010101c028c089d01f98401807e60ffe01f9848b807e6163e01f98194807e605ea01f98405807e6104601f9818e807e604ae01f9813f807e6161a01f984ab807e6115201f98169807e6044a093880f3c208c03cf0dbd00f3c1ffc03cf080700f3c200c03cf0cbb00f3c0eac03cf063b00f3c130403cf071d00f3c1c7c03cf08f500f3c110c03cf0d0500f3c277c03cf025b00f3c24dc03cf02d300f3c2dc403cf0b1700f3c076c03cf089700f3c3b3403cf0add00f3c06ec03cf06df00f3c0274133901b58017806d6104601b58057806d61b7a01b58405806d600be01b58638806d611b201b58428806d611ae01b581dd806d6077a01b58429806d6114e01b5806d806d601b201b58752806d61d2e01b58417806d6105a01b585a6806d61dd601b581d0806d6113e01b583f2806d61d1e01b58596806d6072e01b580da8079e06fe01e780db8079e089201e782218079e04fe01e787488079e037e026e80dbc0bdc1d3501b58086806d6071e01b58361806d6170e01b580b1806d6034201b5805e806d61d2201b583ae82472015f080b0057c017c015f0c710057c208c015f002f0057c2364015f08510057c235c015f03bb0057c0ef4015f08530057c229c015f00dd0057c3a94015f08310057c20bc015f081f0057c2274015f032f0057c02bc036b02f500dac0d7c036b0e3900dac2c94036b0d0300dac0e3c036b029100dac0e74036b027900dac2194036b00c700dac0334036b016300dac2abc036b01b500dbc0464036f0bcd00dbc02d4036f07e700dbc139c036f0e8900dbc03a407c101b58453806d61a0601b58557806d605ea01b58405806d6104601b58428806d6141a01b58466806d6119201b58462806d6118201b5845e806d6103e01b582fa806d60dbe01b580da806de0fce01b7829d806de1d1201b784f18275a036b080b00dac208c036b085100dac2834036b08cd00dac2324036b08c500dac2304036b08bd00dac245c036b0c1d00dac0e5c036b015d00dac3b1c036b09e304a94057605ea015d8405805761046015d85b78057604b6015d870c8057605a6015d80ed82c5a01d300090074c005c1705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9330053c2f44014f0b170053c0dfc014f03690053c0754014f01cf0053c294c014f08970053c3094014f08a10053c0e84014f023d0053c022c014f01190053c02b4014f06ab0053c029c016700910059c0e3c0167026b0350402b600ce00ad8501802b60e4200ad829f802b61dba00ad83b483b7a014f0a0d0053c2334014f08c90053c2314014f080b0053c208c014f09010053c1254014f06190053c1b04014f05150053c22ec014f07690053c1d84014f01390053c23dc014f00bf0053c22dc014f00c90053c03dc014f08e50053c2d4c014f0bb70053c1ccc1169008b838d8022e00ce06bc802fc00bc00bf09d3002fc017c01170c010045c019401170bfb00ff4019600ca008b82138022e00c6) (ReplayFast.packedGroup 2 0xad8506802b6119a00ad8464802b6118a00ad8460802b6117a00ad8039802b6140600ad837d802b60bf200ad8371802b61dba00ad848f802b613c600ad8066802b602c600ad8670802b619d20cea8053c0e24014f08a70053c20cc014f082f0053c202c014f08230053c38a4014f0c1f0053c0854014f07e50053c1f2c014f01e50053c0bdc014f))))
def a4 : List (Nat × Nat) := [(23,0x7141f80f90798334082030), (47,0xe283f01f20f30668304100041), (50,0x1e60ae0540240082031), (66,0x3cc1c00ae0480180082031), (69,0x3cc1e00e00570180082031), (83,0x1f80f907983c01c00cf066832018a0c005702101000540278104062004), (86,0x7983c01800ba05b027812008404001840a804f024810407c03c0188080022004), (87,0x1e60f00560240082031), (116,0x110028013c092030014808003e011), (174,0x2000f3078833c19a0c5057826412208e), (205,0x1f80f30780380102041), (218,0x1100798380120084030013c092030014808003e004), (219,0x79833c19a0af054828012208e), (243,0x1f20f1077034019a0c5057828012208e), (252,0x8003cc1e20d006783341900c505782a0122084), (257,0x3cc1e00e00480180082031), (258,0x1e60f00570104062011), (266,0x1e60f00570240082031)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3890011c31c4004708530011c3a940047081f0011c202c004708230011c0ef40047005f0011c2364004700230012c0bd4004b00250014c2144005303290014c24dc005302d30014c0c8c005300290035c079c00d70b170035c076c00d708970035c245c00d707e50035c29ac00d7078f0035c1e8c00d708870035c2b64162500298011800a6005e002981c4800a600be0029846c800a605ea00298012800a606520029849b800a6064600298014801ae014e006b8208801ae00d606488053c01bc014f0069020e400a6004600298017800a607120029802f800a611b20029817a800a6004a00298194800a6126e00298191800a61cd2002981de800a6059e00298169800a611ae002981dd800a610a600298453800a601b600298752800a6105e00298416800a6100600298405800a60ffe00298411800a60fca00298681800a6063a00298676800a61656002981af800a6163e002986de800a6089e0029813f800a6089a002986f4800a6154e0029845d800a60eba0029845f800a6118600298463800a61196002984c4800a613be0029873a800a60376002980dc800a6017e002981bf800a6044e0029851a800a6126a002983e0800a616b600298217800a606f2002980d2831e2004b005f0012c2364004b00230012c0bd4004b08d70012c00bc004b03890012c0eec004b03bd0012c214c004b08a70012c0374004b0c710012c3a94004b08070012c202c004b07ff0012c208c004b00250014c24cc005300290053c0214014f03230053c0794014f0c0f0053c24dc014f0c3b0053c076c014f02dd0053c225c014f0b310053c245c014f09150053c0864014f07d10574402161c5e0e448014c208c0053080b0014c24cc005303710014c0bd4005303890014c229c00530a0d0014c2334005308c90014c23140053082f0014c20b4005308030014c1ffc005303850014c1f9400530d030014c0c7400530bd10014c2cac0053035f0014c0dfc005303970014c2c7c005303770014c22a4005301d50014c089400530e710014c271400530c0f0014c2c5c00530b410014c077c005308390014c08dc005300650014c1e14005300290042c058c010b00610042c02fc010b075d065b401960d7a0065803081a52004b00230012c017c004b08d70012c00bc004b03bb0012c0ef4004b08530012c229c004b00d90012c3a94004b082f0012c20b4004b08030012c1ffc004b08230012c0214004b00650012c0e14004b07e50012c340c004b031d0012c2cac004b035f0012c0e5c004b0b1f0012c36f4004b044f0012c0ddc004b04270012c062c004b0e710012c0184004b0e750012c1074004b01bd0012c2ffc004b0a3505c34008e00be0023846c8008e11ae002380178008e0712002381dd8008e077a002384298008e114e0023806c8008e01ba002386388008e1d4a002384038008e10160023840d8008e102e002384118008e014e002384288008e00460025817b80096004a00b38724802ce15da00b38726802ce1dd600b380f2802ce169a00b3858b802ce187600b3844e802ce065e00b380ed802ce06fe00b3849c802ce112e00b38535802ce128200b38450802ce0f1e00b383d2802ce051a00b381a6802ce121e00b38177802ce0586087c8012c017c004b08d90012c008c004b02f70012c202c004b0c710012c208c004b03bd0012c3a94004b08530012c0eec004b08a70012c0374004b00d90012c00bc004b08d70012c029c004b08510012c0e24004b082f0012c20b4004b07e50012c3a3c004b0e9b0012c0dfc004b00250059c02e4016700b300a9c0e3c02a7012b00a9c21c402a7032f00a9c0b7c02a70b4d00a9c2cb402a70c1d00a9c080402a7020900a9c2bc402a70b1700a9c077c1071012b83f2804ae105e012b8416804ae1016012b8411804ae046a012b841c804ae03be012b858b804ae03aa012b811e804ae112e0b2a805cc227401730225005cc2d34183900b3846b802ce10a600b38453802ce005a00b3808c802ce11b200b3817b802ce071200b381dd802ce077a00b3806c802ce01ba00b38638802ce005200b38036802ce140600b38390802ce1dba00b38056802ce0a7e00b38454802ce127200b382d2802ce06da00b380a2802ce139a00b384cf802ce0e9e00b380b1802fa005302f70014c229c00530a0d0014c2334005308c90014c2314005308c10014c202c005308230014c1714005308ff0014c1844005306990014c1234005301510014c23dc005308b70014c23940053093b0014c02b400530a1f0014c22a4005309390014c15b40053036d0014c077c005301450014c237400530029054d402b60ec200ad85e6802b602c600be8016c1c6c005b006d034a4009605ee0025874d800960fca00258405800961046002580f280096162e002580ea8009614a60025860e80096185a002585a6800960fee0025844e82d1a0047002f0011c008c004b092b0012c1124004b006f032e4008e005e002380578008e10160023802f8008e11b2002386388008e1046002381de8008e1d4a002384298008e0776002384538008e01ba0023806c8008e11ae002380538008e10a2002383f28008e004a00238011800b6071e002d849e800b6065e002d86de809fa004b07cb0012c007c004b0ed30012c28d4004b03e10012c1f04004b07f704a44008e005e002380578008e077a002387528008e10a6002386388008e0776002384538008e01ba0023806c8008e00be0023846b8008e11b2002380538008e0712002386d28008e1d1e002383f28008e0406002384178008e105a002384118008e0046002586de80096169a0025813780096165a002580de80096072e0b868011c02bc0047080b0011c208c004708510011c2834004708cd0011c2324004708c50011c2304004708bd0011c0eac0047089d0011c0cbc0047093d0011c0a44004700ad0011c102c004703cd0011c10bc004704010011c2a9c004701510011c247c004709e30011c033400470b930011c2e5400470ce10011c00b4004700230012c00941211) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2982cf800a61a8607088012c1f94004b0ea50012c066c004b00230012c27cc004b08070012c200c004b07ff0012c205c004b03bd0012c0eec004b08a70012c2944004b07fd0012c20d4004b00d90012c3304004b079f0012c1e74004b0a3d0012c1c24004b06b30012c1c34004b070b0012c10e4004b09890012c21fc004b0ad50012c1fa4004b02950012c2b1c004b09c90012c341c004b0eeb0012c1bbc004b0c230012c2354004b03a10012c025c004b01a50012c060c004b0d2105424008e1d4a002381de8008e10a6002386388008e005e002380118009607720025805d800960336002586818009611b20025817a800960312002580378009600c60025803b8009603f202808011c00bc0047) (ReplayFast.packedGroup 2 0x35c39a400d7019b0035c27cc00d700290035c01ac00ef068b003bc1a5c00ef0699003bc1a6c00ef09f7033e401ae005e006b8390801ae0e16006b8391801ae0df6005f80bc83752005f01310017c2ebc005f01630017c0584005f01ad0017c0314005f07610017c14cc005f05430017c05cc1a890029838e800a6135a0029837b800a60e3e))))
def a5 : List (Nat × Nat) := [(17,0x38a0fc07c83cc19a041), (18,0x7141f80f907983c01900c105702a4120041), (20,0x3f81f80f307603801980c105d02a413808c03000c0040011), (22,0x3cc1e00e00560180082031), (23,0x7e03cc19809804001c40c205e02c010407c03c01800b4040011), (47,0x7f03e818409a03b01800b4048011), (50,0x3cc1c00ae0560180082031), (53,0xfe07e03cc1e00e006603041740ac054827013008c02f016008203e0180090040011), (66,0x1e60ae05602a0082031), (86,0x30010006102f013c09204101f00f0040019), (92,0x7e03e41e60f0070033c1800b8057828413e091), (149,0xf907983801a00cd06402c015e0a9053824411c084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x157007fc068401ff00a9007fc2e0401ff0769007fc03fc02a706c100a9c21540e41014f80908053e175e014f86938053e1dba014f84698341a0217038f0085c1acc021700a70085c0264021700930085c228c02170927036a402ee033600bb838d802ee0d7a00bb838e802ee088600bb8766802ee0e1200bb80c2802ee033a0d768017c2364005f08d70017c205c005f03bd0017c0eec005f08a70017c2944005f08350017c0374005f00db0017c2524005f07090017c1c2c005f04390017c39b4005f07eb0017c0114005f00a70757400a6004a002983f2800a61d4a00298011800a613aa00298417800a6105a002981de800a6166600298014800be159e002f818f800be1656002f81cb800be0606002f8159800be167e002f85a0800be0faa002f83ec800be0706002f8017802ee06fe00bb8059828d2005f0e690017c2364005f08d70017c066c005f002f005dc02ec021704390085c1134021704490085c0f84021701250085c336402170761005e402ee1cd200bb846c802ee11ae00bb81de802ee077600bb8090802ee014a00bb81c7802ee130e00bb8053802ee01be00bb8070802ee1cda00bb8054802ee175e00bb8693802ee1dba00bb84698341a01670b510059c2d7c016707ad0571402a602c600a980ab802a6035a00a9805e802a6170200a983a8802a60ec200a986728150a014f06b30053c024c0ddd00a580908029610ca00a580638029602c600a585d780296175200a5808580296021200a585c08029614fe00a5807e81aca005f019b0017c1c6c005f06bd0017c3b34005f06950017c1c24005f019d062b400a6004a00298599800a611ae002983f2800a61d4a002980cd800a600460029874b800a6106600298417800a61036002983ff800a6102e00298411800a6077a002981dd800a6114e002983fe800a6106a0029806e800a601b6002984f4800a60f16002983cf800a60f360029851e800a60e1200298359800a60e160029821c800a60d1600298736800a6167e00298577800a61d86002986de800a6008a00298756800a617da002980c6800a6071e0029804c800a6013e00298134800a61a3200298611800a60bd600298299800a6068a002980fe8309a004b07e50012c3a94004b00230012c2754004b080b0012c208c004b03bd0012c0094005302530014c00a4005f0acf0017c26fc005f0c030017c0c7c005f02a50017c0a7c005f029b0017c273c005f07350017c0e5c005f03030017c0acc005f04670017c2cfc005f0b410017c1f64005f03810017c1f2c005f02330017c08d4005f08390017c015c005f0b510017c28d4005f019b0017c00bc014b04390052c110c014b044d0052c1124014b041d0052c0f84014b03f30052c0494014b01410052c1ce4014b00130424400be0336002f801780296014200a580ad8029602c600a580d080296035a00a58062802961d2600a5874c802961d2a00a580528029e0e4a00a7804e81b92014b0d770052c3894014b0d290052c06c40b5100a1805080296024e00a5869380296175200a580a18169a0143070d0050c1c2c014305970050c04c41501005785728015e0f5a0b5e8017c066c005f071b0017c1c74005f06c30017c1a54005f07090017c05cc005f08910017c03441ac500298012800a604a6002983f2800a61d4a002980cd800a60046002984f9800a60ffe0029840b800a6077a00298453800a614a2002983fe800a6106a002983cf800a60f36002983ce800a6147a00298384800a60e1a00298385800a608720029843f800a6167e0029856a800a60fe600298563800a6139200298022800a6111e002981d0800a60b2e002981cb800a61082002980d082a02004b07e50012c0e14004b0ea50012c008c004b09d50012c0ef4004b00250014c2b3c005309bf0014c300c0053031f0014c0a940053029f0014c0a6c005302a30014c273c005303970014c0c0c005302b30014c0abc005302ab0014c2cfc00530b410014c1f64005303810014c1f2c005303830014c00a4005f09fb0017c00bc00af0a35002bc2d7c00af0b51002bc082c15c5002f8734800be0336002f80178015e084e005782218015e0892005782278015e07c20057821e8015e0ec209d08017c066c005f09d50017c20cc005f082f0017c0ef4005f03bb0017c00bc00af00a5002bc39c400af0e81002bc399400af0aad002bc09a400af00e1002bc0dd400af00570050c045c01430e6d0050c01dc0143006b0050c2ebc01430d310050c055c014301a10050c1ce401430b810050c39fc0143036d05a8401de0d7a0077805081c7a00af06b7002bc02840e31002f8734800be0336002f80178015e00ae00778090801de00d6007785d7801de02c6007780b0801de035a00778062801de0ec200778299801de0a2a007782a1801de1a8e050a8035c053c00d7014b0035c051c00d709d90035c235400d70d0706754015e0e360057835e8015e0e3a0057838f8015e0e12005786e88015e0246005780b98015e003209788017c39a4005f019b0017c201c005f08030017c1ffc005f03bd0017c0eec005f07070017c1a3c005f07150017c1c44005f07190017c328c005f00df0017c3484005d00298734800a610360029840f800a61696002981c2800a60336002984f9800a613aa00298403800a6077a002981dd800a6077e0029803b800a605d200298172800a600d60029851b800a61222002983d8800a6126200298054800a61ce200298732800a61852002985ae800a615ea00298733800a606ea0029839c800a618d60029802b800a6005200a782138029e089a00a782248029e083a00a78708810ba005308af0014401de101600778411801de14ce007783d3801de1262007785a2801de0f6a02ec8035c206c00d7081f0035c2d2c00d7019b0035c275400d708330035c20c400d708070035c0ba400d702e50035c31b400d70a370035c244400d707b10035c0e7400d702770035c2d7400d70a350035c01ac00ef0439003bc110c00ef044d003bc112400ef044f003bc27dc085d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xea50014c066c005300230014c20bc0053082d0014c0ef4005300290017c1f2c005f002f0052c0c7c014b0b2b0052c0e5c014b03030052c0acc014b0c530052c0e0c014b00a50020c010401ff0045007fc010c07c100418221801060082053a8052c2364014b08d70052c066c014b03bd0052c0eec014b00bb0052c042c014b00a5007fc03fc02a709c500a9c24bc02a700a100a9c252402a7016300a9c1fac02a700bd00a9c029c02a7074f00a9c1d8402a708af026a4042e0872010b82138042e089a010b82248042e07c2010b80928042e0ed2010b866c8042e0ec20862807fc236401ff08d7007fc0ef401ff03bb007fc029401ff0121007fc042c01ff00df007fc038401ff0e6d007fc053c01ff) (ReplayFast.packedGroup 2 0xa708650029c02f400a7038f0759400be11b2002f846b800be0336002f83ff800be102e002f81de800be0776002f8453800be0ffa002f841a800be01b6002f851e800be0872002f8299800be00a6002f81c6800be0ec200bc8014c0094005307e50014c0e140053))))
def a6 : List (Nat × Nat) := [(18,0x38a0fc07c83cc1e00c10548240082030), (20,0x38a0fc07c83cc1e00ae0548240082030), (23,0xe283f01e60f007003301900c005c02a413c0980480104060020), (32,0x1e60e004c0240082021), (41,0x5001e60c005c027813008002080f0060020), (43,0x1b80cc05e02b01400940480234116084), (53,0x38a0fe07981840be04f), (59,0x3f81e60e0057018008203f), (80,0xb003f01e60f007003301380800308160040011), (83,0x3cc1980ba057013008203f), (84,0x5841f80f30600260100050026811408203c018008002200e), (89,0xdc06602f01580a004e8250120084), (93,0x1f80f307803801980c005702601200600278104060020), (167,0x5801f80f304001840b00540278134040011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b38264806ce0cbe01b382a1806ce116e01b38002806ce11ca01b385b9806ce170601b386188356a0363014100d8c389c03630e2500d8c212c03630ee300d8c1dd403630c6500d8c33ac036301b300d8c23541a0d014d809380536029a01b180ac806c602ae01b180d6806c6034a01b18390806c60a7e01b1832e806c6000a01b185b9806c6159a0ce480d2c0684034b012700d2c207c034b081b00d2c060c034b01a500d8c234c0363072500d8c197c0363072700d8c35840363016700d8c238411d501a580d680696034201a580a08069602e601a586bb806961c4a01a584bb806960efa01a583c1806960ea201a5847580696018a01a5847080696036201a5846a81c9a0313012700c4c058c0313019d00c4c05340313039700c4c273c031303a100c4c060c03130a0300c4c1c840313072300c4c14fc0313014100c4c353c0313084b00c4c052419d5018385c58060e1082018380b98060e11a6018383928060e0e4e0de080a6c049c029b0d2700a6c2ebc029b08d300a6c1c94029b014d00c1c052403070d0706754054e0e6a0153838d8054e0e3a0153832d8054e0e3e0153829d8054e02a6018380b98060e000a0183804b8060e1c120183837b8060e12e20183811f81a5201f70735007dc066c01f70807007dc200c01f703ab007dc1ffc01f70709007dc32a401f704b5007dc1c3401f7070b007dc14cc01f7070f007dc195401f70131007dc1d8401f70005007dc03ec030700c700c1c0324030700cf00c1c058c03070b7300c1c394c03070cc700c1c353c0307072b00c1c348403070d9900c1c04f4109500fb8299803ee0ec200fb8387803ee106600fb8418803ee105e00fb8411803ee018a00fb85e3803ee1d2a00fb804b803ee04d600fb811c803ee124e00fb8377803ee109a02728017c0ef4005f00230017c0094005f098f0017c00a4005f029b0017c0d84005f0ea50017c066c005f081f0017c206c005f03bb0017c2d2c005f09c30017c3a04005f0ef30017c0694005f002f007dc0c0c01f709cf007dc0e8401f702b5007dc0ab401f702b1007dc2b6c01f709c5007dc031401f70163007dc067401f70183007dc296401f70e8d007dc054c01f701e7007dc049c01f700fb00c4c06240373039d04254060e0e12018383598060e0e16018383878060e0262018380c182e2a034b019b00d2c10e4034b042700d2c110c034b044d00d2c1124034b044f00d2c0494034b076900d2c05cc034b018300d2c2a24034b019d05c4400be004a002f84c7800be0536002f84e1800be1de6002f81b0800be1d02002f840d800be103e002f85a5800be077a002f8011800be0052002f8151800be053e002f8752800be0336002f84f9800be005e01a580d2806e6037201cf84e78073e074201cf81568073e056201cf80e78074e03a601f384fd807ce03ce01f38746807ce018a01f383b1807ce0ed201f384e2807ce114606fc80f3c1c5c03cf065900f3c1adc03cf071500f3c1c6403cf017300f3c319403cf019d063e4074e077a01d381dd8074e077e01d380c48074e05d201d380f9824c2039f081f00e7c201c039f091100e7c1ec4039f07b90575406e6005e01b98740806e614b201b980a9806e6024e01b98779806e6103601b9840f806e6169601b980cd806e6106601b98418806e6077a01b981dd806e6072e01b98157806e6055601b980bc806e6018a01b983b1806e60ed201b984e2806e60dfa01b98139806e60d8201b98390806e6131601b9832f806e60a8601b98372806e6114601b9851b806e612d201b984fd806e6126201b981b780bba034b0ea500d2c008c034b098f00d2c0d84034b029b00d2c270c034b002f00d2c3a04034b0a5900d2c054c034b012700d2c0ef4034b03bb00d2c037c034b0ef300d2c206c034b081f00d2c2d2c034b002900d2c066c034b0e6900d2c0314034b00cf00d2c058c034b019d00d2c05e4034b039700d2c273c034b03a100d2c0ab4034b02b100d2c03ec034b0e8d00d2c212c034b039d00d2c3b8c034b018900d2c1adc034b053700d2c1b64034b0dc50347403ee028200fb807d806960d8201a583928069618fa072080c4c207c0313080700c4c0b94031302ed00c4c1ed41221017980ce805e602c601798093805e6175201798693805e601f601798360805e60e42017984c582e2202a7019b00a9c1ffc02a7080700a9c200c02a70cbb00a9c1c6c02a7071d00a9c23d402a7071f00a9c3b9402a7012900a9c05cc02a709e500a9c06741711002f8779800be1d02002f80cd800be100e002f8401800be0756002f83ff800be0e12002f8359800be1952002f8317800be096a002f8386800be0e16002f8299800be0e1e002f832a800be0daa002f8632800be000a002f80c1800be0192002f8067800be0376002f8729800be198e002f869082672005307ff0014c205c00530a510014c1ff40053079f043f4009600460025875280096104600258012800a611b200298014800be005e015381138054e00820153844e8054e0216015386de8054e114e0153841a810e2005f00290017c0094005f08d90017c1f94005f00230017c3a94005f08230017c00bc02a7010b00a9c229c02a7083500a9c014c02a7043900a9c22741b79010b83f28042e105e010b84168042e063e010b818182caa00a708d90029c235c00a7019b0029c3a5c00a703bd0029c0eec00a708350029c036400a700db0029c17ac00a7010d0029c0e3c00a7009b0029c19040da9002f8014800be004a002f846c800be0fca002f8752800be0336002f8011800be105e002f8416800be183a002f85a6800be113a002f80178014e063e005385958014e072e005380858014e10ca005380298054e071e015381c681cd2021708d90085c235c021700ff0085c10e4021704430085c1134021704490085c049419b100ff80ce803fe02c600ff846c803fe11ae00ff8052803fe024200ff85d7803fe02a200ff8084803fe0bd600ff82fd803fe1aee05f88052c1c6c014b071d0052c1c24014b0d770052c29641355) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a100a6c2e2c029b084100a6c05c413c900a1840380286100600a183ff802860142014d8425805360ed60d20807dc263c01f7029b007dc0a7c01f70735007dc0ef401f70023007dc00a401f70acf007dc0e4401f70361007dc1f8c01f70ea5007dc066c01f70e97007dc0eec01f700fb00a6c2964029b00df00a6c054c029b012700a6c0624029b014d00d2c0e5c034b09cf00d2c0e84034b01a500d9c280c0367072100d9c1c8c0367053f00d9c19740367098900d9c2f1c0367076100d9c0014036708cb00d9c1b8c036700c500d9c381c036708c700d9c249c0367009700d9c1694036708a3064f40696024e01a5840580696030601a580d2806ce031a01b380ca806ce035e01b380d8806ce145e) (ReplayFast.packedGroup 2 0xa6c060c029b019d00a6c0684029b01af00a6c06c4029b072500a6c197c029b0db70446404c60ffe01318403804c610060131865d804c60e360131838e804c611ea0131838f804c60b3e013184f2836aa014307090050c32a40143070d0050c1c2c0143070f0050c165c014309890050c04c4014301450050c0284029b))))
def a7 : List (Nat × Nat) := [(18,0x1c507e03e41e60f00548240082030), (20,0x4041e60cc0640314182041), (23,0x7141f80f907983c01820ae0480104060020), (41,0x7141f80f307803801980c005c02bc15209e0248104060020), (80,0x1fc0fc07983c01c00cc04e02000d004c02280c0040011), (82,0xe285c01f80f30780380198080030013c060011), (125,0x1c507e03e41e60f006082bc15009802080c0040011), (127,0x38a14107e03cc1e00e0066030013c08002c00c0040011), (133,0xf90798324152099), (152,0xfe07e03cc1e00e004e02000c806002680c0040011), (166,0x71707f03f01e60a804c82000e206803081500a004d02080f0060020), (188,0x2820fc07983c015c08003201840b004d02280c0040011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e50017c0e14005f08d90017c0dc4005f019b0017c3a5c005f07ff0017c205c005f03bd0017c0eec005f08a70017c1ff4005f00d90017c036c005f0ed50017c3b6c005f0a3d0017c0434005f019d0017c06bc005f00990017c029c005f009f0017c02f4005f06d50017c1fac005f05eb0017c1d44005f07610017c1a2c005f0ed707624004600460011841780046105a001181de800460022002f81c4800be015e002f8014800be0fca002f83e5800be005e0073821c801ce106a00738453801ce063e00738595801ce05660b3e8017c0ef4005f00230017c0044005f03890017c02bc005f00290017c0094005f08d90017c235c005f09f30017c0854005f0c090017c3a94005f02030017c066c005f08230017c01cc005f0dbd0017c0484005f0a030017c2804005f07210017c1c2c005f06fb0017c2274005f0edd0017c1da4005f01410017c20d4005f05f90017c229c005f00950017c042c005f0a41029f400960f96002583f280096102e002583f880096004a002f8528825220053092b0014c11240053006f032e400960fc6002583e580096063e002584e78009605660b3e8008c3a940023019b0008c008c002300250008c0044005308d70014c2364005300290017c0dfc005f02270017c28d4005f00410017c1f9c005f098d0017c2d34005f089d0017c00bc014304390050c109c014304430050c1134014304490050c1044014308350050c0494014301850050c1da4014301730050c1d7c014308a70050c27f401430acf0050c377c014300990774400be11b2002f846b800be0336002f8022800be0e36002f835e800be0e3a002f832d800be0e12002f8094800be02e6002f80c2800be0ed2002f83af800be13fa002f81c7800be1d620eb48014c0044005308d90014c235c005300250014c3a940053019b0014c008c005300290017c00bc014304390050c110c0143044d0050c1124014304110050c0494014307690050c33640143075f005e400be11b2002f846b800be1d4a002f80cd800be0046002f8405800be1046002f81dd800be1b7a002f844e800be065e002f801780286024200a1805080296014a00bb8517802ee099200bb832f802ee0bf600bb845b802ee0ebe00bb80a8802ee11ca00bb8699802ee10ca00bb805e802ee071e00bb81c681cd2014b07690052c029401770865005dc02f40177038f005dc1d440177075f005dc28e40177065d005dc0e7417a500a580b18029619b200a585de817e2014308d70050c00bc014301210050c066c01430a0d0050c201c014308030050c202c014307ff0050c208c014303bb0050c23a401430ca90050c18bc014304b50050c1c34014306550050c17ac014308c70050c1da40143075f0050c0544014300170050c230c014300bd0050c22fc014300c70050c0334014301630050c03fc014308bb0050c342c01430b810050c34240143084b0050c1dac014308f70050c04f4014308b70050c3284014308e50050c23cc01430a230050c1dc40143073705cb400be11ae002f80cd800be0e3a002f832d800be014a002f83b4800be0ebe002f80ce802f2005300110014c2364005308d70014c009400530ea50014c066c005300230014c0ef4005303bb0014c00a4005f04390017c110c005f044d0017c1124005f00df0017c0494015100298008800a611b20029846b800a6004a00298752800a6033600298011800a61016002981de800a6077600298014800be0fce002f801780286106a00a1852c8028601be00a1807080286022e00a1845380286159e00a1818180286114200a181d080286014200bb8054802ee11a600bb8360802ee145e00bb8264802ee0e4200bb84c5802ee1a0e00bb8427802ee116e00bb876e802ee031a00bb80cf802ee11ca0d9e8054c1da4015301410054c02a401770163005dc33640177084b005dc280c1db900a98432802a61d6e00a9805e802a6071e00a98773802a60ebe064e8050c235c0143019b0050c1af40143071d0050c196c014300a50050c1da40143075f0050c067410c5002f80cd800be0e12002f8359800be1952002f8386800be0e16002f832a800be0242002f80c2800be1312002f83b4800be0ebe002f8431800be033a002f85c5800be1712002f8705800be0ef20eca8014c0044005308d90014c235c005300250014c3a940053019b0014c008c005303bd0014c0eec005300bb0014c0484005300290017c2964005f00df0017c0384005f0e6d0017c00bc014300a10054c234c015307210054c197c015305430054c341c015300050054c04d401530b830054c33ac015301570054c04ec1c2500a18090802860ed200a180a080286015200a18425802861dba00a1808480286140600a185f08028619b200a183a8802f2005f01210017c05e4005f014f0017c2194005f0eb70017c02a4005f038f0017c3b9c005f07690372400a60d6600298386800a60a660029832a800a60032002983b4800a60ec200298002800a610c60029806382e0a002300250008c008c00230ea50008c0ef4002307e30008c263c002302a50008c00a4002300110017c28d4005f00410017c1f04005f03030017c2bfc005f02b504e740046004a001184c78004606c2001187528004603360011801180046100e00118401800461016001183ff800461046001181de8004607760011801780046002200a1821c80286088600a18226802861bd200a1822480286089e00a1852c8028601be00a1809280286028200a180b980286117600a1845f80286118600a1846380286119600a184c4802861a4200a184f280286109600a180d082e220023098f0008c0a6c0023029f0008c1cd4002303bd0008c008c002300290008c0a94002303610008c1f8c00230ea50008c066c00230e970008c0eec002300fb0008c0c0c002309cf0008c0e84002302b50008c2b6c00230aff0008c0dcc002300a10008c2964002300df0008c04c4002301270008c053400230a030008c1c8c002305a50008c0044029308af00a4c272c0293076f00a4c052419d5) (ReplayFast.packedGroup 3 0x2f0039c00ec00e700430039c00fc00e705eb0039c14cc00e705970039c22ac00e7010b0039c226c00e709730039c1fdc00e707ed0039c07dc00e709c90039c029c00e706d50039c1d7413f9002f8011800be1d4a002f8384800be0022002f84e9800be11ae002f8385800be023e002f8386800be0ed2002f8654800be0fca002f80cd800be105e002f8416800be100e002f8401800be0ffe002f8017801ce063e00738085801ce165600738299801ce072e007383b0801ce017a007380b1801ce1a96007385d7801ce0296007380a3801ce194208f28017c008c005f06b30017c3a94005f07090017c0044005f09d30017c235c005f070b0017c047c005f070d0017c1da4005f0ca90017c2624005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5384e98014e11b2005380118014e1d4a005383ff8014e102e005381de8014e114e005383fe8014e00a6007383ce801ce01720c3a8017c008c005f0ea50017c1c24005f00110017c274c005f08d70017c1c2c005f011f0017c1c34005f07690017c0ef4005f07ff0017c205c005f0a3f0017c1f94005f019b0017c2754005f06b30017c0614005f) (ReplayFast.packedGroup 0 0x14e00220053812a8014e0fca))))
def a8 : List (Nat × Nat) := [(8,0x7141f80f907983c0120041), (18,0x7c83cc1980c506082c015a0a9), (20,0x1e60f00540240082031), (23,0x38a0fc07c83cc1e00ae0548130082030), (41,0x7141f80f907983c01900af0548104060020), (84,0x1f80f907983c019e0c005702a010007d03081500a004f0268104060020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6787098019e194208f28029c1c6c00a70071032d400d60712003583ff800d6102e003583f2800d6147e0035818f800d600e60035859f800d60f960c1e8019c00bc006703890019c0044006709d30019c236400670ea50019c066c006700230019c27cc00670a0d0019c202c006707ff0019c205c006708230019c0ef4006703bb0019c1c24006708e90019c1c340067070b0019c231c006707690019c01b4006700670019c01c4006708c30019c1a2c00670d7b0019c1acc006706550019c1f2c006706ef0019c1f9400670a3f0019c2db400670c2b0019c2bbc006700730019c1b54006705970019c0e0c006702350019c229c0067075d0019c0244006707430019c00fc006701450019c292c006709ff0019c30ec00670b390019c0354006700d70019c058c006700b90019c0e1c006700790019c267c006705eb0019c00cc010d002f8008800be13a6002f846c800be11ae002f8752800be1d2e002f8405800be1046002f81de800be0776002f8017800d600a60035841a800d614b20035806f800d6114e00358567800d6126600358050800d6006a00a5802180296007e00a5808680296014a0117829f8045e0b4a011783f38045e03ae011781818391a021b05430086c169c021b07e70086c075c021b0303072340296008600a5801f8029601fe00a58089802960ed200a580a08029602e600a4807fc0e2c01ff075f007fc3bcc01ff0e35007fc13e401ff0ddf02af40296007e00a5802180296007600a581bf8029613a600a580cd80296014a00ff807f804360182010d80868045e0fce011780eb8045e0606011784c68045e1c8e011785a68045e113a0e368086c0e3c021b0e310086c36cc021b089d0086c025c0a8900ff80b1803fe033a00ff85c4803fe179200ff85df803fe1d0a00ff85d6803fe074200ff844e803fe072e00ff8718803fe0fce08a08052c0bec014b09d30052c029401ff019d007fc030401ff00a9007fc075c01ff0b7b007fc2c1c01ff01eb059a402a6071e00a9828a802a601260db28052c20bc014b082d0052c2154014b0bbf0052c1454014b03a10052c1f9c014b03030595400d60336003583ff800d6100e00358401800d619760035838d800d60e3a0035847a800d60cb6003584d5800d6022a003583b4800d602e600358683800d60ebe003584fe800d6006a00a582fa80296014a00a9844e802a6169a00a9846a802a6131a00a9804e802a60fc206de8052c00d4014b05f50052c0e3c014b071d0052c1da4014b06bd0052c0294015300990054c30440dbd00a180cd80286014200a98089802a6015200ff8501803fe0e4200ff832e803fe1dba00ff83b4803fe028200ff83af803fe017a00ff80b18212a015301130054c207c0153081b0054c02a401ff00bb007fc234c01ff065f007fc1c9c01ff0d07007fc1d7c01ff0edd007fc03ec01ff09e7007fc219401ff00bd007fc0e3c01ff038d039a403ee02fa00fb80bd803ee11c208ea805dc044c01770769005dc3364017700bd005dc1d4401770bd3005dc042417c100a98089802a6015200bb8469802ee0d8200bb84c5802ee1a0e00bb876e802ee13ce00bb8432802ee071e00bb804c802ee1dce06e48050c066c0143071b0050c1c740143065b0050c26ac014301150050c05cc014307690050c1d7c01430b890050c06740179005380178014e0022005384e98014e11b20053846b8014e1d4a005380cd8014e0046005381dd8014e0e12005386548014e0e1a005383858014e0caa005384c48014e0ed2005383af8014e01420053801d8014e0086005382f58014e0a66005383f38014e131a005385a68014e113a005383598014e00a600bb80ce802ee018200bb81c7802ee013200bb84c181b52014300230050c2834014308e90050c231c014308c30050c00bc014306550050c1d7c01430ea50050c1c24014300110050c274c014308d70050c1c2c0143011f0050c1c34014307690050c32a4014309890050c23640143019b0050c20bc0143082d0050c0eec014300bd0050c058c0143019d0050c014c01430c9b0050c0284017708a7005dc02ec01f70533007dc1f9c01f701d7007dc0c0c01f70e47007dc165c01f70145007dc385401f701090425402ee195200bb86a5802ee014e00bb8035802ee132a00bb844e817aa014f0d4b0053c201c014f08030053c1ffc014f0baf0053c212c014f01350053c04f4014f0ca1047940286023e00a181de80286077600a1806d8028602d200a18420802861c420eca8029c047c00a70e0b0029c2f0400a708550029c1de41d95002f8008800be13a6002f846c800be11ae002f8011800be13e6002f8752800be105e002f8416800be1016002f83ff800be102e002f8411800be077a002f81dd800be0fca002f851f800be00a6002f801780286106a00a1852c8028601be00a1845380286159e00a1817d80286063e00a1808580286126600a1859580286072e00a1805380286014200bb81bf802ee1bfa00bb8583802ee06da00bb8052802ee022600bb8021802ee0a2a00bb829f802ee0a8600bb8285802ee030a09c08052c38c4014b019b0052c1c6c014b06bd0052c1c74014b09ab0052c14ec014b01150052c05cc014b07610052c00f4014b09fd0052c167c014b038f0052c024c014b08a3037b40286033600a1805080296022600a58052802ee11a600bb8360802ee0e4200bb84c5802ee0a8600bb8683802ee0ec200bb876e802ee13ce00bc8053c0e34014f09c50053c39a4014f01e1060c402960ed200a580a080296175200a580b180296035a00a5805e802960ea200a583b08029612ee00a580b9814fa0143019b0050c1c6c0143071d0050c26ac01430ecd0050c0454014301730050c06741711005381de8014e0ffe005380118014e102e005380088014e147e005384e98014e11b2005387528014e04aa005380398014e0ffa00538029802860f3a00a181bf830ea00e702550039c07c400e707e50039c274c00e702fb0039c042c00e70b090039c2c5c00e700b90039c07a4168d) (ReplayFast.packedGroup 3 0xc9c8033c014c00cf01130033c208c00cf02fb0033c202c00cf03890033c392400cf0e4d0033c386c00cf0e290033c274c00cf019b0033c283400cf08cd0033c232400cf08c50033c230400cf00710033c197c00cf08fd0033c329400cf06030033c1da400cf01410033c05cc00cf08f70033c22fc00cf08c30033c231c00cf08cb0033c019c014b015b0052c058c014b01ad0052c25dc014b075b0052c01cc014b098d0052c02e4014b0b4d0052c16d4014b01510052c247c014b064f0052c0284014b029104934028603ae00a1811580286162e00a185228028606da0d3e8039c1f3c00e707d10039c2ba400e70c2b0039c0db400e70b7505224019e0282006784038019e1006006783ff8019e1c4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f70039c1c8400e707690039c066c00e709d30039c197400e7075f0039c02fc00e7038f0039c392400e70e4d0039c38a400e703890039c392c00e700a50039c1f4400e70073005cc30ac01730739052240296140600a584c480296119600a5846380296118600a58390802960ed200a584e980296033600a5805c802960bf200a5848f80296124e) (ReplayFast.packedGroup 1 0x39c18fc00e708230039c280c00e709890039c232c00e708c70039c230c00e708bf0039c22ec00e7))))
def a9 : List (Nat × Nat) := [(23,0x7141f80f907983c0082030), (25,0x7141f80f907983c0098041), (26,0xfc07c83cc1e00e006783301920c50548244082031), (41,0x3cc1e00e00540180082031), (51,0x1f80f907983c01d80e0067832415009104701c40a804f0268104062020), (57,0x28011c07e03e41e60f0076038019e0a8050826012207002e0104062020), (80,0x2d303401920b0050826412208e04001840bc05002680f0040014), (83,0xd5e16007982000fa06102f0140040019), (84,0x7982b813004101f8078038018), (93,0x7e033c18008003e81c40c204f0268104060020), (125,0x1d58e2e0ea07301c40de04f), (127,0xf3070032415004101c8084038018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3580e0800d60a760035801a800f6007a0117812d8045e1342059e8052c00bc014b00110052c0114014b08350052c229c014b0d490052c02e4014b0ea50052c008c014b00330052c2364014b02f90052c0c6c014b00670052c0704014b08230052c36f4014b03bd0052c0eec014b00df0052c2964014b08d70052c0294022f006b008bc044c022f00d7008bc234c022f0543008bc1c94022f0d07008bc0434022f0163008bc2194022f00bd008bc0e3c022f009d008bc0e34022f0735008bc3b9c0dc9010d8425804361a9e010d809d833aa01af0769006bc050401af00bd006bc058c109500b983af802e60ec204f88052c0704014b03a90052c1ffc014b08070052c200c014b0cbb0052c202c014b08230052c1c74014b08f50052c14ec014b0d070052c2354014b00350052c110c014b0ecd0052c3414014b09df0052c0ca4014b01f10052c096c014b0ab90052c0334014b01bb0052c2844014b0cd70052c1bdc014b07eb0052c2224014b0da10052c34d4014b03790052c17d4014b0c45036f4019e064e006781af8019e161e0067861b82842008b00330022c2364008b00110022c008c008b0ea50022c1ffc008b08170022c0ef4008b07090022c019c008b037f0022c0114014b003b0052c010c014b04390052c17ac014b05330052c0bf4014b01ef0052c3524014b0b6b03fe4019e0022006780198019e0046006787528019e0e12006780398019e005e0067832a8019e0ebe006783868019e0392006783b48019e19520067846c8019e11ae006781d48019e100e006784018019e0ffe0067805e8019e02c6006780d58019e03760067803380296087200a5817e80296014a00b98453802e6063600b986a4802e60a6600b98053802e6020a00b98081802e6017200d783f08035e0daa00d7806b804360652010d812d804361572010d867180436074a010d8387804361d2a010d862e80436151a010d86a8804360346010d8650823ca01af0a0d006bc23a401af08c7006bc230c01af0655006bc1d7c01af06b3006bc37bc01af00990536402e6006600b9846b802e611b200b98011802e61d4a00b98384802e60e1a00b980e4802e6195200b98017802e60caa00b983af802e60ed200b9805e802e602c600b98008802e600e600b98052802e6114e00b986a4802e60a6600b98053802e6020600b98082802e6104600b98405802e600ce00b9821c802e6159e00b98499802e605fa00b980dd802e6100e00b98401802e60ffe00b981de802e6077600b9848b802e6183a00b981cb802e6056600b981af802e6146200b985d5802e60e1e00b982cb802e60eda00b9809e802e619ae00b98650802e611e600b9805c8035e04b600d784d08035e03d20b16805cc1bbc017307ed005cc02f4017300cd005cc2834017308e9005cc231c017308c3005cc22fc017308bb005cc18bc01730833005cc20c401730823005cc1acc01730e65005cc2a2c01730aa9005cc0e1c0173020d013840296195200a584c4802961a0e00a5808c80296179a00a585d7802960a6600a583f3827aa00e708d90039c235c00e708310039c20bc00e7039d0039c01ac00e703270039c0d7c1649006783868019e1952006784188019e105e006784118019e1b7a006780908019e064e006781af8019e164a0067805a8019e073a006783f38019e014e05328019c00bc006700110019c008c00670ea50019c20cc0067082d0019c1ffc006708170019c0ef4006709d30019c1f8c006703670019c378c006709170019c300c00670eeb0019c0e5c006708a70019c1ff4006703a10019c20d400670d6b0019c1c240067070d0019c10e4006706550019c1fc4006707f30019c04b4006701c90019c0114006700090019c1d7c0067068b0019c165c0067073f0019c051400670ba30019c057c1751002f8008800be1d4a002f8405800be1046002f81de800be1802002f83f2800be11b2002f848b800be005e0033841a800ce114e00338567800ce05f2003386a4800ce0566003380198019e06fe006780208019e04ca0067849982c22006700230019c00bc006708350019c229c006707e50019c0044006709170019c0ef4006702b30019c2d9400670a110019c39a400670d490019c3004006708d90019c0be4006703bb0019c037c00670a590019c208c00670d030019c0d7c00670dbd0019c0e5c006703b90019c235c006703850019c3a94006700330033c099400cf09370033c0ca400cf00350033c044c00cf006b0033c2ebc00cf01630033c219400cf00bd0033c1d841ce1003580c3800d60ec2053a8019c113c006704430019c1134006703e10019c044c006707610697400be0022002f8600800be1046002f8681800be06be002f86de800be0772002f846c800be11ae002f818e800be0fca002f8011800be1d4a002f8405800be0ffe002f840b800be077a002f8384800be0e1a002f821c800be00d6002f83b4800be05fa002f851f800be04ca002f85a0800be167e002f81c1800be0f96002f83e6800be1422002f83fe800be1266002f849b800be1a92002f858b800be1612002f81d3800be0652002f8299800be06da002f80f4800be06fe002f8359800be1cca002f853f800be0b2e002f80828271a002300230008c3a940023080b0008c208c002303bd0008c0eec002309f30008c0044005f09d30017c235c005f08d90017c00bc006703890019c00cc006b0835001ac037c006b08a7001ac2b3c006b02fb001ac24cc006b00350033c392400cf0e4d0033c386c00cf037f0033c014c00cf01130033c208c00cf02fb0033c202c00cf03890033c392400cf0e4d0033c386c00cf09d30033c066c00cf00670039c280c00e7063f0039c1c8400e7065d0039c262400e70edd0039c1da400e701410039c1d7c00e708cb0039c212c00e708c70039c056c00e701630039c230c00e700bf0039c22fc00e7038f0039c22ec00e708f70039c01cc014b01d70052c0c0c014b02250052c0284014b0b170052c17e4014b03730052c292c014b091f0052c312c1939) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x533001ac225c006b0edf001ac02b4006b0add001ac1acc006b038f001ac38e41d2900338017800ce002200338011800ce13a6003381b3800ce180200338601800ce114e0033841a800ce0caa00338037810e2005f00110017c008c005f0ea50017c2834005f08cd0017c2324005f08c50017c202c005f08230017c0ef4005f03bb0017c00bc00670033001ac235c006b08d9001ac0114006b0835001ac2964006b00df001ac229c006b0acf001ac0be4006b031b001ac3524006b0067001ac02e4006b00a5001ac0dfc006b0041001ac38c4006b0933001ac0df4006b0035001ec00fc007b0043001ec1354007b0a1f001ec269c007b08bb001ec096c007b0901001ec02a4145500358020800d606fe) (ReplayFast.packedGroup 2 0x4581c48011614220045834580116126e0045803080116065206b2801ac0e24006b07ff001ac205c006b07fd001ac1e7c006b079b001ac1e74006b00350022c1f9c008b003d0022c1954008b006f0022c018c008b04390022c1acc008b02fd0022c07c4162d003d818e82cfa006b08a7001ac1c24006b))))
def a10 : List (Nat × Nat) := [(8,0x38a0fc07c83cc1e0041), (23,0x38a0fc07c83cc082030), (25,0x38a0fc07c83cc182041), (26,0xf907983c41c00cf066032018a0c0040017809e04c02080f0062020), (30,0x3e41e20b805802a4148088), (34,0x3f01f20f3078834019e0cc0560130082031), (51,0xff07e03e41e60f1074034019e0cc), (57,0x7141f20f307883000c205f), (92,0xf30540260082039), (107,0x30010007d03081780a004d02080e0060020), (134,0x38105801e608003f81840bc0540280134040019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb000dc0364003700dd000dc0e4c00370ea5000dc00440037001f000dc2364003708d7000dc3a5c003707ff000dc201c00370803000dc32ec00370831000dc20bc0037082d000dc18ec003704c1000dc1c6c003708f5000dc26ac0037011b000dc341c00370023000dc0ee4003701c3000dc2cb400370b2f000dc2a1c00370c05000dc235400370397000dc0e840037038d000dc1fe4003707fb000dc1bdc00370adf000dc1a540037059f000dc0e3c0037003b000dc22740037032f000dc0a44003705f5000dc2b44003706df000dc0e740037075d000dc030c003700cd000dc03dc00370c61000dc26dc00370017000dc041c0037001b0022c2edc008b090505d9400ee071e003b82cf800ee0d2a003b837b800ee0236003b8260800ee0c76003b81d5800ee0d7a003b8662800ee007600458061801160e9e004583ae801160dbe0045814980116129e05f4801dc0144007700d3001dc03dc00770d0d001dc2e1400770731001dc39b400770107001dc241400770bb305db4008e0e360023808d8008e1356002383f28008e006a0023838f8008e0046003b8682800ee02ca003b84bd800ee151e003b8361801da006b082f001ac20b4006b035d001ac2cbc006b0adf001ac0e84006b038f001ac2e2c006b019d0432400ce0fca003381c2800ce114e003381de800ce1d4a00338008800ce003e0033846b800ce1d2e0033844b800ce183a00338450800ce0772003381ae800ce074200338011800ce00d600338012800ce10ca00338017800ce1d32003385e6800ce034200338748800ce1b5e07228017c2194005f038f0017c235c005f006b0017c20cc005f082f0017c39c4005f0e810017c1d84005f0bcd0017c04e4005f0aad0017c09a4005f00bd0017c0564005f03750017c1d5416f9002580b180096033a002585e6800961d22053e8011c1c6c00470e910011c0674004708650011c1b0c00ed001f84188007e15ae001f83fa8007e06ca001f84cb8007e0612001f84c88007e131e001f812e8009200230ea50008c202c002308230008c008c00230011000fc00bc003f0389000fc00cc003f08d9000fc007c006b0835001ac229c006b0acf001ac0be4006b0d49001ac00d40077037f001dc010400770933001dc2c2400770e1b001dc076400770085001dc284400770329049b400d61d4a00358011800d6002200358019800d611b20035800f800d6106a00358453800d605f20035818d800d600ce003580e0800d61a9200358567800d6077a003581dd800d601be0035852c800d611ae00358017800d6071200358405800d610460035801a800ee0226003b8039800ee00760045849980116008a0063805c8018e014a006380818018e11a60063832f8018e0a86006383928018e1a0e00638031801be00d2006f8086801be0d82006f834c801be02c6006f850d801be017e006f80378045e071a011783b18045e138a0117839a8045e0dfa01178122826ea020707690081c0504020700bf0081c058c109500a5802280296006600a5846c80296104600a5840580296003e00a5841a80296114e00a5856780296002200a5846b8029605f200a5818d802961a9200a580118029600ce00a5875280296038200a581de80296005e00a5852c80296077600a5806f80296006a00a5801d80296126600a581c480296075200a581c78029600ca00a5819480296110600a5855c80296142200a5812080296048e00a5841c8029603a20b168032c0e3c00cb0e810032c1f841305004580198011611b2004584118011610160045800f80116106a0045845380116159e004580088011611ae0045817c801160636004586a480116004600458033801161d4a004580e080116077a004580178011614b2004581dd8011601be0045801a801160076004584998011600e600458089801160712004581c2801160fca004580ec8011600c20045848b8011616120045858b801161cd20045850880116072e004581b68011603d20045849b80116175e004581d3801160652004580b180116037a00458032801160ec2004580228029610c606c08032c39c41ce5004583b080116138e00458431815e200770823001dc36f400770a0d001dc2334007708c9001dc2314007708c1001dc20bc0077080b001dc0ec4007703e1001dc37a40077044f001dc113400770761001dc37e400770769001dc050400770163001dc0564007701ad001dc248400770863001dc2a9c00770427001dc1f840077088b001dc2a940077037504b2400d605f20035818d800d600ce003580e0800d61046003586de800d60712003583ff800d6100e00358401800d6197600358405800d607560035831d800d609820035838e800d611ea0035838f800d60886003583b4800d61a0a003584ef800d612660035801a800ee00c2003b832d800ee00c6003b835e800ee1436003b8037800ee0fc2003b836f800ee1242003b804e800ee0376099c801ac0e24006b0a11001ac0194006b0329049b4007e0066001f846c8007e005e001f81c48007e0022001f80118007e1d4a001f81de8007e0e12001f801a8007e06fe001f800f800ee00760045801f8011600860045821c801160bd6004582cb801160a660045817e80116135e004580f780116134e08a8801ac008c006b0ea5001ac1c24006b070d001ac0724006b0769001ac0044006b0033001ac01cc006b0ca9001ac2364006b08d7001ac00bc006b0389001ac201c006b0803001ac202c006b07ff001ac208c006b03bd001ac00d4008b0acf0022c0be4008b031b0022c3524008b00670022c14cc008b0dbd0022c1c3c008b04390022c24cc008b00450052c0184014b06550052c018c014b06b30052c286c014b03a50052c01bc014b07e10052c1b54014b0e950052c2484014b01630052c06ac014b01bb0052c029c014b0c5d0052c040c014b0d510052c2e6c014b0ca10052c068c11e5006f8030801be1a92006f848b801be0566006f858b801be03c2006f84dc801be0492006f84978252200c307e50030c076416c9) (ReplayFast.packedGroup 3 0x3b8742800ee1d22003b8373800ee1206003b80d0800ee012e003b8425800ee0d96003b81cd800ee0fde003b850e800ee12e2003b81d2800ee064a003b81c3800ee150609dc801ac0464006b07e5001ac031c006b0163001ac0674006b0b87001ac212c006b0397001ac04cc006b00f1001ac03cc006b08a1001ac3a44006b0a03001ac33ac006b013f001ac1694006b07fb001ac2494006b022b001ac0884006b0449001ac17e4006b001705c14008e105e002384168008e06ba0023856f8008e165a002381c78008e072e002384328008e02c60023805a8008e175e002381d38008e1dba0023801a8280a00370853000dc00cc00370377000dc1f9400370385000dc0eec003703bd000dc229c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8988022c0e3c008b069b0022c02741235003b8432800ee071e003b808c800ee141a003b8466800ee1192003b8462800ee017a003b83a6800ee0eba003b848e800ee0c82) (ReplayFast.packedGroup 0 0x6381c68018e0eca006380228018e064a006383e58018e049e006385748018e05a2))))
def a11 : List (Nat × Nat) := [(8,0x1c507e03e41e6041), (13,0x38a0f907983c019a0a90300104060020), (15,0x3f41f20f3078038018a0c1), (17,0x7f83f41f20f3078033c1800b804001840a80500278104060020), (18,0xe2e14107f03cc1e009804001a00c205e0278124060020), (23,0x38a14007f03cc1800b805702000c204902080c0050020), (25,0x38a0f907983c01900a904c0104060020), (26,0x1c5c2820fe07e83e41e60f007002a413208003081780a804f0248114060020), (29,0x7170a003f81fa0f307803341800b805782a4100068030817809e04902080f0060020), (34,0xfe07982e015e0ac054810407e02c), (48,0x1f20f106482b4152091), (49,0x3f81fa0f306683141700af054810407e03d), (50,0xe283f81f20f305702a008203f), (129,0x30010007d03081780a004d02080f8070020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa580b480296030200a5845d8029600e200a5874880296117e00a580d080296175a00a581cd80296014a00b581c6802d60fde00b585ec802d6012e08fa8052c2264014b02d30052c0c94014b0b070052c24a4014b020704a44023606fe008d844b802360082008d826a802361142008d83fd802360612008d80f1802360fa60b508037c206c00df08170037c2bb400df0eeb0037c0d7400df03b90037c0dfc00df08a70037c007c00df03b50037c1c6c00df09ab0037c014c00df065b0037c1c7c00df011b0037c24b400df01950037c01bc011b00630046c38dc011b0e430046c1d9c011b0bd90046c0e3c011b009d0046c30440dbd006383fd8018a00df08a70037c196c00df01690037c1d7c00df08970037c14ec00df09f90037c002c00df06df0037c2e8c00df009d0037c1d4c17b1002f8037800be0082002f80178023606e2008d802183b3a00df037f0037c202c00df08230037c01bc011b07d70046c1fec011b0a350046c38dc011b09330046c285c011b083b0046c077c011b01f5041c401be06fe006f8405801be1046006f8031801be146a006f8499801be142e006f8169801be05a208988031c0c2400c7028b0031c0b4c1131002f8405800be1046002f8020800be0a76002f81b8800be12660ed2800dc214c003708a7000dc31c4003703bd000dc3a9400370011000dc007c003708d9000dc202c00370823000dc006c005f002f0031c0e2400c700290031c392400c700530031c24cc00c702f70031c393400c707f90031c0c9400c701e50031c2ba400c70b050031c2c5c00c707d10031c076c00c709930725400be0022002f8752800be10a6002f840d800be102e002f800d800be15da002f8775800be06ba002f81dc800be0776002f81de800be114e002f806d800be01b2002f800f800be11ae002f874b800be105e002f8416800be005e006380358018e004a006383f38018e1656006381cb8018e170e006380b18018e10ca006381c78018e00ca0063801d8018e017a006381c68018e0ec6006383b28018e0ece00638031801be064a006f844c801be0612006f82c7801be047e09708031c24a400c709490031c1f040ad9003b83af800ee1de6003b86d881982004b08a70012c0464004b081b0012c205c004b0aed0012c3bac004b03b90012c225c004b00b90012c27e4004b08a10012c009400770865001dc02f400770e93001dc3a7400770755001dc3a1400770bcd001dc0564007701a1001dc2f2c1715002580b180096004a003b807882e1a005f071b0017c26ac005f065b0017c046c005f092d0017c1d7c005f019d0017c02f4005f08650017c0e34005f07630017c1d94005f038f0017c01dc005f06f70017c1a54005f023f04b84006e10a6001b84538006e18e2001b81de8006e1d4a001b80088006e003e001b846c8006e11ae001b83f28006e0036002f81c4800be005e003b801d8018e06ba006380358018e011a00638031801be0772006e8031c0e2400c7008d0031c02bc00c702f70031c202c00c708230031c307c00c708510031c075400c700630052c0b44162d008d83fc80236064a008d83e58023615d2008d81688226200df03890037c202c00df08230037c307c00df00af0037c214400df02f70037c019c00df0bcd0037c04e400df01590037c01bc011b00ad0046c0114011b006d0046c36bc0e45006f83b0801be0eaa006f83b2801be0ece006f85bf801be0ada006f81b4801be03c60b168033c14fc00cf006d02854018e00c6006783fc8019e064a08988031c0e2400c707e50031c007c00c7080b0031c208c00c70c1f0031c02bc00c708510031c06dc00c702f70031c04ac00c708a90031c075400c702250031c24e400c70aef0031c0b4c00c707d5044c400ee0712003b83f2800ee1062003b8416800ee1016003b8411800ee183a003b8543800ee0faa003b83fc800ee183e003b8057800ee10a2003b817b800ee0256003b80ea82bba005f02030017c00b4005f01e50017c1fe4005f0325060c4006e0fca001b81dd8006e077a001b84298006e114e001b806c8006e18e2001b87528006e0022001b800f8006e11b2001b846b8006e1062001b84178006e105a001b84058006e1046001b80198006e0036002f808c800be005e003b81dc800ee038a003b80e5800ee165a003b8597800ee150e003b8602800ee1406003b831f800ee098e003b8391800ee072e003b81d0800ee071a003b83fc800ee0ff6003b837d800ee1312003b876e800ee15be003b834b800ee0b4a003b8465800ee071e003b8463800ee1186003b845f800ee1176003b847b800ee116e003b8472800ee00c6003b8061800ee018e003b801d8019e1ade0067817b8112200c70a030031c262400c708cb0031c231c00c708c30031c0e3c00c706fb0031c1d7400c706e30031c0a4c00c702910031c17e400c706bf0031c379c00c7001d0031c00ac00c709b70031c023414ad003b8263800ee1016003b831f800ee1046003b8501800ee1312003b8465800ee118e003b8461800ee117e003b845d800ee11ee003b845b800ee11ca003b81dd800ee077a003b8429800ee114e003b806e800ee18e2003b8063800ee019a003b807b800ee18c2003b86b7800ee11ba003b8511800ee0892003b80f6800ee03be003b8072800ee127e003b85db800ee044a003b8396800ee136e05f88017c0ef4005f0ea50017c0044005f001f0017c235c005f08530017c229c005f001b0017c0464005f00330017c1f94005f03850017c0eec005f00d90017c2364005f0e970017c2834005f08cd0017c2324005f08c50017c202c005f08230017c008c005f006b0017c00d4005f08650017c00bc0077038f001dc018c007700bd001dc00ec00cf074f0033c1d7400cf00f10033c247400cf06410033c2e1c00cf0e850033c1b9c00cf0c9d0033c240c00cf015b0033c068400cf00a30033c025c00cf08fb0033c22ec00cf0b890033c339c00cf07ef0033c228c00cf08890033c0e9400cf05850033c0de400cf08990033c0e6c16ed) (ReplayFast.packedGroup 3 0x6f81dc801be063e006f81c2801be0f96006f859f801be18a6006f8127801be0706006f835e801be00ee006f8736829fa005f08070017c1ffc005f0b1b0017c24bc005f08990017c2524005f07cb04d14006e077a001b87528006e0022001b800f8006e11b2001b846b8006e1d2e001b85068006e119a001b84648006e105e001b84168006e1016001b840d8006e102e001b84118006e0776001b84298006e18e2001b84538006e01b6001b800d800be06fe002f8017801be15da006f8775801be0772006f81ae801be00de008d801f802360086008d808c8023600d6008d8046802960fce00a5803180296165600a5851a802960abe00a582d480296148e00a582d280296072e00a584998029605ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ab0037c397c00df031f0037c2cac00df02b30037c01bc014b03890052c00b4014b07cb059f401be0216006f829d801be0ec2006f8416801be0fca006f8417801be16c6006f81dc801be063e006f8046801be0d2a006f83e5801be00de00a5859f8029604be04428046c1d94011b09850046c06740179006f8416801be0fca006f8417801be16c6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7e50037c006c00df03bd0037c3a9400df00110037c007c00df08d70037c20bc00df082d0037c0eec00df071b0037c1c2400df08350037c296400df00e10037c229c00df) (ReplayFast.packedGroup 0 0xdf))))))
def a12 : List (Nat × Nat) := [(13,0x38a0f907983c019a041), (18,0xe2e0fe07c83cc1e00e0064030015009803081780a804f0228104060020), (23,0x3f41e60f0070033018a0bc05c02a4138098), (29,0x7f03cc1700a804c810407e039), (49,0x3f41e60cd062828013a099), (51,0x3cc1e00ac04c0104062018), (55,0xe283e41e60f00548180082020), (70,0x300100071037013c09a04101c00c005a020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35003fc031c00ff0163003fc067400ff084b003fc01fc014b070b0052c050c014b00fd0052c1694014b07c10052c391c014b0aff0052c1124014b02210052c2e04014b001702fc4013e0046004f84c68013e0772004f80228013e077a004f87528013e0022004f800f8013e11ae004f80378013e00d6004f800d8013e006a004f80128013e159e004f874b8013e141a004f84668013e1192004f84198013e105e004f84058013e1046004f81dd8013e0172004f80528013e10ca004f805e8013e071e004f80328013e071a004f83a98013e0eaa004f83b18013e016a004f80728013e0ca6004f82948013e0dfe004f847d8013e0952004f83148013e0146004f804e8013e117e004f82f08013e193a004f845d8013e1116004f81358013e11ee004f81ba8013e03f6004f81c18013e116e004f86988013e1072004f84728013e072e004f81b58013e1142004f87068013e1c2e004f81d08013e009e0ba28072c08fc12e100b583b3802d60eca00b583b1802d6071a00b584d1802d6125200b584d2802d60ada00b5844c802d6129200b5810982222014b00350052c058c014b019d0052c2ebc014b03970052c1dac014b08a10052c0e84014b007f0052c280c014b070b0052c14fc014b010d0391401fe1d0a0b8a8037c0ef400df0ea50037c004400df001f0037c235c00df001b0037c011400df00350037c009400df00230037c236400df08310037c20bc00df082d0037c201c00df080b0037c1ffc00df08230037c0eec00df0e5f0037c0d7400df0adf0037c1f3c00df038b0037c1f9c00df07e10037c301c00df09910037c2c8400df038f0037c0e9400df039b0037c2c6c00df006f003fc072c00ff0a03003fc18fc00ff04c7003fc280400ff070b003fc14fc00ff06e3003fc262400ff0edd003fc038400ff08cb003fc231c00ff08c3003fc22fc00ff08bb003fc23dc00ff08b7003fc239400ff007f0052c030c014b07630052c1bec014b08a50052c0a34014b0ce70052c326c014b0def0052c0074014b08b10052c01ec13ad007f8465801fe118e007f8461801fe117e007f845d801fe159e007f846c801fe11ae007f8405801fe1046007f81de801fe018e007f8066801fe02c6007f86da801fe1086007f86f4801fe072e007f817d801fe1266007f80f0801fe19f2007f815a801fe162e007f8583801fe04a2007f8111801fe1936007f8673801fe12ba09d68037c219400df0bdf0037c058c00df019d0037c042400df0ba90037c2e2400df076b0037c280c1db90045801280116159e00458011801160036004581de801161d4a0045800880116003e0045846c8011611ae00458417801160e36004583848011600a60045832d8011614b200458037801161cbe00458022801fe0fce053a8037c26ac00df075f0037c045400df071f0037c070c00df008d0037c1a5400df07f90037c01b400df019d0037c219400df038f0037c01dc00df00970037c1bdc00df023f04b8401b61712006d85c5801b602da006d80b3825ea008b071b0022c26ac008b075f0022c1c24008b001f0022c20c4008b082f0022c20b4008b08070022c1ffc008b0e5f0022c0d74008b0adf0022c1f3c008b07e10022c301c008b09910022c2c84008b038f0022c1b7c008b03a50022c0e6c008b0b1b0022c011400db00c30036c1d1400db07630036c1bdc00db08a50036c0a3400db05f50036c1af400db001d0036c008400db00490036c387c00db007f003c4011615be004581c78011613560045808a8011610160045841180116019200458069801160202004580ce801161722004581d08011602ce0045867c8011612f6004581cb801160566004581578011601f2004585ce8011606da00458022801b60886006d8499801b6162e006d8583801b604a2006d8111801b60d7a006d82fa801b6003a0e1e8022c0014008b0cfb0022c3164008b06bd0022c22740be900338432800ce033a083e8012c008c004b001b0012c0ef4004b0ea50012c0044004b001f0012c235c004b0e970012c20cc004b082d0012c206c004b07ff0012c205c004b03bb0012c229c004b07fd0012c2bb4004b08350012c0364004b0eeb0012c1c24004b070b0012c1954004b03b90012c0d74004b00350012c01c4004b0e850012c1d7c004b006b0012c24b4004b00250019c0674006707e70019c35ac0067038d005e4008e0036002381de8008e1d4a002380088008e003e0023846c8008e105e002384168008e1016002384118008e0fca00238011800ce159e00338085800ce063e00338595800ce056600338157800ce0066004581c480116167e004583ea801160f96004580178011613460045860f80116015e0045844c8011610a2004584d080116042e0b168019c20bc0067082d0019c1f94006700230019c0c7c00670b2b0019c0e5c0067006f0019c0ef400670ea50019c00440067001f0019c235c00670e5f0019c01ac00670b630019c0ee40067001b0019c00d400670baf0019c058c006702b30019c042c006703850019c2364006708330019c21940067038f0019c0114006700330036c1f2c00db09490036c314c00db0b3f0036c0dcc00db023b0036c39c400db0e810036c1d8400db0d310036c2ab400db03750134400ce134600328022c20b4008b07e50022c20bc008b0b630022c0ee4008b08650022c0c7c008b03850022c1f54008b038d0022c314c008b0b3f0022c02f4008b023b0022c1d841ce100358089800d6023e070a8019c0e14006708990019c0e6c00670bab0019c058c006708650019c00cc006b00bd001ac1d84006b0e990738400ce071e003383b2800ce134a003380228261a0047006f0011c1f940047001b0011c0ef400470ea50011c00440047001f0011c2364004708d70011c3a5c004707ff0011c205c004703bb0011c229c004707fd0011c20d4004700d90011c046400470a3d0011c1c2c004707ef0011c1fe4004701cb0011c1bbc0047068b0011c01b4004700330011c008c006b070f001ac01ac006b0097001ac00d410c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x765005ac0294016b00e5005ac1bfc016b009d0365402960d3600a5804e819d2014701c50051c072c0e45007f80ce801fe02c6007f801a801fe175e007f8425801fe0ed6007f81cd801fe1132007f81d2801fe00fe00a385018028e0e1600a3829f8028e021a0722803fc3a141711004f80228013e077a004f87528013e0022004f800f8013e11ae004f80378013e00d6004f80128013e0046004f800d8013e1d2e004f81dd8013e131a004f81dc8013e009e007f8181801fe1142007f81d0801fe056a007f803f8028e10ca00a381c78028e00ca00a3801d8028e017a00a381c68028e0ec600a383b38028e016a00a380728028e0b1e00a3837f8028e0f8200a380518029615fe00a581108178200ff) (ReplayFast.packedGroup 2 0x9f00450027c008c009f001b0027c0ef4009f0ea50027c0044009f001f0027c235c009f0e970027c0eec009f006f0027c01ac009f004f003fc1f3c00ff038b003fc1f9c00ff07e1003fc028c00ff007f005ac2194016b00bd005ac0e3c016b0065005ac1d8c016b))))
def a13 : List (Nat × Nat) := [(17,0x7141f20f307802a4082020), (18,0x7141f20f30780320082020), (25,0x30010007103701b009e04d02080f8060020), (26,0x1e60f006601840a204f), (34,0x7141f20f30780180082020), (39,0x7141f20f30780104060020), (54,0xb803cc1c008003881b80c80600280134060029), (81,0x1fc0f307802040c2041), (82,0x3f81e60b6056010407e02c), (114,0x3cc17c0bc05d82bc15a03a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f105bd40096002600258011800960036002581de800961d4a0025800880096003e0025846c800960e120025801680096106a0025803b8229a002700250009c008c0027037f0009c006c002703bd0009c3a94002700110009c007c002708d90009c235c0027080b0009c208c002700130022c1f3c008b07d30022c0e2c008b07e70022c1f84008b07e50022c0104008b0e310022c011400d7003f0035c010c00d700470035c00d400d70e9d0035c151400d705330035c14fc00d704d50035c060400d708350035c229c00d70acf0035c013c00d7050b0035c01c400d701e10035c074400d70b4f0035c082c1071004f83b28013e02ee09fc8022c3a5c008b03bd0022c0eec008b071b0022c1c24008b071f0022c1b7c008b065b0022c3a14008b0a590022c037c008b01150022c070c008b0d050022c0274008b006d0022c06fc008b0e4f0022c2e6c008b0b990022c25ec008b01a30022c069c1449001380128004e0046001381bf8004e0036001381de8004e1d4a001380088004e003e0013846c8004e11ae0013800980116007e004580218011600d60045801780116009e00458022801be0fae006f83fd801be09aa006f818182bfa008b00770022c268c008b004f0022c00d4008b00470022c010c008b08070022c1ffc008b08990022c0e6c008b0b1b0022c01bc008b09490022c24a4008b010b0022c1514008b053f0022c06040089006f81bf801be0f82006f810d801be0082006f8718801be03de006f817d82c1a008b082f0022c20b4008b010b0022c0c7c008b05330022c142c008b0b2b0022c2614008b03970022c06841759002f83ff800be102e002f81de800be114e002f8528800be0ffa002f841a800be0f3e002f82cb800be0ff609488009c0094002700230009c006c002703bd0009c3a94002700110009c007c002708d90009c235c002703b50009c3a5c0027082f0009c20b40027071b0009c1c240027071f0009c3a14002708350009c2964002701c30009c229c00270acf0009c2d8c002700450009c0674002701970009c01dc00270e410009c1d94002701770009c00bc002707ef0009c1fec002706f70009c390c002700970009c004c00df00c10037c1d34173d002f8416800be105e002f85b1800be076a002f803b800be1c82002f838f800be0e12002f838d800be003e002f8017801be00de065a803bc013c00ef037f003bc01c400ef0303003bc228400ef0aff003bc0ac400ef07c1003bc28d400ef0e37003bc07bc00ef0b7b003bc07ac160d007181bf801c6008200718718801c603de0071817d801c61612007180f582c1a00df075f0037c070c00df08330037c20c400df07650037c1cfc00df01770037c2e9400df00c10037c0e1c00df038f0037c025c00df0275037b4013e105e004f84168013e056a004f815982caa005f082d0017c20bc005f0b630017c1c6c005f071f0017c070c005f037f0017c007c005f03b50017c202c005f08230017c042c005f00410017c38c4005f002f0027c14ec009f01ef0027c0bec009f09a10027c1d84009f0dfd0027c0954009f0e410027c01dc009f0765006040116022a0045841780116105a004585c580116130a004580368011607420045834a801160cb600458595801160f96004580858011605660045859f8011604be00408012c008c004b037f0012c006c004b03bd0012c3a94004b00110012c007c004b08d90012c235c004b08310012c20bc004b082d0012c201c004b080b0012c1ffc004b08170012c208c004b035d0012c0094008b07cf0022c1f4c008b07e70022c2644008b0b210022c0104008b0e310022c2c6c008b01ef0022c0c54008b01e10022c2d3c008b0b250022c082c008b02d90022c2dac008b0b070022c1ff4008b01d1041c400960022002581ae8009600460025800d800961d4a0025841980096105e00258416800960ffe0025840b80096077a0025872f80096183a00258453800960ffa002586b580096106a002583fd800960e120025801f8165a0047001b0011c0ef400470ea50011c00440047001f0011c2364004708d70011c202c004708230011c0ec4004703bb0011c008c004b00250022c0e44008b0acf0022c0114009f00350027c013c00df03890037c00a400df0e290037c392400df03710037c0bec00df09330037c393400df09810037c1fe400df006f0038c01ac00e300a30038c028400e300b50038c058c00e3019d0038c06ec00e3007f0038c2ebc00e3084b0038c1f8400e30ea10038c1dac00e301350038c0e6c00e308990038c0e9400e30071005fc280c017f070b005fc04340e4500718035801c61d2e007181d5801c600e200bf8742802fe0caa00bf823c802fe142600bf8330802fe0c9e00bf85c7802fe027600bf804e802fe1c9e00bf848382ee201430a0d0050c2334014308c90050c2314014308c10050c208c0143074b0050c1d3c0143075f0050c02e4014306550050c23f4014306030050c23dc014100b58724802d61c9a00b58714802d6005200b581c4802d6016a00bf8391802fe01ee00bf805f803e6071e00f9804b803e601ca06fa807bc202c01ef0823007bc1d8c01ef0767007bc1bec01ef05a5007bc222401ef01e1007bc084401ef0b17007bc0744107100b581c4802d600e200b58330802d6016a00f784ff803de071e00f7804b803de01ca0652805ac202c016b0823005ac1d8c016b0767005ac194c016b055f005ac2224016b01e1005ac0844016b0b17005ac07441071007f83fc801fe05f6007f840f801fe100e007f80b1801fe033a007f85d7801fe1096007f81cb801fe0736007f8450801fe1132007f81d0801fe056a007f8156801fe074a007f858b801fe03d2007f8526801fe1372007f84a4801fe125e007f8112801fe1262007f8177801fe074e007f85c7801fe0e16007f80a18169200df02fb0037c0dc400df08230037c202c00df09330037c260400df082f0037c397c00df089d0037c1f9c00df0b470037c078400df09bb0037c2c5c00df02410037c07441071) (ReplayFast.packedGroup 3 0x386828000e1a020003804b8000e019a000380678000e18c2000385d18000e06d2000380048000e0006001f82218007e1446001f84998007e16de001f85838007e1b96001f858b8007e044a001f819a82ad20037075f000dc20c40037082f000dc0c9c00370adf000dc2c940037038f000dc0e7400370315000dc0b84003700c3000dc17d4003700c7000dc0334003701b5000dc26dc0037015d000dc00740d79001387528004e0046001380098006e0036001f83f28007e1d42001f80218014a00370013000dc0e2400370023000dc0dfc0037001b000fc0ef4003f0ea5000fc0044003f001f0012c2364004b00250016c00fc005b00430016c00bc005b00770016c019c005b0c1f0016c02bc005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3861a8000e0742000387528000e183a000385328000e1a06000384188000e1016000384118000e0c76000383848000e0cb60003834a8000e18e2000384f78000e0642000385438000e180a000383af8000e00d2000383b28000e0e7e0003846b8000e11b2000385698000e0ff60003837b8000e05ea000381688000e0b3e0003800d8000e0e3e) (ReplayFast.packedGroup 1 0x381dd8000e077a000384168000e0022000380098000e06c6000384178000e16c6000384538000e01b20003806e8000e106a))))
def a14 : List (Nat × Nat) := [(1,0x7141f20f305c0180082020), (9,0x1c507c83cc1e0041), (23,0x7141fa0f3066032017001c), (39,0x780300100071037014009a04101f00e006002d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f85908007e11ae001f846c8007e074a001f858d8007e06f6001f800f8008e0046002581bf800960082002587188009605fa002581be8009603de002585b5800960ffa0025818d80096134e0025867c8009606660025812d800960566002581558009617f2002585838009603ba00258488800961072002581778009617760025818a80096043e002584c380096004a002d8021800b60a8a002d827c800b60a16002d8290800b60a2a002d86d9800b603160cce8012c196c004b06950012c1b7c004b06bd0012c1c7c004b06f70012c062c199d001f80018007e0fc6001f846c8007e0026001f80088007e06c6001f85328007e1a06001f81c48007e010a001f800f8009606520025841a80096114e0025817c8009606360b028011c20b4004700110011c004c004703630011c20c4004700030011c1f3c00470b210011c0e6c00470c070011c0e94004707e30011c2364004708d70011c0ef400470a870011c1f840047038b0011c299400470d030011c008c004b00730012c0094005b002d001dc229c007702f9001dc0c6c00770cf9001dc0e5c0077003b001fc044c007f0843001fc058c007f0161001fc00fc008b00650022c0294008b03290022c1d94008b0b030022c3404008b025b0022c1984008b0dd70227400fe17be003f8061800fe038a003f83b281a6a0077068b001dc1c3c00770765001dc071400770d01001dc058c1755002d846b800b6106a002d808c800b60e1e002d874a800b6038a0bde8012c004c004b00030012c1f8c004b00230012c01cc004b082d0012c0044004b03630012c20c4004b07cf0012c2c84004b039b0012c2364004b08d70012c0ef4004b0a870012c301c004b07e10012c1f9c004b038b0012c2994004b0ea50012c20bc004b03270012c2b7c004b0b250012c0e3c004b03150012c0b5c004b02e10012c0094005b031b0016c33e4005b03970016c00b400770113001dc210c00770163001dc0564007700c3001dc1d5400770765001dc142c007705c5001dc318c0ce9002d8299800b60daa002d8345800b60bd6002d83b2800b60186002d8066800b602c6002d84eb800b6020a08428012c1ffc004b08170012c0ef4004b08a70012c3bac004b07fd0012c20d4004b03370012c1e6c004b079d0012c14cc004b06d50012c17ac004b0b170012c04e4004b0d17021c4008e0ffe002381de8008e105a002380088008e0026002381b18008e1062002380018008e0f9e002385438008e1d4a002384038008e16420023858d8008e180e002381d28008e0fc60023846c8008e11ae002383f08008e0fce002381c58008e14ca002386818008e1016002384118008e0776002383848008e0cb60023834a8008e0dbe0023829d8008e106a0023806f8008e01c2002383b28008e0e7e002384538008e159e0023817c8008e06360023867c8008e056600238011800960e3e00258682800961a02002580668009601a2002585cf800961ac6002581b68009608860025849980096160e0025858b8009604460025812d800960bea0025835e80096003a09d68011c2834004708cd0011c2324004708c50011c2304004708bd0011c20c40047082f0011c0c9c00470adf0011c2c9400470b030011c0e3c0047039d0011c0c54004700c30011c17d4004700cd0011c275c0047001d0011c278c0047025b035e4000e0026000380088000e06c6000386818000e1d4a000384178000e105a000385b18000e114e0003841a8000e003e000380018008e00460025801780096007e07088011c0044004700130011c0d8c00470d030011c20b40047082f0011c2d8c004708a70011c20d40047001f0011c000c0047037f0011c245c004703970011c30d4004703a10011c3a9400470c1d0011c2994004708310011c207c004708030011c202c0047081b0011c208c004703bd0011c31c4004709ef0011c0c8400470c050011c018c004708d70011c236400470ad30011c28d400470e370011c0bd40047039b0011c0b44004702c30011c0dc4004709330011c2dbc00470b070011c30ec00470e2b0011c2fc4004703690011c0734004703350011c20e4004708850011c0bbc00470b3b0011c0e74004703150011c0874004700650011c260c00470ef30011c008c004b003f0012c011c004b01190012c2eb4004b015f07434008e0cb60023834a8008e0dee0023838f8008e14b606de800fc2994003f0389000fc0214003f001b000fc1a2c003f0069032a4006e13de001b81908006e11b2001b817a831d200070003000dc20b400370011000dc004c00370363000dc20bc00370b63000dc229c00370835000dc245c00370397000dc30d400370a65000dc0ef400370d03000dc24a400370ea5000dc283400370831000dc207c00370807000dc1ffc00370817000dc006c003f0a51000fc1ff4003f002f000fc23a4003f068b000fc1954003f0949000fc1e2c003f078d000fc0dec003f0767000fc231c003f073f000fc1d7c003f07f5000fc1fbc003f0ad9000fc2c6c003f08c3000fc327c003f08d7000fc2364003f0ad3000fc0e94003f0337000fc0cc4003f0cbd000fc007c0047070f0011c071400470d010011c058c1231001f84188007e105e001f840d8007e15be001f85928007e0522001f81708007e17ea0b12800dc000c0037082d000dc004400370013000dc0d8c0037082f000dc2d8c003708a7000dc245c00370397000dc3a9400370c1d000dc299400370d03000dc20cc00370831000dc0ef4003709ef000dc0c8400370a87000dc3014003708d7000dc236400370073000dc2b4c0037038d000dc1fec00370119000dc0e6c00370843000dc056c00370163000dc057c0037001b000fc007c004701c50011c19840047069b0011c1bfc0047075f0011c1cfc004700c30011c311c0047038f0011c0244004703830011c09ac0dcd001f805e8007e00760864800dc20c40037082f000dc0c9c00370adf000dc2c940037038f000dc0c54003700c3000dc1d3c0037075f000dc16d40037055f000dc30f40ca5) (ReplayFast.packedGroup 3 0x110012c21ec004b00130012c007c004b07910012c2014004b08090012c008c004b08190012c0ce4004b086d0012c09f417cd002384128008e110a0023841580bb2003f030d000fc0bcc003f03b7000fc2a4c15290013843d8004e061a001381798004e164a0013857d8004e06720013819d8004e0532001384128004e152a0013815c8004e0f220013844280bb2002303bd0008c2aac002307e30008c1e6400230a950008c08c400230a7b06494000e077a000384118000e102e000383ff8000e1036000384058000e100e0003840f8000e105a000384188000e1d4a000380088000e0026000381b18000e1a06000385328000e0006001f83e78007e0fce001f83f08007e0fc6001f86038007e150e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25846180096117e0025845d8009609860025846d8009611a200258257800960f22002583cc8009607420025818c800961caa0025842080096171a0025841280096110a002580978009602fe0025815c800961576002582488009603e202e88008c0ef4002303bb0008c0efc002302a90008c21a4002308530008c000c002302f30008c0c340023) (ReplayFast.packedGroup 0 0x9618ee0025846580096118e))))
def a15 : List (Nat × Nat) := [(1,0xe283e41e6041), (8,0xe284001fe0fc07c838419e0cd06082a40c0041), (9,0x4001fe0fa07c83c81c80e106783341900c1051018009c041), (13,0xe284001fa0f307883341600af), (15,0x2000ff07c83c81c80e106a033c19a0c105102480c0041), (17,0xfb07903b81cc0e406f03581a00cf064028810c04e), (18,0xe0617007c83c81dc0e907203801ac0d006783341900a904982000e206c032018009c030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a90041c0efc010700110041c01940107006b0041c0bdc010702cb0041c0afc010702c90041c0b340107006f0041c01dc010703b30041c0e54010707e30041c31c4010700a10041c20340107033b0041c2bf40107038f0041c0a64010702870041c09f4010702890041c0a0c01070a630041c2f9c010708210041c025c0107007f0041c1064010706670041c183401070dcf0041c1a0c010706710041c19ec010705c10041c15a4010700dd0041c1d0c0107002b0041c3964010700890041401fe013a007e804bc282c012f0a71004bc243c012f0b2d004bc1ecc012f080f0171401fe14c6007f86e4801fe119a007f8464801fe118a007f803f8025e0dc20097836e8025e196e009783638025e012e00b580ba802d612de00b58538802d6108200b581d082cba00ff075d003fc031400ff00c7003fc067400ff00b5003fc1aa400ff06e9003fc1bd400ff06f9003fc10ac00ff05dd003fc244c00ff0015003fc03d400fd00b585ed802d6014600b5839e802d61b9600b58211802d60d5a00b586d4817320147005105ed40286000600a184298028610d200a181de80286077600a1815480286077e00a180088028600ca00a180358028605ee00a1816580286057e00a1816480286059a00a180378028600ee00a181d980286076e00a181a58028614c600a180508028e12d600a3866a8028e0f8a00a383e38028e0c1e00a3866d8028e0c4e00a3830e8028e17b600a380288028e0c2a00a3812982c42014300110050c000c014308530050c21a4014303bd0050c0eec014302a90050c0efc014300650050c01ac014302f70050c0b2c014302bf0050c0b24014302cd0050c01bc014300770050c0d2c01430a630050c2054014303470050c0ecc014303950050c1f8c0143038f0050c0a5c014302990050c0a1c014302890050c0a0c014303530050c282c014300a10051c20940147060f0051c185401470cdb0051c189c0147061d0051c014417b500a1853180286063200a18597802860fb600a184a280286182a00a185048028606d200a181b780286014200a3820c8028e0ce200a3833d8028e0b8200a382b48028e170600a380158028e01120c788050c298c0143007f0050c025c0143075d0050c0314013b009d0050c071c014306bb0050c1bd40143059d0050c17cc014304410050c014414c1009d871d802760bee009d8222802760df2009d82d08027600a20a60804bc3724012f08cd004bc2324012f08c5004bc32dc012f0aa7004bc1754012f06c7004bc1604012f00510530401fe018e007f8068801fe0356007f8565801fe0882007f8211801fe088a007f8215801fe038e094c803bc1f8c00ef0b25003bc2bec00ef0339003bc0cec00ef0297003bc0a6400ef0287003bc09f400ef0289003bc01cc00ef0b27003bc203400ef0791003bc2b1400ef08850171401ce00e20073859b801ce104a007383cb801ce19260073814582fa200e307b705f9401be077a006f81dd801be077e006f81db801be0fc6006f8154801be10a6006f8001801be10ea006f8189801be0622006f818a801be0f7a006f83df801be0986006f823b801be098a006f825f801be18ee006f8257801be0912006f81e3801be1976006f8238801be11b6006f83b4801be038e006f8465801be197e006f847a801be118e006f8461801be00da006f85ea801be193a006f8141801be067a02688036c034400db019d0036c06ac0075006b81dd801ae0006006b8429801ae10d2006b8008801ae00ca006b81de801ae077e006b8154801ae18e2006b8012801ae0086006b8034801ae0f32006b83c8801ae100a006b8404801ae0046006b840c801ae0672006b85f3801ae04fa0afc8034c010c00d307e30034c00b400d308010034c0cec00d30afd0034c0a6400d302870034c09f400d30be70034c208400d308290034c20ac00d302e70034c0bb400d30cfd0034c24cc00d3080f0034c20e400d30cff0034c2cb400d307b30034c2cc400d307dd0034c2d3c1229002d8406800b6068e002d8409800b61022002d801f800b615c2002d8173800b6103a002d849983762004b03bb0012c000c004b08530012c21a4004b00110012c0194004b03bd0012c0efc004b07e30012c0aa4004b08750012c0c4c004b03110012c0c54004b002d0012c1ef4004b07bf0012c1314004b04bf0012c31dc004b04710012c1224004b0cbb0012c0ecc004b03550012c0d44004b07690012c05d4004b01c70012c232c004b0cbf0012c23d4004b08c70012c230c004b00250034c2f5400d30269064e4019e013e0067804a83552004b019d0012c06ac004b00250033c2ed400cf03ad059740196074e006581978019610f600658648801960c7a00658307801960c720065830a8019619b6006583168019611ea006583b48019602ea006584b0801961196006584638019611860065802280196008e0065830e801960eba0065806280196033a006585c48019601da0b8c8023c0a0c19a9004581c78011601320045866a8327200870b250021c0ce40087033b0021c00fc0087080d0021c1e64008707910021c2094008708850021c0ae405d9003f84af800fe056e003f867e82212005b00110016c0ef4005b03bb0016c0efc005b03b70016c1f8c005b02a90016c21a4005b08530016c000c005b08750016c0c4c005b03110016c0bc4005b03150016c1eec005b07bd0016c130c005b04770016c1314005b04bf0016c31dc005b04710016c12bc005b04890016c32ec005b0c390016c236c005b07690016c05d4005b01c70016c232c005b0cbf0016c23d4005b049b0016c231c005b075d0016c2f54005b009b0016c230c005b00c90016c0344005b00d50016c0674005b01ab0016c22fc005b08bb0016c0094005b002d001fc0ddc007f003b001fc2aec007f0ac1041d400ee038e003b80ba800ee0ed2003b8097800ee1b3a003b8489800ee14ee003b83be800ee12fa09748016c126c005b04af0016c116c005b0b1f0016c0084005b0b290016c2f0c005b03af0016c1d1c00e9) (ReplayFast.packedGroup 3 0x910037c1d7400df006d006240096002200258012801be05ee006e8035c0eec00d700030035c214c00d708690035c004400d700650035c0ef400d703bf0035c0edc00d702a90035c01ac010702f70041c0b2c010702bf0041c0b24010702cd0041c01bc010700770041c020c014307990050c2014014308090050c130c014304770050c1314014304bf0050c31dc014304af0050c1224014303c70050c32ec014308db0050c1da4014301c70050c32fc014308f50050c01b40143009d0050c2bf40143033d0050c0ce40143049b0050c20940143075d0050c0d24014300c50050c02440949009d81c7802760506009d8062802760eba049a8041c000c010708530041c21a4010703bd0041c0eec0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8384348020e0006008380378020e1012008384b58020e0f8a008383e38020e19b6008383138020e0c3a008385038020e014606148037c0ef400df03bb0037c0aa400df08530037c203400df0cbb0037c130c00df04770037c131400df04bf0037c31dc00df04af0037c0f1c00df04a50037c126c00df08f50037c236c00df01c70037c32fc00df) (ReplayFast.packedGroup 0 0x20e077a008381dd8020e077e008381db8020e0552))))
def a16 : List (Nat × Nat) := [(18,0xe284001fe0fc07c83c01be0cf06683041580a90300104060020), (22,0x1fe0fc07d83c81e00ee07203781ac0d4068033c19a0c8056024810804e), (29,0x1d58e0617c0b804b01e007e03e81c80e2064027012408a04101800b4044011), (31,0x3fc1dc0e606f036c1ac0d0067833419004e), (33,0x2000ff07d03e41e40ee07203781a80d0067833419004e), (34,0x18d01fe0f9051810407e02f), (35,0xff07c830416e0a3), (50,0xff07e03e41e40f007783901c00cf06403041580600228104060020), (51,0x65c07c82f812c04101f80d805001f), (52,0x2000ff07e03e41e40f007703901c00de06a034019e0cd06403041780ac049021009c041), (53,0xe284001fe0fc07c83c019e0cd06082f01580a90300104060020), (54,0x75638185041e007e03e81c80e2064027012408a04101800b4044011), (55,0x7141f80f207803801b40d606682e816c09003f018009c04101e00c005a020), (56,0xba05702b015609b), (57,0xfa07c83c81dc0ec07303901b80ca05e02e81700b005702b01520a004f026c12008c), (59,0x2000ff07d03e41e40ee07603901bc0dc06a033c1940c806082f01580a9048023009c041), (63,0x10007e03e41ec0f007003701900ba05c02d815c0ac051028013c09c049024011807a030014008a04101f00c005a020), (65,0x7141fe0fc07c83c01dc0e006b033c19a0c105f02e816c0b004801e80c004101e00c005a020), (75,0x2000f907b03b81bc0dc06d035c19e0ca05e02e81700a004f027411804e), (78,0xa003fc1c00c105f824c10006002080f0060020), (81,0x2e810007a02080f007603701800bc05a020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15806180056104a001581a380056164a0015859380056074e0015800a803860d2200e18346803860ed200e180e380382002b0765000ac0384002b0015007bc2d4401ef0373007bc03d401ef01c7007bc1c0401ef06b5007bc14d401ef05ed007bc1b5c01ef043b007bc001c1c0900f5836d803d60d7200f5829c803d6087e00f582f8803d60e0600f5800383812002b0765000ac037c002b00ed000ac071c002b06b5000ac1664002b06f1000ac17b4002b043b000ac005412c500ed836d803b60a7200ed82cd803b6087e00ed82f8803b60e0600ed8379803b6004200ed80038371a01c300df0070c031401c300c90070c067401c300e10076c29c401db0b510076c2cbc01db03730076c0e8401db0b8b0076c1c0401db05350076c348c087500e185f4803860f1e00e1858080386010600e181d080386171600e182cc803860a6a00e182f68038618be06d6806fc1d7401bf0761028e4030e063200c386d18030e0fb60b2e8060c0a0c018302890060c09f4018302870060c0a64018302970060c0e3c018300250060c1f8c018303bd0060c0eec018302a90060c214c018300030060c0e740183030b0060c2a5c0183035b0060c0d54018303590060c1e44018307950060c32040183086f0060c297c0183090d0060c2fcc018300650060c03040187046b0061c11fc018704610061c120c018704550061c27d408f900c184298030601aa00c1863f803060f3200c186388030610d200c1800180306077a00c180608030e05fe00c385828030e16e200c385848030e06da00c381688030e058e00c381b48030e199200c3859b8030e072e00c384128030e073e00c3818c8030e167a00c381c18030e018600df80e38037e094e00df824e8037e1b1a00df82398037e137a0464806ac127c01ab04ab006ac11a401ab04b3006ac117c01ab09f5023a4030e0eca00c380628030e019200c380688030e01a600c380ce8030e035600c3806a8030e018600df82538037e1a1a0492806ac125c01ab0d0d02554030e02ea00c380378030e173e00c385858030e0eae00c383c38030e16fe00c3863d8030e1a1a04568060c31fc018307910060c2c04018300830060c0e84018303190060c2fb401830aef0060c1f6c01830b2d0060c0e5c018300b50060c03040187049d0061c071c093d00c180608030e038e00c381e58030e1b1a00c382588030e1a2e04728060c0f44018304b30060c117c01830d17023a402d60eca00b58062802d6018e00b580ce802d600fe00b58050802d6079600b586c6802d6096200b587358124a0143017505df4020e167e008383ed82cba00ff03d1003fc125c00ff04b3003fc39ac08bd006f80ba801be177e006f85da801be0742006f81d682cba00cb04630032c11bc00cb04590032c126400cb04a30032c27d40959002581db80096077a002581dd800960552002586388009610d200258429800960006002581df80096004a006580418019600ca006f803f801be0142006f83b2801be016a006f857e801be15f6006f819e801be0672006f819d801be0182006f83cc801be0f22006f8404801be104a006f8011801be0692006f817b801ba018300a10060c0edc0183096b0060c00b40183063d0060c17fc018306390060c336c0183062d0060c0e54018302f70060c1d7c0183073f0060c05a4018309130060c101401830195072d402d60eca00b583f1802d6077a00b581dd802d6055200b58434802d610a600b58001802d610ea00b58189802d6062200b5818a802d60f7a00b583df802d6098600b58262802d6097e00b5863b802d6095e00b58433802d608e200b5865d802d611b600b580e3802d6119600b5865f802d602d200b583af802d60e7e00b5847a802d611a200b58463802d6118600b5805a8030606a200c1805f8030617aa00c1806780306033a00c185d18030601de0912805fc09a4193900b5839f802d60eca00b5861c802d6164600b5824d802d6067200b585ea802d611da00b580678319a00ff03bb003fc000c00ff0853003fc21a400ff03bd003fc31c400ff02a9003fc0efc00ff0025003fc020c00ff0065003fc1f8c00ff038f003fc0a6400ff0287003fc0a5400ff027d003fc0a2400ff0283003fc298c00ff00b5003fc21d400ff0069003fc0e5400ff02f7003fc0b2c00ff02bf003fc0b2400ff02cd003fc02f400ff03b3003fc0d4c00ff0097003fc01fc017f060f005fc336c017f061d005fc1854017f00a30313401fe016a007f8638801fe10a6007f81de801fe0776007f803f802fe0c8a00bf820c802fe0d2600bf8306802fe0d0600bf8338802fe0ad200bf8333802fe1b1200bf86e7802fe01ba00bf802683962012f0a0b004bc2054012f00970406402f610ea00bd8592802f6067200bd819d802f6101a00bd8593802f600e200bd859b802f6104a00bd83c9802f60f2e00bd85a2802f6110a02e2805ac1314016b04bf005ac1224016b04a5005ac219c016b0491005ac3194016b00d106274020e0fc6008381798020e061a008385558020e00d600838041802d6065a00b58195802d610f600b58576802d615c200b583cb802d60f3200b5854a802d6045e00b58118802d6147600b58573802d619a200b5805a802f615f200bd8594802f610ee00bd818b802f610260b30805ac0cec016b033f005ac37ac106d008381868020e05e6008381db8020e0086008385598020e06720083819d8020e005a008383cc8020e0f2200228035c0c3400d70aab0035c0bcc00d702970035c0a6400d702870035c0a2400d708950035c2a5400d702d10035c0b0c00d707990035c1e4400d707950035c26d400d7087b0035c2d1405cd002581de800960776002581df800960552002586388009610d200258429800960006002580088009600ca0025803580096071a002583f480096052a0025814e80096004a0083857e8020e15f60083819e8020e06720083819d8020e0766008380508020e010600b5817b802d6005a00b583cc802d60f2200228050c0edc014304890050c183c12d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c90084c2314021308c10084c22f402130c450084c2dfc02130d8b0084c001c1bed010783ae8041e0ec2051e8082c214c020b03930082c031c020b00cd0082c03f4020b08610082c0404020b00210082c2a8c020b069f0082c39ac0da10101871e80406119a0101846480406118a0101846080406117a010186b2804061bea01018297804061b2604d2807ec38f401fb08cd007ec232401fb08c5007ec230401fb08bd007ec359c01fb0551007ec362c01fb0d9306fb403e60eca00f98070803e6171600f980ce8031201ef0b2f007bc020c01ef0857007bc1e8c160100e183ae803860ec200e18551803860a1e00e1828c803861c0205228039c0ce400e703570039c0d4c00e700730593400561926) (ReplayFast.packedGroup 2 0x21308530084c0e4c021307650084c03e4021301070084c0314021300c70084c0324021300cd0084c041402130b510084c0dcc021301130084c0424022b0aa3008ac1a7c022b0e6b03684044e1c7a011384668044e1192011384628044e11820113845e8044e1aca011386e68044e1bea011386d4814ba02130e3d0084c23340213))))
def a17 : List (Nat × Nat) := [(10,0x4001fe0fc07c83d81e40f007203781b80db06703281900bc05d02e016c0b005702b01520a004f026012008c04201600a004e02080f8060020), (18,0x38a10007f83f01f20f006783341820ac0300104060020), (50,0x6703201740b604f027013009302f013807c020), (53,0x10007f83e41e40e4070833c19a0c8062830417e0a8042018009c041), (55,0x2f817008003e41ec0b804001f40f407102780f006002d), (57,0x1fe0f907b83c81d80e406f03701b60ca05f82f01740b805802b81580a9050027812008c), (63,0x4401f80c8057026012609003e013c060020), (65,0x8003e41ec0e805c02c0152088), (75,0x8003ec1f20f607903b81bc0dc06a033c1940bc05d02e014009e04e824811804e), (80,0xb802000fa071034013c06002d), (90,0x3f01f20f006402b81400980498240100068030013c08203e01c00c005a020), (94,0x8003fc1f40f907903b81d80e406e035019e0ca06402e815c0ac04f024812004e), (95,0x18d01ec0be05c02c812c036), (96,0x1c508003fc1f80f907803841be0cd06082fc1580a90300104060020), (97,0x4001f20f607383201700b00548260120084), (106,0x7e03201740b604f027013009303e017807c020), (111,0x19c0b604c0138082039), (112,0xfc07083041740b60570260120080038814009e04101f00e406002d), (118,0x3f019c0c805d02d813c09c04c02400f804e01e00e005a020), (122,0x1f80ce06402d815c09e04c02400f805002700c0040014), (123,0x4001f20f607403201700b00548260120084), (124,0x3f01c20c105d02d815c09804802000e206e034014009e04101f00c005a020), (126,0x7142200f2078028813c09c04902400e004f02600c004001e), (128,0x110078032014409c04c024812007002780c0040018), (130,0x1c50a083c81e00e1066830416c0ae051027813809804902400e004f01f00c004001a), (131,0x1e00b604c01c0082039), (132,0x7141f80f207803841b80cd06082f01740b6057028814009e04c024812008c04001b80d0058028013c08203e01800b404001a), (137,0x2200f0064028813c09804902400e005001800b4040018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7003cc01cc00f305d1003cc100c00f30e6b02f4401ce18be00738010801ce07ea0073864581582009301750024c01bc00930b890024c0ecc009303a705924002e077a000b814c8002e0006000b84298002e0776000b81548002e004a000b81c78002e052e000b81438002e04fa000b81448002e0506000b800a8002e00ca000b85508002e072e000b85558002e001600498640801ca001708530005c00940017038f0005c0a1c0017027d0005c0a24001702830005c0054001703bd0005c000c001703bb0005c0aa4001702970005c0a64001700650005c2aac001700df0005c002c00930aa10024c0c04009302950024c1f8c00930c710024c21a400930a950024c37ac0093080d0024c302c009303950024c0bfc009302cb0024c0b04009302cd0024c02d4009300b10024c071c009306910024c03b4009300f50024c0dcc16a1000b83808002e0d6a000b829a8002e0d1a000b83788002e0bda000b836b8002e0cae000b80058012600920079862d801e60e8600798010801e600fa0078805ac32ac016b08c9005ac2314016b08c1005ac0e3c016b00b50060c1a440183066f0060c325c018306810060c1994018304170060c3194018300cf06c4402d601be00b585f5802d6071e00b583b2802d6018a00b58064802d6033a00b580d5802d6016a00c1819c8030606ae00c181a980306067e00c18593803060fbe00c180388030606e600c1859b8030601ea00c1841280306122600c1831580306179604ec805ac02d401830a0b0060c29c4018308150060c2cbc01830b250060c209c15d900b585f1802d601da00b583ef802d602ea00b581d6802d6176a00b585c4802d6076600b581d382c9200cb039d0032c2a5c00cb0c810032c21bc00cb08670032c297c00cb0065005ac0354016b085b005ac023c016b0051005ac071c016b04a7005ac1274016b0d8d005ac12c4016b0473005ac27d408c9008f817f82c2200a307690028c31fc00a300c50028c033c00a300c70028c023c00a30051005ac11ec016b0483005ac11f4016b0d8901e24023e0796008f82588023e08e6008f808e803a200eb046b003ac118400eb047d003ac317c08a9005183b480146018a0051806880146016a005180ba801460e7e005180b480146174a005182478014600a204a0800ac0a0c002b0289000ac09f4002b0287000ac0a64002b0297000ac0e3c002b0025000ac1f8c002b0c71000ac214c002b03bd000ac0eec002b00c1000ac2aac002b0aa1000ac0e5c002b0015003ac1e4400eb0c81003ac297c00eb0c7f003ac01cc00eb007b003ac297400eb008f003ac01d4023f00b1008fc0424023f01c7008fc0f2c023f04a7008fc3634023f04b1008fc11cc023f0465008fc122c023f011d008fc005c023f000f008fc00ac023f073904a340426093e010982558042608d20109822f8042608ea0109803f8042600560109801b83112011f03390047c0d04011f0bed05a0401ee05fe007b8582801ee05a20c32803ac03dc00eb03a1003ac02d400eb047b003ac122c00eb0461003ac120c00eb0455003ac2ac400eb03c5003ac061400eb0739003ac046c00eb0d59068c401ce18fe00738231801ce08de0073822c801ce09720073825e801ce0932007383b3801ce18be007380e3801ce019200c4800ac0ef4002b0299000ac0304002b0aa1000ac0c04002b0397000ac2aac002b0283000ac0a24002b027d000ac0a54002b0287000ac0a5c002b038f000ac0094002b07e3000ac0eec002b02a9000ac31c4002b0869000ac214c002b0003000ac2a54002b0deb000ac2034002b0395000ac0bfc002b02cb000ac0b04002b02cd000ac324c002b0073000ac030c002b0015003ac209400eb03a3003ac0d1c00eb0b25003ac2c9c00eb03a7003ac0de400eb00f7003ac0e8400eb0109003ac02dc00eb0089003ac01d400f705c3003dc19cc00f7007b0283401d6038e007582e3801d60cee0075803a81432011303790044c0424011300b10044c02dc011308530044c0eec0113008f0044c021c01130aa30044c1a7c011305d70044c147c011306c90044c1b44011300170044c39ac011300510044c016c17090087871e8021e119a008784648021e118a008784608021e117a008781bc8021e18e2008784298021e0726008781de8021e0776008780438022600f6008986b2802261bea00898289802260a5e0089808980226002e0089806e8022600b60d108043c38f4010f08cd0043c2324010f08c50043c2304010f08bd0043c177c010f0d8b0043c173c010f0df70043c1d0c010f00510043c395c010f00890043401ee06f2007b8622801ee0042007b801c801ee00f6011f86358047e16a6011f85be8047e0e52011f83a38047e06e6011f803c8047e16a2011f83978047e17d2011f86b48047e0f1e08b48047c02c4011f00b70047c071c011f008f008fc2a8c023f06cd008fc176c023f0523008fc1a8c023f06d3008fc005c023f0051008fc001c18dd008f84698023e1a0e008f852a8023e119a008f84648023e118a008f84608023e117a008f81bc8023e023e008f86e68023e1bea008f828b8023e0a56008f800b8023e0e86008f80288023e170a008f80478021a023f0075008fc1744023f05e3008fc100c023f05e9008fc0144023f0019008fc001c18dd007581bc801d6188a00758010801d600720075803d801d6032600758635801d616a6007585be801d61aae007585c8801d60e52007583a3801d606e6007583bd801d600ea011f803c8047e16a2011f83c48047e0e76011f85f48047e0af6011f81b5825fa023308d3008cc341c02330a55008cc2334023308c9008cc2314023308c1008cc22f4023300d3008cc0464023f0dcd008fc37d4023f0517008fc14ac023f0017008fc014417090119806680466018e01198622804660ba201198201804661cd605e88084c042402330115008cc045c023300c5008cc03340233019d008cc2e2c023305c3008cc19cc02330c4502834045e0eba011783b0813fa022b0763008ac1da40cfd) (ReplayFast.packedGroup 3 0x289003cc09f400f30295003cc0a1c00f30299003cc0e3c00f307e3003cc1d9400f300c5003cc067400f30079005ac282c016b0a71005ac2054016b0071005ac01f4016b0339005ac0d5c016b0b37005ac2094016b0cdd005ac03e4016b0b89005ac05d4016b016f005ac1814016b0c8f0665401f6165e007d8592801f6104e0aec803cc06ac00f3019d003cc031c00f30397003cc1f8c00f30be3003cc1f7c00f3033f003cc012400f30079003ec2a8c00fb0651003ec176c00fb00e90369401e611a600798683801e614aa00798466801e6119200798462801e611820079845e801e6019e0079803c801f609e6007d827d801f61afe007d86fa801f60a62007d86f6801f600120df0803cc032400f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5806080016019e0005805a800161416000585a88001606f2000581b980016188a000585bf8001607ee00058002816c2019f0aa30067c190c019f066d0067c03a40b7500c1827a803060a0600c1826c8030601d203d4805ac02d4018303f70060c16e401830e6b02de402d618be00b58010802d60ab600b5864580f9a00f30beb003cc0a0c00f3) (ReplayFast.packedGroup 1 0x581cb800160506000581448001604fa0005814a80016050e0005814c80016071e0005803c80016022a0005806280016018e0005806480016019a))))
def a18 : List (Nat × Nat) := [(2,0x10007f83f01f20f207803b01c80e106f03701b60d906a03281900c105f82c81580a804c024011808404001c40a004f02080e0060020), (5,0xe284001fe0fc07c83c01c20cd06082fc1580600270104060020), (10,0xe284001fe0fc07c83c01c20cd06082fc1580a90300104060020), (36,0xbe05c02000ff07c83d81bc0b804001f40e205002780f006002d), (40,0x1f80f907803201740b605702b014009e04c024c12008003e818009e04101f00c0052020), (50,0xff07e03e41e40f0070837c1a80ce06683201820ba05b02c015c0ac054028013c06002080f8060020), (57,0x4601f80a804e026012007c02c00dc03e019), (58,0x11805b02b013c09c04c024c0b002c), (61,0xf9070837819a0c5058028012208e), (62,0x8003fc1f40f907b03d01e00e406f03201700a8), (67,0xe283c81e00dc06703341780ba05b02b81580a20500278136098049024011807003701600a004f02080f807803801b80c005a020), (68,0x1c507e03c81e00e106e033819a0c105e02e816c0ae056028814009e04d826012409004601b80d406802c014009e04101f00c005a020), (71,0x38419a0b0050024411c088), (132,0x3f01900ba05b02b813c09c04c024c12007c0278104060020), (138,0x1f80ba056010407a02c), (139,0x16c0ac04c010407202c), (140,0x5041f80c805d02b814409e04c02400f806e027810407c03701800b404001a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51846080146076e005186388014610d20051855080146152a005181cb8014610ee005181ca8014605aa005181608014600a200d18304803460a0a00d18305803460d0200d1824280346082e00d1847f803460ace00d183b08034612b600d1806e8034611ee00d1839c80346074e00d1853a80346116e00d186ac803460cca00d184728396200a303bd0028c0eec00a302a90028c21a400a308530028c000c00a307650028c00ac00a3075d0028c005400a3004d0028c042400a300510068c01f401a300ed0068c031401a303db0068c14e401a300d10089c0194022701750089c1d5c1bb9010981a58361201db075d0076c1d9401db00510076c1ce401db007d0076c031401db00650076c032401db019d0076c10fc01db04330076c2f2c1225007d81db801f60132007d8048801f60d4e007d8312801f614ea095a8032c003c00cb07650032c031400cb0bdd0032c031c00cb03790032c2e0400cb036f0579401460eba005183b280146076e005182cd801460aae005182c58014602ea005184ad801460122005181d380146018a005180ce82e22009b04e30026c0ff4009b05e50026c153c009b000f0026c001c009b0b730026c009c1819002b83f1800ae003a002b819e800ae149e002b866a800ae15fa002b81a3800ae14ea002b85aa800ae06320cf6800ec037c003b0aa3000ec1b3c003b057f000ec1474003b000f000ec001c003b0739000ec348c003b002705b94005606fa001583b280056077a001581dd800560552001584348005610a60015800180056155a001585ea8005601920015806880056033a001580d580056002a001d81a58007615f6001d81d3800761712001d80ba800760a72001d862f8166a002b075d000ac1d94002b03b7000ac03b4002b0175000ac244c002b0d7d000ac3084002b0b89000ac1de4002b03a7000ac1df4002b097d000ac2bec002b095b000ac25d4002b03b3000ac028c0c49000b83f18002e152e000b81878002e0f7a000b83df8002e1586000b86408002e10de000b82318002e08de000b822c8002e0972000b825e8002e090e000b82568002e11e2000b83b38002e0e72000b83b08002e038e000b84638002e1186000b80048002e0192000b85e18002e0042000b864e8002e067a00be8004c031400130bd5003340016004a000581de800160776000581548001610a60005800180016071e0005814b800160532000581438001604fa000581448001605060005800a8001600ca00058555800161542000581cb80016001600058002800261902000984338002614be0009803d8002602120009802880026038e000981e580026093a000986c6800260962000982398002609160009808e80482000b000b0002c0ef4000b02990002c000c000b08530002c0eec000b02a90002c0094000b038f0002c0a5c000b02870002c09f4000b02890002c0a0c000b00150002c0194000b0aa10002c0c04000b03970002c2aac000b02950002c1f8c000b08690002c2a54000b0deb0002c2034000b03950002c0bfc000b02cb0002c0b04000b02cd0002c0014001300b70004c02c4001301130004c0024003b0a0b000ec29c4003b0b51000ec2054003b0071000ec01f4003b0373000ec0ce4003b0357000ec2cdc003b0825000ec1804003b061f000ec185c003b04ef000ec16b4003b0409000ec32541c090009842980026003a00098323800260836000982e1800260ce600098342800260cd200098283800260ad600098004800ae0e720e04800ec38f4003b08cd000ec2324003b08c5000ec2304003b08bd000ec214c003b0393000ec0074005705ad0015c175c005704e50015c173c00570df70015c16cc005700fd0015c01341b89001d800e800ae1546002b828f800ae0d92002b82c1800ae002e002b8015804960e72012580078251a003b0e3d000ec2334003b08c9000ec2314003b0121000ec13bc003b04f7000ec35b4003b0513000ec14bc003b03dd000ec134c003b0009000ec37b4003b001d04ac4048600f2012180138048600720121862280486023e0121821680486005603f0808fc005c023f0d19008fc2e04023f000f02c94044e01620113805b8044e0506011381448044e04fa0113814a8044e050e0113814c8044e071e011383f18044e038e0113808f8044e02260121833b804860a1a01218309804860d120121833f80486083e012182e3804860ade012186ae8365a023f0a0b008fc29c4023f0b51008fc2054023f0071008fc01f4023f0373008fc0ce4023f0357008fc2cdc023f0825008fc188c023f0605008fc16bc023f04f3008fc186c023f040f008fc32541c09011380898047e0b6e011f82018047e0bb6011f82f48047e0aaa011f80078369a02270113008fc2a8c023f06cd008fc1a8c023f0587008fc005c023f018504b14044e0226011f827d8047e0a2e011f82958047e0a62011f80b48047e003a09b28089c01cc022700210089c009c022700390089c2184022703790089c2c9c022703b30089c033c022703f50089c2f3c086100cf800b8033e1a3200cf85c08033e001e05948002c0a0c000b00030002c09f4000b0c0b0002c0ef4000b03bb0002c0aa4000b03010002c2034000b0deb0002c0e5c000b02890002c0e3c000b0c710002c21a4000b08530002c0014019f01070067c033c022706470089c04540227041b0089c170c022706850089c0314022700c700744033e050600cf80838033e051200cf813e8033e052a00cf81438033e053200cf81c78033e0fc600cf84348033e10a600cf80018033e0eca00cf80628033e018e00cf80648033e018200cf80678044e1416011385388044e16a20113840a8044e00e20113803e8044e06e60113819c8044e06ae011385bf8044e166e011384128044e192a06008067c214c019f03930067c02d4019f00790067c2a8c019f064d0067c03a40da100c182778044a016b05ad007e401e618be00798010801e607e20079864581572000b02830002c09f4000b02870002c0e3c000b0005003cc0384022d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b815e8012e0732004b85938012e06f2004b80688012e09c6004b82f88012e0bca004b82368012e0b56004b82f78012e0b96004b809b8012e02ea004b806d8012e01e2004b80738012e1216004b85c48012e00960c408068c1d9401a3009b0068c2f5401a300cd0068c067401a3085f0068c2e2401a30c890068c05d401a308d3068340136076e004d857c8013615320878800ac1d94002b07e3000ac0ef4002b03bb000ac0aa4002b0853000ac000c002b004d000ac005401a30bd50068c203401a308770068c067401a3033b0068c2ca401a303a105c540146077a005180018014610a6005181dd8014605520051801280146000a005181c2801460016005185558014619560051846480146118a) (ReplayFast.packedGroup 2 0xec00740057002b0025c0cf40097087700264005600060015843480056077a001581dd800560552001581db8005612b60015853a80056074e001586518005610a60015800a8012e072e004b83b58012e009a004b81d78012e0672004b819d8012e069e004b85aa8012e1bd6004b84068012e0746))))
def a19 : List (Nat × Nat) := [(2,0x7142000ff07e03e41e00e1066830417e0ac0300104060020), (4,0x19702800f905f025810007102080f007003001680a004001f), (5,0x3fc1f80f907903c01c20df06a033819a0c806082f815804e02080c0050020), (10,0xe284001fe0fc07c83c01c20de06703341820be054828813c09c04c0248120080038814009c04101b80c005a020), (14,0x4001fe0f907903c01c80e106f035019c0c806082f81520a204e026012409002c014009c04101b00c005a020), (38,0x8003fc1f20f607903781b00d405f02a4144092), (40,0x38a10007f83f01f20f007083341820ac054828013809204802000e20600270104060020), (50,0x37817c0a004f82000a004101f00e006002d0100074028011), (60,0x4601e00a804e026012007002c00dc03e019), (62,0x3fc1f20f207203781a80ce06082f8174092027010407e037), (90,0x38a11007903c013c09c04902400e004f02600c004001e), (96,0x110078032013c09804902400e005001800b4040018), (103,0x11007e032013807c028013c06002d010007c032011), (104,0x35783f010007103701680b2054028010406e030016808003e01a), (132,0x3fc1bc0dc06d832817609f), (143,0x1100780320138070028013c06002d010007c032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd900734044e0fc6011383c98044e0f86011383e28044e0f92011386498044e1602011385a18044e053a011381a181f7a01cf00070073c2a5c01cf03b70073c256c01cf03a70073c29d401cf00e70089c03ac022700ed0089c0424022700550089c009c0227018f0089c334c02270e6b0089c2e240227000f0089c05d40af500558003801560ec20055869180156181a005585a9801560eae005581ba8015615ee0055841e8015606de0055840a801561a32005585278015600aa011382c38044e0ae201138708815f201db00070076c03b4022700270089c334c02270d1b0089c003c1ca100ed83b2803b6181a00ed8566803b60aaa00ed82a6803b6116600ed81d98293a01d700070075c1d8401d707650075c005c01d70d190075c337c01d700270075c063401d700c50075c303401d70b890075c027c01d7017502bd4039e000e00e783b08039e073200e783b28039e001a00e7803e8039e021200e78073803ae019200eb8013803ae018a00eb8669803ae1cd600eb8048803ae001e05728073c001c01cf0c0d0073c2d4c01cf0d910073c291401cf03750073c353401cf0af70073c234c01cf036f0073c05d401cf0d190073c06341711007d8003801f600fa00e780138039e19a600e7868d8039e001e0e50803ec303400fb0b53003ec152c00fb0553003ec151c00fb0a27003ec006400fb0099053e400360eca000d800b8003619be0bd48005c00940017000d0005c002c00fb04b9003ec071c0979000b80068002e0156000b81de8002e0006000b84298002e0776000b81548002e004a000b80028002e070a000b8005801f61556007d8651801f6076e007d8638801f610d2007d800a801f600fa00e7871e8039e0c6600e783808039e0e2600e7829a8039e0d1a00e7825b8039e0c6200e7821d8039e11e200e784ad8039e003a00e7806e8039e01b200e7846d8039e000e00e784638039e074e00e7853a8039e073200e781828039e11c600e784618039e0d6a00e7855f8039e117e00e784678039e191200e7845d8039e11ee00e7845b8039e11ca00e7868f8039e01ce00eb81ca803ae152a00eb841b803ae045200eb8117803ae0bda00eb82cc803ae1b3600eb8007803ae004e0c428073c347c01cf00070073c397401cf0a7d0073c009c01cf0d950511401f60156007d8651801f6076e007d81de801f60776007d8154801f618e2007d8434801f610a6007d8001801f6038e007d8469801f60976007d831a801f60d22007d831b801f60a72007d821f801f60e06007d8683801f612b6007d800e801f6025e007d8003801f601ba007d806c801f6119e007d852a801f6074e007d853a801f61002007d8479801f611e2007d8641801f6118e007d8461801f6117e007d845d801f611ee007d845b801f611ca007d868f801f61cba007d853e801f6004e007d86ca8288a001b03bd0006c000c001b08530006c0eec001b02a90006c0094001b00050006c0e14001b000b0006c2aac001b000d003ec1ef400fb0ac3003ec320400fb085d003ec118c00fb046f003ec116400fb04b9003ec12f400fb0487003ec12b400fb08f1003ec1d9c00fb0739003ec1d8400fb08c7003ec002400fb00c9003ec067400fb0bcb003ec244c00fb00eb003ec03bc1819000d81de800360006000d8429800360776000d815480036004a000d800280036070a000d8005800361556000d865180036076e000d86388003610d2000d800a80036001a007d871e801f60c66007d8380801f60e26007d829a801f60d1a007d825b801f60c62007d821d801f611e2007d84ad801f6003a007d806e801f601b2007d8003801f611b6007d8463801f614ea007d81cc801f61002007d8471801f61186007d835a801f6157e007d845f801f61912007d845d801f6026e007d847b801f6116e007d8472801f61a3e007d8028801f6045e007d82cc801f6001e007d8606801f6004e0c428028c12dc00a306310028c18cc00a30e3d0028c23c400a308c70028c230c00a308bf0028c22ec00a308f70028c22dc00a308e50028c1d9400a307610028c10ec00a300070028c2a5400a303950028c0b3400a30e5d0028c031c00a300270028c031400a30c0d0028c024c00a305990028c37fc0de10015817f8005604620a948006c0ef4001b00030006c214c001b03bb0006c0aa4001b00250006c0014001b03850006c002c001b0aab0006c1f8c001b08690006c0034002b022f000ac0c1c002b07f3000ac2a84002b0a95000ac0a9c002b0397000ac0c04002b0877000ac0e54002b02cd000ac094c002b0dff000ac282c002b0b51000ac2054002b020f000ac0dcc002b0afb000ac293c002b00f5000ac0e9c002b0769000ac005400a30b890028c05d400a305050028c1a0400a304170028c16fc00a306650028c19bc00a3000707024005601be001580ce80056031e001580628005600fa00158551800560d9e0015869181472001b03bd0006c000c001b08530006c0eec001b02a90006c0094001b00050006c0e14001b000b0006c2aac001b03b70006c1f8c001b0c710006c21a4001b00510006c08a4001b0a7b0006c324c001b095b0006c29d4001b001d0006c030c001b000d000ac19bc002b0505000ac1a04002b0417000ac159c002b05bf000ac1994002b0007000ac04bc002b07390702400360006000d81de800360776000d815480036003a000d81828003610a6000d800a80036072a000d841b80036072e000d802580036001a00e785518039e025e06ce8061c0cf401870a4f0061c030c01cf034705aa4012e07fa004b809781792001b002b0006c1d94001b0bd50006c03240019002b8296800ae025e03da8006c317c001b0c590006c0fbc001b000d02c840076101a001d843b800760676004c800ac0ef4002b03bb000ac0aa4002b03b7000ac000c002b0869000ac256c002b03a7000ac214c002b0015000ec0074005703970015c01340057033d0015c037c00570aa30015c1b3c0057057f0015c14740057000f0015c001c005707390015c356416e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb890000c2814000301910000c063c0003018d0000c065c000307590000c1d0400030c850000c355c00030c0d0000c343c00030b810000c2c2c000308b30000c000400b300590040c0204025f0787069c404b60b2a012d82ba804b60b12012d80498380202570cad0095c2314025708c10095c22f402570d790095c3704025705e90095c003c02570d3d0095c05d40257018d05c4404a60eca012982e4804a60bd20129804c804a602ea01298062804a6033a0b888093c1d84024f07650093c0494024f00c50093c2f54024f009f0093c0254024f069d0093c1a94024f034b052740496018e012580ce80496019e012580ba82e22024303bd0090c0eec024302a90090c21a4024300030090c03740243) (ReplayFast.packedGroup 2 0x1660ec2005980018016610d2005981de8016607760059815480166152e005981db8016612b60059853a80166074e00598429801660242005980938016602560059808480166025a0059839c8016600ca00598000801660dda0059804981ac20003000f0000c1d84000307650000c05d40003))))
def a20 : List (Nat × Nat) := [(0,0x1f80f005602000fa07103701600a004f02080fc06002d0100074032011), (5,0xe284001fe0fc07c83c01c20cd06082b01520600270104060020), (6,0x100071037014009e049022810406e030016808003e011), (10,0x2000f907903841bc0cd0608248122060), (14,0x8003fc1f20f207083781b40d405f02a4144092), (21,0x670320130090038814409c018), (37,0x67032013c090038814409c01e), (40,0x2000f907903c01c20de06b033819a0c5050024812008404001c00c0058027012408203001780b4040019), (42,0x2300ff07e03e41e40e106f036c17c0ba057028013e09c04901c40b004f024810406c0300168080032011), (44,0x1c507f83f01f20f007083701b60cd065030417c0ac051028013809204802000e2058028013c0820300168080032011), (62,0x15c0a204f027012409003701680b0054028013c09204101b80c005a02000f0064022004), (97,0x8003fc1f20f207803bc1c20db067032017c0b805b82c015c0a904c0248120084), (115,0x7f83f01f20f207203841b80db06a03281820be051028013809204802000e205802a014009e049022810406002d0100064022004), (117,0x1f80ae04e02000e206e02c014009e049022810406002d010007c032011), (118,0xff07e03e41e40e105f028813c09c04902000e206e02c014009e04902080d806002d0100078032011), (137,0x3e41b20c806082a414609804a0240108041), (146,0x5041f80c804e02000e206e028013c06002d010007c032011), (147,0x7f83f01f20f2070836c1900be057027012408003881b80a004f024010406002d010007c032011), (148,0x7e032015c09e04001c40dc050024010407003701800b404001e), (149,0x1f80c8051027813809204001c40dc050027812008a030016808003c011), (150,0x3f01900ba0570270100071028013c09004101800b4038011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb86588032e10a600cb81de8032e077600cb8065803460a1200d18275803460a0600d1822980346099600d18286803461afe00d1846d8034611f200d1806d8034611fe00d1847780346118200d1847280346118a00d186c980346119200d180c680346119a00d186ce82952019708530065c1d840197009b0065c01f401970cad0065c198c019705650065c16f401970a690065c181c019704810065c2314019700190065c1ce4019701090065c2304019706790065c23fc019700930065c23dc019700c50065c22dc019700cb0068c031c01a308e50068c330c01a30d8f05c1401f6077a007d81dd801f601ba007d803e803461a8200d1800c8370a01370761004dc329c013708bf004dc230c01370853004dc0e4c01370017004dc01f401370663004dc1a2401370a69004dc1a1c01370d83004dc027c013708db004dc2954013700c5004dc034c0137019d004dc2ec401370b89004dc2e2c0137077f0707401f6077a007d81dd801f601b6007d8003801f61a32007d8013801f6031a007d8606801f61712007d86d6801f60ade007d80b58388a00b303bd002cc0eec00b302a9002cc000c00b30a97002cc2aac00b30015002cc002c00b30005002cc1f8c00b30869002cc214c00b30059003ec08a400fb022f003ec0a8400fb0c93003ec007400fb0305003ec01f401370395004dc048c0137011b004dc20dc0137012f004dc0fec013703d9004dc0fb4013703970090401f60006007d81de801f60776007d8154801f6152e007d800e801f6060a007d81cc801f610d2007d81db801f612b6007d853a801f6074e007d83f1801f610a6007d803e8026e072e009b83b58026e009a009b841b8026e069e009b81608026e164e009b81bc8026e013600d186f480346025e00d1845d803460eba00d1809a8034601a200eb845f803ae119600eb84638230a01370003004dc0eec0137013d004dc026c01d7012b0075c001c01d700f10075c2e2c01d7018d0075c346c01d70b730075c003c1ca1009b800b8026e024e009b868c8026e01e2009b80c682e2a00fb0003003ec21a400fb03bd003ec0eec00fb02a9003ec2a5c00fb03b7003ec256c00fb0a75003ec0e9c00fb001d003ec1d9400fb07e3003ec214c00fb007d004dc04bc0137075d004dc04d401370bd5004dc04c40137019d004dc0f8c0137017505c4401f600fa009b85218026e0276009b807c8026e1b7e009b8007804ca00fb0399003ec000c00fb03bd003ec0eec00fb009b003ec04ac00fb00ed003ec037400fb00d9003e4026e01d60126802cc1d9400b303bd002cc0eec00b302a9002cc000c00b30a97002cc2aac00b30015002cc002c00b30005002cc009400b307e3002cc21a400b30853002cc2a8400b30a95002cc0e5c00b30301002cc21dc00b30395002cc0b5400b302c1002cc0b3400b30059004dc1fcc01370dff004dc282c01370b51004dc0a9c01370379004dc20540137020f004dc0dcc01370253004dc2bec01370af9004dc293c013703a7004dc0ce401370b55004dc20840137009b008cc04bc0233075d008cc024402330135008cc2f54023301190094c06740253017505c44026e0252009b86bf8026e1176009b804d804fe09b6013f8274804fe09be013f826e804fe01320e00804dc04fc0137000d004dc026c0283053100a0c144402830e010292404fe1972013f8291804fe0a32013f804f83802025307610094c04fc025301410094c04a40ba50141801c805060d3a01418369805060d8a0141804f8380200730761001cc28b4007300390622404fe1ab2013f8691804fe1a32013f868d804fe031e013f800b804fe1c7e013f80ba82e2200b30003002cc21dc00b30397002cc0ef400b303bb002cc0aa400b30a97002cc0edc00b307e3002cc31c400b30869002cc214c00b30be3002cc044c00b3095b002cc0e9c00b30a75002cc0164027f0cb3009fc04f4027f012f009fc0f8c027f03df009fc0f4c027f03c1009fc0f5c027f03d9009fc05d4027f08e7009fc0264027f00dd009fc036c027f0b89009fc2574027f0199050c404f61afe013d845d804f6117e013d807c804f60276013d8007804f60266013d8288804f609c2013d8656804f60032013d8084804f611f6013d80498258a027704d7009dc134402770c99009dc114402770175009dc239402770b89009dc06341a35013386bf804ce11760133845f804ce118601338463804ce1196013381de804ce07760133806e804ce0272013386a0804ce00320d72807cc35fc01f308bb007cc22fc01f308c3007cc231c01f308cb007cc1d9401f30003007cc0eec01f30017007cc03e402670133009dc003c02770139009dc2e0402770531009dc146c0277018d009dc06a40277033d0024404e6077a013981dd804e601b601398621804e6031a013985c4804e61b5a013980ba804e602de01398469834da02670dd30099c135c026704cf0099c1334026708bd0099c293c0267009f0099c3804026708c10099c0d2c195d00f983b2803e6001a00f985ea803e61ae200f98268803e6018e00f98007834f200b30003002cc21a400b303bd002cc0eec00b302a9002cc2a5c00b303b7002cc256c00b30a75002cc0e9c00b30765002cc31c400b30853002cc1d8400b30059007cc04bc01f30aad007cc04c401f30135007cc042401f30091007cc031401f300f90099c067402670133009cc2e2402730175021b404ce0eca013383b0804ce026a01338084804ce012201338062804ce0192013381de804ce07760133806e804ce02660139839c82f2a012300990048c02440841013583b2804d60806013581fc804d602ea0135804c804d61712013580ce8031202670cb50099c0f94026703f50099c0fa4026703c30099c0424026700990099c239c026703eb0099c257412cd013183b0804c6024200808097c1f8c025f0aa30097c293c025f03470097c2094025f0319067b404860eca012185ea8048601920c5e8040c1d94010303f50040c0fa4010301750040c027c01030b890040c06740189) (ReplayFast.packedGroup 3 0x20f0075c0dcc01d702530075c2bec01d70af90075c293c01d703a70075c0ce401d70b550075c208401d700eb0076c04bc01db03d50076c00e407ed00eb808b803ae01d600ed8281803b609fa00ed8280803b6108a00ed800c803b6012a00ed866f8031201d701170075c034401d705bd0075c00e40cd900d18003803461ab200d18539803461cd60dc28065c000c019708770065c0e5c019703bd0065c0eec019702a90065c2a5c019703b70065c31c4019708690065c214c01970be30065c044c0197095b0065c0e9c01970a750065c032c01a3012f0068c107c01a303e70068c0f5401a304150068c104c01a3075d0068c026401a307690068c1ce401a300c50068c032401a3019d0068c2f2c1715))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bb0065c0aa4019700030065c2a5c01970aab0065c00540197000b0065c0e14019700050065c0094019707e30065c31c4019708690065c214c01970aa10065c2a54019703970065c0c04019708770065c0e54019702d50065c0b04019702cd0065c032c01d707f30075c37fc01d70a0b0075c2d4401d702a70075c045401d703790075c205401d7) (ReplayFast.packedGroup 0 0x19700590065c0ef40197))))
def a21 : List (Nat × Nat) := [(28,0x130058027810406e02000f8068032014), (44,0x7142000ff07e03e41e00e106683041580a904902000e206002080c005a020), (62,0x1c507e03c815c0ac051027012408003881b80b005002781240820300160080032011), (64,0x7e02b813809004001c40dc05002080e006002d010007c038010), (72,0x2e815c09002080fc06e010), (77,0x38a0fc079033415c0ac051027012408003881b80b0050027810406002c010007c032011), (101,0x7142000ff07e03e41e00e106683041580a905002481000710300104060020), (104,0x5702b01440920480210100071037014009e04902280e006002c0100064028011), (144,0x26010007102c010406e02d010007c03a019), (151,0x4001fe0f907903901c20db06082f81520a2049024006c010), (153,0x38a0fc057028813009204001c40dc050027812406002d010006002200c), (156,0xd5e1c507e02000e206e028012406002d010004401c00c), (157,0x7e032013809804902000e206e028013c06002d0100070030011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bb0062c0aa4018b00030062c2a5c018b08530062c0254018b009f0062c0424018b00550062c1654018b06b10062c1bb4018b001904b14015611a60055802a80316004e00c5868d803161cd60d3a802ac001c00ab0399002ac000c00ab00550062c364400b1009f84698027e1a0e009f852a8027e119a009f84648027e118a009f84608027e117a009f82e88027e1af2009f82f48027e1cd6009f839c8027e000e009f801382dfa012b08d3004ac341c012b0853004ac0e4c012b03bb004ac0df4012b0017004ac033c012b0031004ac009c012b0037004ac2a44012b0059004ac3604012b0595004ac3224012b000f004ac1db418a9005981de8016607760059806c80166000e005986a680166181a0a448010c0ef4004303bb0010c0aa4004300030010c2a5c00430aab0010c00540043000b0010c0014004300250010c0edc004307e30010c31c4004308690010c214c00430021002cc025400b30229002cc08bc00b302a1002cc324c00b3095b002cc007400b30a75002cc030c00b30305002cc041c00b300c7002cc0164013f0395004fc20dc013f0397004fc0334013f011d004fc03bc013f041b004fc0fc4013f0425004fc0ffc013f0c0d004fc1d94013f009f0062c0324018900cd8083803360d5e00cd82c98033614d200cd82f3803360da200cd804f8033618be00cd80648031200b30853002cc000c00b30869002cc0ef400b303bb002cc0aa400b30a97002cc0edc00b3095b002cc29d400b30107002cc031c00b3001d002cc026400b30305002cc0164019b004d0066c0d3c019b0b270066c0de4019b00cd0069c106c01a704250069c0ffc01a707650069c027c01a7010500624031e0a0e00c782898031e020200c782728031e0eca00c7804f8031e018e00c48066c214c019b00cd0069c1a1401a706690069c15ac01a705c30069c19cc01a700070069c1ce41c0900cd842980336072600cd83b280336019a00d3805a8034e0aa200d380188034e001e00d3839c82de2019b07650066c047c019b00c70066c00dc019b00c50066c3114019b009f034f40266057a0099840980266104a0099819c82be2012b03bd004ac0eec012b02a9004ac000c012b0a97004ac2aac012b0015004ac1f8c012b0853004ac2a84012b0a95004ac0e5c012b0301004ac21dc012b0395004ac0b54012b02c1004ac0b34012b0059004ac1fcc012b0dff004ac282c012b0b51004ac0a9c012b0379004ac2054012b020f004ac0dcc012b0253004ac2bec012b0af9004ac293c012b0339004ac2d54012b0821004ac021c012b041b004ac032c0a0d008781de8021e0776008781548021e00060087854b8021e102a0087857d8021e0fc6008781538021e04a60087857c8021e0672008785aa8021e1042008785278021e020e008781d38021e06f2008784348021e10a6008783b28021e012a008780658021e084a008780978021e01320086804ac1d94012b0107004ac149c012b04e5004ac147c012b009500434032e020e00cb80498032e0bce00cb801c81b4201270d230049c009c01270d190049c005c1cad005980018016610ee0059818080166072e005981de8016607760059815480166152e005981db8016618e2005984348016610a6005985f1801660226005984ad8016614ea0059802c8024e0836009383428024e0cd2009382838024e0ad6009380038024e1cd6009380138303200b30003002cc21a400b303bd002cc0eec00b302a9002cc2a5c00b303b7002cc256c00b30a75002cc0e9c00b30e3d002cc233400b308c9002cc231400b308c1002cc22f400b30c71002cc214c00b30765002cc0164012703dd0049c0f24012704350049c1094012704070049c111c0127012f0049c1d84012700dd0049c036c012708f90049c0264012708b90049c0314012708e70049c034c0127095d050c40166077a005981dd801660552005984298016600b2009386b68024e0a26009382978024e0a7a009380808024e09a60093845d8024e00320093806c8024e11b6009380888024e117e009384718024e11860093855f8024e118e009384678024e1196009384798024e01c6009380878024e02aa009382728024e0212009382938024e01260962802cc1d9400b30853002cc1d8400b300590065c1abc019705930065c00640197000f0065c1ce4019709470065c2e04019703790065c031c01970b270065c03140197034b0065c024c0dd5005983b08016610a6005981c980166000e0059802c8032e013600cb80848032e019600cd800780336181a00cd80138334a019707650065c35a4019705770065c163401970d1b0065c024c019700c700624026e01fa009b82a88026e004e0c0c802cc1d8400b30765002cc047c00b300c7002cc009c00b300c5002cc303400b3009f02bb40086077a002181dd8008605520021800180086152e0021855580086002a0021800580086000a0021801280086076e002183f18008618e2002184348008610a60021802c8008601960021811480086045e00218150800861926002184ad80086003a0021853a8008601860021808b800860042009b80918026a0043012f0010c107c004303e70010c0f54004304150010c104c004303f70010c0264004307690010c1ce4004300210066c0314019b00c905e14026e022e009b80018026e10d2009b81de8026e0776009b81548026e152e009b81db8026e12b6009b853a8026e074e009b84298026e013600cd828180336099600cd827e8033609b200cd83b380336003200cd804f8033619be00c4804dc000c013703bd004dc0eec013702a9004dc2a5c0137001d004dc0c1401370869004dc0edc0137095b004dc29d4013703a7004dc31c401370853004dc026c019b03970066c0134019b08370066c0d3c019b02c10066c2c9c019b03790066c03ac019b06630066c16f4019b0a690066c19b4019b009f0066c3114019b00cd0062403ae01e200eb8068803ae171600eb839c803ae032600eb82b1803ae188a0548804dc214c0137009b0075c01f40b79) (ReplayFast.packedGroup 3 0x95004f40316000600c5843480316077a00c581dd80316055200c5854b80316013200c5855080316072e00c4802dc0e6400b708d3002dc341c00b70a55002dc233400b708c9002dc231400b708c1002dc22f400b703bd002dc0eec00b70a43002dc143400b70d7f002dc14c400b70dd3002dc145c00b704f1002dc117400b70541002dc22ec00b700dd002dc036400b700db002dc003c00b70019002dc22fc00b70d4d002dc310c00b70963002dc038c00b7005b0063c0444018f08fb0063c043c018f0a190063c0d2c018f01090063c0554018f0a4f02ed4031610a600c580628031e1aba00c782b78031e0d1200c786c98031e0e7200c780038031e004e0b7e8062c0c14018b03990062c0ef4018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c1000cc22f4003303bd000cc0eec003302a9000cc214c00330095000cc0e5c0033004d000cc0d3c00330b27000cc0de4003300c7000cc174400330d79000cc17a400330e3f000cc176c003300190064c29f4019307390064c2544019300f307014031e002e00c780678031e006200c7801b8031e18e600c782c38031e001e0c84804ac214c012b) (ReplayFast.packedGroup 1 0x330003000cc21a400330099000cc0e6400330a75000cc0e9c003308d3000cc341c00330a55000cc2334003308c9000cc23140033))))
def a22 : List (Nat × Nat) := [(12,0x38a10007f83f01f20ef06f03701b60cd05f02d81520a204f027012409003e014009e04101f00f00700300168080032011), (16,0x1c508003fc1f80f9078038419a0c105602a41240800300104060020), (42,0x7141fe0fc07c83841bc0db05f02e815c0a2050027c13809203e01c40b005002781240820300168080032011), (44,0x3b507142300a204e01680b00560248104032011), (45,0x1c507f83f01f20f207083781b80db06703281900be05702b014409c04c024812007c037014009e03e0180080030011), (67,0xe284001fe0f907803841b80db06703341820be05e02e81580a90500278136098049024011807002c014009e04101800b4040014), (73,0xf006702b014409e04901c00b005002781240700300100064028011), (76,0x4001fe0f907903901bc0db066832c17c0a2), (77,0x38a0f2078028813c09c04902400e005802781300820300100078032008), (79,0x3f01900ae051027813807c02c013c0700300100078032011), (98,0x38a10007f83f01f20e106d833417c0ae056028814009c04902400f807103701800a004f02080f80780380180080032011), (101,0x7803381900b6056028813c09804901c00b0050027810406002000d0064028011)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9383b68024e0e520d52802ec0ef400bb03bb002ec037400bb00d9002ec024c00bb0739002ec156400bb05a3002ec15dc00bb0a7d04844001e0006000781de8001e0776000781548001e000a0007854b8001e10a6000786388001e002a000785558001e17c60007802d8001e003a000781cc8001e10d2000781db8001e12b60007853a8001e074e000780108001e01560007805b8001e0016000780e38001e11a6000786838001e14aa000784668001e1192000784628001e11820007845e8001e000e005d86f280176025e005d820f801761be6005d86fa80176079e005d821480176086e005d822580176081a005d845b801760e72005d806e8017601b2005d806d8017611f2005d86a6801761172005d809b8017611ce005d85198017612ba005d802e82862000f03bd0003c214c000f0c710003c0eec000f02a90003c000c000f0a970003c0054000f0aab0003c2f8c000f005b0003c002c000f012300034016e1556005b83f18016e1926005b80898016e05420aa08003c0084000f01c70003c02ac000f00b10003c02dc000f03bd0003c0eec000f02a90003c000c000f0a970003c2aac000f00150003c002c000f00050003c0094000f03b70003c1f8c000f0c710003c21a4000f08530003c256c000f001d0003c0e9c000f0a750003c0c14000f00990003c016c000f00c50003c08a4000f02a10003c030c000f00190003c15bc000f066b0003c1a24000f05c70003c19dc000f07390003c001c1c09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf80188003e004e000f801b8003e1aae000f86178003e1522000f802e8003e0d5e000f83828003e0b26000f853e8003e11b6000f80078024e18aa009386068024e11c6) (ReplayFast.packedGroup 0 0xf808f8003e002e))))
def a23 : List (Nat × Nat) := [(3,0x38a10007f83f01f20f007083341820ac05482701240710300104060020), (7,0x1c507903c019c0c805702b014409e04e024812007003701680b0050027811408203e01e00e006002d010007c032011), (45,0x4001f20e106f03341900c506082a414609404802100c0041)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1918 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1918 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1918 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1918 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1918 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1918 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1918 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1918 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1918 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1918 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1918 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1918 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1918 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1918 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1918 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1918 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1918 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1918 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1918 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1918 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1918 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1918 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1918 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1918 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1918 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1918 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1918 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1918 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1918 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1918 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1918 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1918 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1918 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1918 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1918 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1918 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1918 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1918 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1918 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1918 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1918 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1918 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1918 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1918 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1918 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1918 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1918 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1918 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1918 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1918 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1918 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1918 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1918 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1918 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1918 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1918 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1918 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1918 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1918 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1918 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1918 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1918 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1918 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1918 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1918 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1918 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1918 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1918 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1918 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1918 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1918 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1918 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1918 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1918 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1918 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1918 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1918 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1918 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1918 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1918 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1918 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1918 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1918 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1918 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1918 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1918 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1918 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1918 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1918 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1918 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1918 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1918 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1918 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1918 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1918 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1918 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1918 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1918 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1918 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1918 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1918 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1918 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1918 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1918 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1918 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1918 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1918 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1918 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1918 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1918 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1918 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1918 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1918 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1918 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1918 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1918 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1918 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1918 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1918 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1918 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1918 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1918 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1918 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1918 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1918 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1918 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1918 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1918 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1918 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1918 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1918 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 32, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1918 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8416) : outRef i%2≠0 → outRef i/2<1918 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8416 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8416 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8416 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8416 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8416 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8416 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8416 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8416 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8416 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8416 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8416 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8416 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8416 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8416 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8416 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8416 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8416 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8416 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8416 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8416 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8416 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8416 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8416 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8416 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8416 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8416 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8416 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<8416 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<8416 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 62, newAt (1856+i.val)<8416 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1918) : newAt i<8416 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
