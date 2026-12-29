import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x40144150fe18585f617385a215884f6130846a0ff2f391e94bacb6f4158b5d46acb62412128d2d9504d466c8f33ab48fd85586eb35d47001bbe15583f03b20eacece36520fb0c5028f3b2c28e0a30ec33b08d91363c16b36389131c643a4053c3960e3825f0be421608282030808142 else (if page < 2 then 0x56cd07056b96ea41c95b05c0cfa03e7cf9e5c04e933a614cd86f2192862217685b215b850611d840d5d957695dc58d959e2e30b795685625567564c567ca5a59248c8233d4c5165458f16394c156394bd52f2175517c38a089c226510022550f543c50dd43651a54658374106041544d else 0x70400016241a2b67519c8670d90161dd87487961e287621c0865a18c85ea170857e145848610759b935759bd6715c761e1875e195862e16f84da106596d2a34abd64f4a892ae4acd6515c191b746f562987561bd864e18985de16d8572142847a104579106241c55af41cd5b14185075)) else (if page < 4 then 0x7be1e7f78e9b1355c59e265cd9727fbd454517145b506d4235059427506142150a14195089d1f7491e9b749de9f7bad26249c126845c518745e117245d1aef784de1a65bde4e65b1e4965ade4665a9e4562a5dee62a18a67789de16a85ab56b09c6272b99626585ca9643dbde7065893 else (if page < 5 then 0x123c48d11cc46f11b846b118445c1160452114444e112843e10f442f1070414100c3fa0fac3ea0f813d97e814345ec97865e097685d8d7205c4d7075bed6ee59d5660594964157a153e4d7d2fd43f107c3e88ed93a74da5357cb8e24b473c1b3c3c20c7c29b08b41797d020648195ef2 else 0x20e483020bc82a208c81f203c80e203080a1f907e01f5c7d61f507d01f107c31f007bb1ed07b31eac79f1e787991e5085321388121fa87da1de8661196465818f463c18e863918e06281894621188061f187460f182460717d84cc13104bb12e84b012bc4ac12984a21284494124c490))) else (if page < 9 then (if page < 7 then 0x2c88b192c60b0c2bfcae92ba0ae52b90ae32b2cac82b1cac42af4abc2ae0ab72ad0aab2aa0aa72a98a982a5ca902a30a862a00a7d29eca7829d8b332c78a6f279c9e527709d9273c9bb26e89b726d899d26709992648991262c985260097c25d0971258495e257495a25549ec265084c else (if page < 8 then 0x37a8de2377cddb3764dd1373cdcd3730dcb3720dc536e0db736d4db05e24d105cd4d085cc4d075ca16a05a6168752c4ceb52b4cea5284ce8339cce6494d250335521b33451644580ccb4548cca3325124331d02a33010264058fe132e4f5d3c84cab3908ca43900e333284c9d3264b2a else 0x3fc8fdf3f78fdc3f6cfda3f64fc03efcfbd3ef0fbb3ee0faf3eb0faa3e9cf563d20f473d14f333cc8f2f3c7cf1e3c70f1b3c64f043c08efe3be0ef73bd4ef13bbcee63b94ee23b78e3f38e4e3838c8e3138a8e293894e24387ce1e386ce1a3834e0c3828e093814e0437c8df137bcdee)) else (if page < 10 then 0x55094ab52914a3527d49e52714975259494524d48c522d488521d24e490524048f923748d923448cd22c48ad228489d21948612164855214457914f453914c450514044f913d44d913544c9122448511e447511c446d106440d10244010fe409101b4069013404900840190013fd8ff5 else (if page < 11 then 0x5c156ec24b164d24a964b539c73b1ce96261ce5623513144b02c92f42928f8b49f08c13a1919535786c41b24d5947f0d58355d0f843dd0f5353cca61aec61a17485c1098825a054414c050013c03640ce09ce22b888d7535cbd7255a5568b5a296845a0d67f557d552554554f5519545 else 0x3054a7529dd0a56ff12935ee1e5679660a9829ddf777d9d7d826606c709e04f6d41ce979ddf2d7c71dcf6fa9edd6fb1dc97b59dc27605d806f8596365498976255887620987b61d9968628961643e97525d3974d3b60ed75c117023684da4368d6eb36894755ba16e63569451514144f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x5ab55f35881587282d6e45b956cf5b39646591560958205c05bf173f5bfd6fe5bf404c52d174b5d317a25e66225889221d887221b8866218885e2168856214884e212884621000e930c70ed284236d0542eb986c6861852239cbbb1b8d03a5f65bd875d17de5ef4b0530a90036cd8d6f else (if page < 14 then 0x5f3d2c265917d84bb17dd23d56c388858f139458562d34a65687003769884dd55cc09c30655414b596c43a80c711bfccc34b78b6a4c70f6f3db621f01bdd6d31bd08a3c914d81b7400e75c985801b18865f685a50048c933228c873218c84320801016ec6a2463502f3d88e4849d0c94 else 0x4c6d2e14b6036e0108c2930acc273474d31074c1d00b8d3144c543460d490ab429d0a80dd41990a901ac1a1818a67c9bd1663985306c59916395f187c4df0f594dca248c40000765a1477558bb65f5f106811a0b636ddac78159ad66a98d5795d9ac018962c88a003b473906b11a006a)) else (if page < 16 then 0x52d95f459f1d9207081c15ee9ada76a979457bd5f676a466a305cffa3ab94292ecdc004b44d6535981b6396118b34702a21c4024a148cc224a48f744c2985043e58a432d52aa6605ce162741b46821a1a631823408ec127619d7fb8198bcd67ac86061788a31a092cb309428a3e5c04e else (if page < 17 then 0x17c95ad00cc030018d5ea7121b2a0388d1809bcd7019a175a88a55675f716b930690ef57ac5425ae95f03fed5fb6999d994d29d8e767940c5b3435c565021b5e80e02765c35d6b6529e0d4d2a64c5dc42078907642b15f157dd6793ed56d052d55883d90e4a562560a591d276463d031 else 0x6b49db369d12d4282023057f5b1a39481ee3b504da28ac9401d1475c1decc7059b12c359f9b1d4aa16ab15f1599146452776d458175a95fa13ac57b42580875b30f9c2b80a2e5215486215d2e056a4a494a70b6b6c7cb1b5b84edb073d2904c148a857b48a7889905101751815b0554b))) else (if page < 21 then (if page < 19 then 0x66597f439857e45f944ea4c008985f499ec01b90643de40fc21e4f7213a4bb914dc0a014e56e022dd7d0017c07d01ec3335698792026c1dd47ad7e345e542a150c4fc12a853601cc07a4c7c3203a393214c816c841bd1a85cf90992c496c23f143714b10d29777e22219a4d345b88232 else (if page < 20 then 0x251476319594ae40a102c5ccce366a8d0181199dd0135cb3c282400d01705a35fa0d2d5fc41a7017837f30397d73e08ecf67a4bb64c2419a14bd0474a20a3128cc3380438e8d3070c140d1419734e0d364ce847a4ce57df49bd576067004d2de91832fb58b9459900c03710664231092 else 0x14d4531302434e0cc8ea86828ea519e08dd6ad089220f168578a50143a8554a4b7d67709c0eaa558cd264a450a641712b001a44e74a7c2e028445523e3d6962800b2b3d6cb832cc8f582ba996905a085252bd69f4608b80224129b6b70ea21b54f9a23719b1711178b5cdc4bf1080aed)) else (if page < 23 then (if page < 22 then 0x5b2d3123f1906a019d2f268795a856c906941ed07441e4e772ea06d74cb528a4cbd28b495d25b785835a4cb13295b196c72efc32249b4d332edc5344a148a92fe50984f7834309b832f0b843346cac1904aace6442548700af0c0a302c1965f5457449b9a77149599b413ce4d3ddd279 else 0x443493301e130e4d00c1139bd3ec4524bde2fe0ba72f24ba5764d67a2f20bb52f2cb9f2ef4bdb399cbca2ef8ffc2f18bc72f15a0e4d10bc429793462fa53504cf134b2f60c122ebd4134d0d341681d33b6c78bb02f54c034d08bea6a7941f14c140a2d282d65024b6e42393512fc5dae) else (if page < 24 then 0x301533f0738ba92e98bf32e6c1cd2e88bac5b252d34a74e504b3076703e8e6d4800b4649699f776e93454f9d2782e58b97297cbda2e4cbd72e5009a5240e782e80dd82f98b9e414ce8344e8b872f58c0f4668bd930413df2eace6e4c6508f01d8b8147b0bd36840c1b4fa0c1357f130f else 0x222e2e54bdc2ea8bdd0284ba32facbb42fb8b9a3974b8f4c78ba139ad3112f48da6306123c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x88662198866219886621988657d98866219886621988653ec88662198864e42886435588662198865173472900f41b916b31150cd2e616aa6781dfd886504355c93085aae2193b80beb886621902711448864a564c580a94faa2194c700002a10b9a2eecbad2ef17d64c604fb2f00bbf else (if page < 2 then 0x88662194cae2198866219886621988662195700f4339462191d4e21988662198864bab886621988662192e7cbba88656ac8866219886621988655be88662198866219227a2198866219886621988653c48866219886621988662198866219410221988662192ede2193c6e2194cc6219 else 0x8866219886621988662198866219886621988662198866219886621988642a35f6e2198866219409621988662192fa62198866219886446341662192ecc45f8865b29886621988662198864be12f8a2198866219886621988662195ee2219886621988662198864be8886559988651f0)) else (if page < 4 then 0x88656a988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198864bf065447872f922195f2923c2fb62198866219886621988662198864f53886621940b527b2f7e219 else (if page < 5 then 0x5f7221988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988650668865459886409934ee219 else 0x88662193948be08866219886621988662198866219886621988662198866219886621988662198864bac4b70be733fa21988662198866219886621988662198866219886621988662195ab62192f16219886621988662198866219886621988662198866219886621988662198866219))) else (if page < 9 then (if page < 7 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219436e219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198865ae34bc22198866219 else (if page < 8 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219)) else (if page < 10 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else (if page < 11 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else (if page < 14 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219)) else (if page < 16 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else (if page < 17 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219))) else (if page < 21 then (if page < 19 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else (if page < 20 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219)) else (if page < 23 then (if page < 22 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219) else (if page < 24 then 0x88662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219886621988662198866219 else 0x3a0e2198866219886621988662198866219886621988662198866219886621988662198866219)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0xc5024811400b8a0650248117140aa049022d042774109bd0425f41096d042534108fd0423b4108cd0422340040010407c03c01c00c00418204101f80e70408203f01eff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b00fc101f80ec05f0407e03b01bce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4dc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d2f094cbc223bc07e02f007ef017809c01fbc07e02f015ef01780ac04f2d088ed01680ac01bac05e02b005eb01d80bc057d80bc05600bec05a02b005eb01780b4057d80bc05a02bce037014809f380bc052027bc052027003ee02f014809fb00f8074037b807c0320179e02f00f803ef00f803c00f3c05e011007de01f008803fe011007802ed00e804401b24052019004c9014804401324032011004d2019008802648064012007,0xbf00bc10b920b630b4d0b370b210b0b0af50adf0ac90ab30a9d0a390a0a09db09ad097f0951092308f508c70899086b083d080f07ab074706e306cd0669060505a1053d0527051104e304b5048704590443041503e703b9038c035f0331030402d602a8027b024e022101f401c60199016b013e011200e500b70089005b002e0000) else (if page < 2 then (0x7f03881bc09fc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d7f40e206d016fd03681ac05bc40da06b016fd03881b40d7c40d2049014f1034819c053c40d2067024d8429f610a0d8427761097d8425b61094d8423f6108cd84223840ba059028e102f81640a3840be05d028e102f81740b3fc0be057027ff030817c03f840be04f00fff030817c09ffc0c205f02be102f815c09ffc0c205f02de102f816c09ff40c205d00efd03081740b7840b204900ce102c815c033840b2057024f10308144023c40a2049008e10288124023c40c2051024f1030814409fc40a204f024e1028813c0934f097d3819c06e02f014009e04a02353819c06e02f014009e04600769024811401364092045004e902c812408b44092045004e9028812408b640a2049022e9024811c08b64092047022e702b812408f5c09e049023d1421b8a0650228017140aa045002e281940aa045,0xae70ab90a8b0a5d0a2f0a0109d309a509770949091b08ed08bf08910863084d08370821080b07f507df07c907b3079d076f0741071306e506b70689065b062d05ff05d105a305750547051904eb04bd048f04610433040503d703a9037b034d033702d3026f0241021301e501b70189015b012d00ff00d100a3008d005e002f0000) else (0x35c16e09904bdb827c1320979f04c825c10f9e0af048823f3415a09d046e682b412208dcd04e824411b520990488226a4132089043d48244112087bf85f6fe171bf8586fe14fbf8506fe13bbf84befe12dbf84a6fe11fbf8466fe111fe077037817ff81ec0be03ffe07b037817ff81ec0ee05ffe07b03b81befa171be8586fa141be84eefa12dbe8476fa111fa07b0368177f81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aff81dc0ae037fe07703380dff81dc0ce057b88586e214fb88506e213bb884bee212db884a6e211fb88466e2111e206f0368147f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fe206f02780bff81c40de02f,0x8d208a308740845081607e707b80789075a072b06fc06e606d006ba06a4068e06780662064c06360620060a05f405c60598056a053c050e04f804e204cc04b604a0048a04740446041803ea03bc038e03600332030402d602a8027a024c02360220020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x7c83dc1ce0b7ed075833415bf20e907382a74419e0cd048f7034019e0ca063023809da20cd06282376c19a0cb045e7833419608bdb06783341979a0c504281179419a0c5022ea833418a045808304142041808304162041c105882840830106082f4083820bd05081070417a0b1020c041820bf020e082fc142041c105f82c4083820bf057827f0417e0b704fe082fc16e0afc105f82ec13f820bf05d82bf0417e0bb05bdf02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb05902680757c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b6082c4152091c105882b4153820b105782a7ac1760ab045f582ec15e0abeb05682ac117d60bb05682aeec15a0ab045f582bc15a0abaf05682ac117760af05682af9c15e0a7043f382dc15e0a7b7057829c10f6e0a9053821f9c15e0a9053db82bc1520a7c10508264123820a104e82470414209f048e0828413e099db05d827c137b609f04d822eec13e09b045ed82ec13a09bd904c825c113b209904b82575c16e09f04bdb827c12e087,0xd230cf40cc50c960c670c110be20bb30b840b550b260af70ac80a980a680a390a0909da09ab097b094c091d08ee08bf089008610832080307ad0757070106ab065505ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0xe006402400c004800867032012004e0240043f817409003f00e8021e00ba04801c0074010e005d02400c003a0086402e812004801d0043f815c09003f00b8021e00ae04801c005c010c8057024009002e0087f02b012007e0160043f015809003e00b0021e00ac04801c0058010c8056024009002c0087802a012007001400438015009003000a0021fc09003f008c021fc09e04801f803c010c804f024009001e0087f027012007e00e0043201380900240070021fc09804801f8030010fc04c02400f80180085d026012003a00c00433c18a0c10278114083c506271408901040fd81efe40f3ee077f503af781bfb40dbd606be9034f3819f7c0bfba05ddb02dec8167440a39a04dbf01fde80f6cc0675e02fad016d580aea40534e027a5012cf807e6c0372e0179500ac7803e3401b1600b89004c3801fec1d60db05dc041f20f506cc041f20f706cfc83dc1ae0b7,0xa800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905fd05b4056b052204d90490044703fe03b5039f03890373035e03490334031f030a02f502e002cb02b602a1028c02770262024d02380223020e01f901e401cf01ba01a50190017b01660151013c0127011200fd00e800d300be008f005f002f0000) else (0x7e03c013007c0380063f81c009803f0180031f80e004c01f00c0018f007002600e006000c7f033813007e0270063c019c0980380138031fc0c804c01f8090018fc06402600f804800c7803201300700240063801900980300120031e00ba04c01c0074018c805d026009003a00c7f02d813007e01b0063f016c09803e00d8031e00b604c01c006c018c805b026009003600c7f02b813007e0170063f015c09803e00b8031e00ae04c01c005c018c8057026009002e00c7f02b013007e0160063f015809803e00b0031900ac04c0120058018a804c01cc050018f005402600e002800c6402a01300480140062e815009801d00a0031fc0a304c01f8031f80a304c01f0031900a304c0120031740a304c00e80316c0a304c00d8031fc09e04c01f803c018fe07e01f80f8013fe07801f80e0013fc07801f00e0013fe06401f8090013fc06401f0090013f006401c0090013e00640180090013ce0640138090013f005d01c0074013c805d0120074013fc05b01f006c013f005b01c006c013e005b018006c013c805b012006c013c8057012005c013fc05601f0058013f005601c0058013c80540120050013fe07e02400fc07c0087f02400fc0730087f03c012007e0380043f01e009003e01c0021fc0e004801f80c0010fc07002400f80600087803801200700300043f819c09003f0138021e00ce04801c009c010e006702400c004e0087f032012007e0240043f019009003e0120021e00c804801c0090010,0x10fb10b2106910200fd70f8e0f450efc0eb30e6a0e210dd80d8f0d460cfd0cb40c6b0c220bd90b900b470afe0ab50a6c0a3009e7099e0955091908dd08a10865082907e007a40768072c06f006b40678063c060005c40588054c051004d40498045c042003e403a8035f032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 9 then (if page < 7 then (0x7f02780fc07300f7f03c013c07e038007bf01e009e03e01c003df80e004f01f00c001efe06702780fc04e00f7f032013c07e024007bf019009e03e012003de00c804f01c009001ee006402780c004800f67032013c04e024007bf017409e03e00e803de00ba04f01c007401ee005d02780c003a00f6402e813c04801d007bf816c09e03f00d803df80b604f01f006c01ef005b02780e003600f7002d813c06001b007b2016c09e02400d803dfc0ae04f01f805c01eae04f01cc05c01ef005702780e002e00f7002b813c060017007bf815809e03f00b003df80ac04f01f005801ec8056027809002c00f5702b013c02e016007bf815009e03f00a003dc00a804f018005001ec8054027809002800f5d02a013c03a014007ab815009e01700a003d580a804f00b005001efe05182780fc01ef005182780e001ef004f01c004601efc07802700f807000e7802700e607000e7e038013807c0300073c01c009c0380180039e00ce04e01c009c01cfe06402700fc04800e7e032013807c0240073c019009c0380120039c00c804e018009001cf005d02700e003a00e7002e813806001d00732017409c02400e8039fc0b604e01f806c01cfc05b02700f803600e6402d813804801b0073f815c09c03f00b8039e00ae04e01c005c01cc8057027009002e00e7f02b013807e0160072b01380730160073f015009c03e00a0039e00a804e01c005001ce005402700c002800e6402a01380480140072b015009c01600a0039e00a304e01c00396c0a304e00d8039fc0fc04c01f80f8018,0x11cb118f114610fd10b4106b10220fd90f900f470efe0eb50e6c0e230dda0d910d480cff0cb60c6d0c240be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c0840080407c8077f074306fa06b10668061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022e01e5019c0153010a00c1008500490000) else (if page < 8 then (0x3201740a802400e8051f80b605401f006c028f005b02a00e00360146402d815004801b00a2e816c0a801d00d8051fc0ae05401f805c028fc05702a00f802e0145702a00e602e0147802b815007001700a38015c0a803000b8051900ae054012005c028ba05702a007402e0147f02b015007e01600a3f01580a803e00b0051580a803980b0051900ac0540120058028fe07e028c0fc07cfe07e01f80f8023fe078028c0fc070fe07801f80e0023fc078028c0f8070fc07801f00e0023f005181cc0e1fc0e005181f80c1f80e005181f00c1e00e005181c00c1fc0c805181f8091fc0c803f0120047f80c805181f0091f80c803e0120047e00c805181c0091e00c80380120047c00c803001200479c0c80270120047fc0ba05181f8075f80ba05181f0075e00ba03800e8047900ba0518120075900ba02400e8047fc0b605181f806df80b605181f006df80b603e00d8047e00b605181c006de00b603800d8047c00b603000d8047900b6051812006d900b602400d8047fc0ae05181f805dfc0ae03f00b8047f80ae05181f005de00ae05181c005d900ae051812005d900ae02400b8047fc0ac05181f8059900ac0518120059900ac02400b0047fc0a805181f8051fc0a803f00a0047f80a805181f0051e00a805181c0051e00a803800a0047900a802400a0047580a801600a0047fc0fc04f01f80f801e,0xfb60f6d0f240edb0e920e490e000db70d7b0d320ce90ca00c570c0e0bc50b890b400b040ac80a8c0a500a1409d809a9096d093108f508b9087d0841080507c9078d0751071506d9069d0661062505e905ad0571053504f904bd04810445040903cd03910355031902dd02a10265022901ed01b10175013900fd00c1008500490000) else (0x3c019c0ae038013805dfc0c805701f809002efc06402b80f80480176402b80e604801778032015c07002400bb801900ae030012005d9c0c8057013809002efe05d02b80fc03a0177e02e815c07c01d00bae815c07301d00bbc01740ae03800e805dc00ba057018007402ec805d02b809003a0177f02d815c07e01b00bad815c07301b00bb8016c0ae03000d805d900b6057012006c02efe07e02b00fc07c0167f03c015807e03800b3f01e00ac03e01c0059e00ac03981c0059fc0ce05601f809c02cfc06702b00f804e01678033815807002700b3f81900ac03f0120059f80c805601f009002cc805601cc09002cf006402b00e004801667032015804e02400b3f01740ac03e00e8059e00ba05601c007402cc805d02b009003a0167f02d815807e01b00b3f016c0ac03e00d8059e00b605601c006c02cc805b02b00900360165d02d815803a01b00b3f815c0ac03f00b8059f80ae05601f005c02cf005702b00e002e0166402b815804801700b3f81f80a803f01f0051fc0a803f01cc051f80a803e01cc051fc0f005401f80e0028fc07802a00f80700147f038015007e03000a3f01c00a803e0180051c00a80398180051e00e005401c00c0028fe06702a00fc04e0147e033815007c02700a3c019c0a80380138051c00ce054018009c028fe06402a00fc0480147e032015007c02400a32015007302400a3c01900a80380120051c00c80540180090028ce06402a009c0480147f02e815007e01d00a3f01740a803e00e8051740a803980e8051e00ba05401c0074028,0x11be1175112c10e310a7105e10150fcc0f830f3a0efe0eb50e6c0e230dda0d9e0d550d0c0cc30c7a0c310bf50bac0b630b1a0ad10a880a4c0a0309ba0971092808df0896084d080407bb0772072906e00697064e060505c9058d054404fb04b20469042d03e4039b0352030902c00277022e01f201a90160011700ce008500490000))) else (if page < 10 then (0x1e00e006701c00c004efe07e03200fc07c0247f03200fc0730247e03200f80730247f03c019007e0380123f01e00c803e01c0091e00c803981c0091fc0e006401f80c0048fc07003200f80600247003200e60600247803801900700300123f819c0c803f0138091f80ce06401f009c048f006703200e004e0247003381900600270123f81f80ba03f01f0075fc0f005d01f80e003afc07802e80f807001d7802e80e607001d7f038017407e03000ebf01c00ba03e0180075c00ba0398180075e00e005d01c00c003afe06702e80fc04e01d7e033817407c02700ebc019c0ba0380138075c00ce05d018009c03afe06402e80fc04801d7e032017407c02400ebc01900ba0380120075c00c805d018009003ace06402e809c04801d7f03f016c07e03e00dbf81e00b603f01c006df80f005b01f00e0036f005b01cc0e0036fe07002d80fc06001b7e038016c07c03000db8016c07303000dbc01c00b6038018006dfc0ce05b01f809c036fc06702d80f804e01b78033816c07002700dbf81900b603f012006df80c805b01f0090036c805b01cc090036f006402d80e004801b70032016c06002400db381900b6027012006df80ba05b01f0074036f005d02d80e003a01b7002e816c06001d00db381740b602700e806d900ba05b0120074036fe07e02b80fc07c0177f02b80fc0730177e02b80f80730177f03c015c07e03800bbf01e00ae03e01c005dfc0e005701f80c002efc07002b80f806001778038015c07003000bbf819c0ae03f013805df80ce05701f009c02e,0x11b11168111f10e310a7105e10150fd90f900f470f0b0ec20e790e300de70d9e0d550d0c0cc30c870c3e0bf50bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d080407c8077f073606fa06b10668061f05d6058d0544050804bf0476042d03e4039b0352030902c00277023b01ff01b6016d012400db009200490000) else (if page < 11 then (0xe606be6067f605b00dfb02f816ee816c037ec0ba05bba05b025f702b805ef815c02fdc0be057b205700bf702c815ee815408b640aa045a201900a804c0240114009f408203d8203d00ec101e80b6080f40770407201982039014c101c80dfa8096500afa015f404bd4073c80973012fa033e4067d80dc067680a404b5808fa01900ae6013d804ea013d803c017580340173803c00f7007801ee009003f802400f1401a0058a009002cc017d00e5bbb0db3fc0fc03f01f00e7fc0fc07801f80f8070fc07801f00e6070fe07e03800fc07c0307f03800fc0730307e03800f80730307f03c01c007e0380183f01e00e003e01c00c1e00e003981c00c1fc0fc06701f80f804efe07803380fc0700277e03c019c07c038013bc019c073038013bf81c00ce03f018009df80e006701f00c004e,0x980096c09580937091608f508d408b3089208710850082f080e07ed07cc077507540733071206f106d006af068e067a066706540641062d061a060705f405e105c105a1058e056f055c054a0538051904f904d904ba049b047d045c043b0429041103f903bd0374033802ef02b30277022e01e501a90160011700ce009200490000) else (0x4001fc0f407603081780b005001f00830416209e03800b005001ec105882780e002e014007ae008003881b00d00500186f02f814009f04d025b0417604101dd1024811408604275832c157de0eb055fd83bc1d7f60ed075f7839c14fd20e7053f903a81cc0e405175839fec1be0dbd906b825f7c1b20d7f206d03581a8092c105e82770417a0adc105e82efe41820b9f5052d28257d416766095b3052dd82dc1675a0a9052d3828e941473a09904ad5826c1175608f045e3825c10f4e097043d3823c10f2e08f043e3822410f2e089043d1822e8c10ff40ea055e6033f6073ee073ea073f606b015ef03580afd81bc0d7ec0da06bce047013f7033809f7819c04fdc0de067d2067013e9033811fb81a40cfbc0d2067ca045012f503281176819408ba40ca045,0x92f08b2085c080607af0766073706fb06d906b7069506730651062f05f305de05bc059a0578053c051a04f804d604b4049f048a04750460044b0429040703f203dd03bb0399037703550333031102ef02cd02ab029602810260024c02380224021001ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x1c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce0275a82bf8270039cf8e2a0e603372c38b83980cdcb0e060e403271637683900c9c08db20da02d6ec36183680b5b68d620d402a6d835783500a95f8aaa09200972d07803a80e006aeac74107801c3ab1cb41d406ae8071707501ab9f1c541d406aaa808a0420028009a20cba0c802476a3a083c80e5d5c1e4072ed60fe03f76b07e01f38a1bb7811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315feaa02181080060025f810007f03d01d809e03edc0608274134099bf02000fe07d037017807c03bbe04700fe07d03080ec04001d00d5f80fe07d03d01c40bc03e017d000e206102080f80780290107303581900c70437702f81600af053023b3813c090047822810d1e02c815c07c02000f806b881b80d806102f01600a004101680823c05e02d80f807602000f805ae008003881b00c204f01800bebc144092048823c109e80c105d82dc148094f2077839019e0af0516782bc1440920478212ec14409f04d82181090106082780f0070030007ac008003081780b80500104041820ae03e01e00c002ef206f835019e09f0494b80dc03e01800bc054026,0xe410e0f0dc30d910d5f0d2d0cfb0cc90c970c650c330c010bcf0b9d0b6b0b2c0afa0ac80a960a640a2509f309c1099c09770952093a0922090a08f208da08c208aa0892087a0862084a0832081a080207ea07ab0754071806b4064305df057b053f04f604ad045603da0376031202c90280023701ee01a5014e00f700a000570000) else (if page < 14 then (0x1e40ee07202f81600af054828812408e04271417603bee05f02c015e09b045d1027c1240910478213f019009c024010407b9e0a204f824811e0849d02e807c03b01c80a8035d00dda06a0330193811ac7141520a204902441140899701b807c03701800bc054029ec05d82c015a0a2049023010d6004001840b004f024808003f74014409e011007bb817c0b005782a811d5500140060026f033817c0b705882ac14009f04d02423006102480e0032014008f7037819e0cd063023809d55019c08404001c40dc05e027812408e04501f00c004001f00258010006102f01700920450107003380d4066032018009d7c04001f40e806c02e00f3ab1c0c0d40660324b00e206501e00c005a02afc07203781a80cc06402700b804536037819c07c03801b80c802d2e03700f806002f011df010007d03d01c40ca03cbf02000fe07d037017807601fbf02000fe07303700fae208003e81e80e203b01780b65807103280ec05e02ddd86afaa808402780bc01e004f2073039019a0c105d82b41520a2f007203501a40cc06402400a00450007d03d01d00e206e03601a0078030b601c00da06a03201300594a035016809c04c025c001fc0f407602f00f804001f00d005b901c40da066016808802400a0030013c81da0e606682b41459a0ad051024811a086aa8084027807c01e004b805802a414808f043e782881240910478213901a80cc06402d01580a80220097203501980c8022009002800c004bd81c80d4066032008a9607203501980c80229581c80d4066032008a4e07203501980c80228d81c80d4066032008a1a07203501980c8022e405a02b015004401200500180096d03901680ac0540095040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eae8169c144022,0x14c9143f141c13d3138a134112f812a11262124a11f41190112d10c9108a1041100f0f920f3b0ee50e170db30d5d0d060cc70c700c010b9d0b530afc0a980a4e09ea09a00988093c08cc085d07e00789073f06c2064605fd05b40568051f04d6046703f803ae0364031a02d00286023c01cd0183012c00fa00c80096006400320000) else (0x5f810007f03d01a40ce03ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e02600743009801c0080034014004b002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492803400e006002901200225003801800a404c0240044b00d803c01800b404800cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c00800320140044700b803c01000740340148801400600200088030011da0cd06282c01400910476e02f014009d04d02537017809d04d02501199c0ae048023c1140868c016004001900b0023701780a004e8250119d00b805802a414c0888003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c5f010007d03d01b00b9f40de06e036c19409abd01f80f606a02d00eb801b20d606a03201312803400c00520260045f02c015e0aa053023bb817c0b005782a814da00b0050024411c088d0058028012208e0464001f20f40740360171bc0be050027c12c08ede05f028013e09a0475c02c01520a60520223a01700b00548298149e00e907303901900a8ec05e02c015a0aa0467602f01600ad05202336018209d04c8223c81de0e907202afb01820ad0548232aa007c02200f0026db06d02480afd00e072803901a80c803701800b40520120050020009c505b80dfa01bb40e206f03200bed8120036008554017807c01e004,0x134f12f812a1124a11f3119c114510ee109710400fe90f920f3b0ee40e8d0e360ddf0d880d310cda0c830c2c0bd50b7e0b270ad00a790a2309da0991094808fe08b5086c082207d8078f074506fc06b20669061f05d6058d054404fb04b10468041f03d6038d034402fb02b20276023a01fe01bf018d017500dd00ba006e003f0000))) else (if page < 16 then (0x68606401235883581a805602a71607203800c8060fe07802f81600af051eec08c01840b40370100064011c08d5e118030816806e02000c8022aa022810c084e805c02a4146091e060a3e820fc05181f3811abc0b405602a702357835c0b4054e806ed051eec009f0235785801a808003e81840bc054028012408a020d600ce057013805d6105d02000fa07a02e00f807602ae203040834003e81c408203e01480838a0c105b82c815e0a604b5f010007d03601840aa03c9401a00ca03801800a404d280388194070030014809a3005801b808003e0190044b00fa07101d80bc05a029f607382f816e0b205480da5004901c00c0052026012440092030010004401c00cb881d80bc05802b811802d4102500a803400e006002ec007f03e818409e01d008d800fe071030816009e020bf01fc0fa07602f01040777003f81f40e205001780b6fc07f03b01c40c204f01f640314150090044821af808003e81e80b8033e805c02c01520a4043cb00d803c01800b40477c03f81f40e206501de803041520990488233b019a0c105682a413b6e0b005482901320878c016008201d00c8023781820b704f826411d820b705782a815208ec104f826412c0940444680b401e00e006c0152a03500e805c02b0054980cc036014009c00dcc0ae054029c10dc80ac0540294109fc0fc07d83a81b50007f03d01b80bc04101f00f00700300106803341600a905102801240910474780bc03e01b808003e01a00cf141e40e606682bc15609204358010006102f013c09202000cc600d204902280e004001900a5f010007d03d015408a03cb002000c205c02b81400412e03700f806002f013002ef807d03d01d00e2061016c3009802c00e004001a004,0x13b713921353131412cb126511f211c01184116c113a10fb10bc1097107f0fd80f990f280f050eae0e570e000da90d520cfb0ca40c4e0bf70ba00b490af20a9b0a4409ed0996093f08f608ac0863081907cf0786073d06f406aa0661061805cf0585053b04f104b50479043d03b3034302df027b021701b3015c010500ae00570000) else (if page < 17 then (0x13605b00f8070037013004fa01bb40fe06f032013f5783c80e406a033019004400a0030012d008803c01c00d802800c004aa802f008803c009abc1c006002d01580a9b60cd05d828013a099f907903681b209904944009e04501800b4040011002f6a357808e2005002780c005a020008802e5c04f01f00ec06002f016809b811abc027c08d5e073ed4703ee06f034019e0ca0570288124090046821009d5e0a204f824811e084e060e403901a80cc064e046af32e85801a80c804001f40c205e02a014008a0209d02e80fe05d02d80f807803b01976a03901a80cc06402d01580a96004001fc0c20570248080023da8d5e07203501980c9ac40b405602a57028813c09203f81840be0540176b103f81840be054fe07e03e4146090fe07e03041760b7051dd02b814607f02080fff01e00c105802b4147fc0fc06082f81760a3ee06082bc14608e020eaf07f028c0e206f0324780b604f01f00ec04001f00770235781840be054027c001c40dc061028013c092045018008003e009e820fe05181faa014604c02400a3d817c0b805b828e3c06102d80f807602000f803ba016e0a90518247811abc2f80fc04001fc0fa07403081580771e03f818407c02000f806801d7c04001fc0fa06c02e00eefc08003f81cc0bc03ed805b827c13a0999401c40ca03801800a4011d00e2a0a303881bc05fab82e00ce06402b810007103400c37601680ac054d620d702d0153a003800d406603201831b02d815c03601771407201932f8320091a2419c04ebf00ac0165f805400a357033809db081a8054db60da02d65c05d00eb1a02d806d8d015c02e,0x128d123611ea116a110810c9107d10340feb0f870f620efe0e9a0e750e500e380da10d580d0c0c580be70b810b1d0ad10a9f0a2f09f009b4096b092208d90890084707fb0797074b06b406820646060a05a6056a04dd0479042203d8039c034502f902860254022201d601970172014d0128010300de00b90094006f004a00250000) else (0x1e40e606682f015a0a90510247e41ce0b705802a4149a00ad054828814009f0490247b51d00d5e17c04001f40e206a033017007974014409c00e702357955023006102d015006e02000c803c015c08d0e0ce03f817c0a9f20f206d035016e0a004c82501252e03881b807c03701780a805355004e00d00500271a02b815803b015d7e0480042f811c04001f40b603b0100076e803041440a104900780397481820a20508078038018ba00c1051028412401c00c5d0060828814209200f0063901c00da06a033019009802c0116b0067028813c09203f81840bf0007f03e81cc0dc05c01f00f38019c0ae03f81c40de060f9079033c17c0bb05c028814009f04c8258125fc0f004f02700fe07d03981c00c203bd620e00305c0100071037019c092030008eaf07001fc0be054027d5403e81b00c205001e00c005a024010007402355022005002480c005a02000f8047341780b005682a81497004001fc0e206c02780c0023e40e607203341760b00568290145c08d5e07f030817c0a9c007d03881840920380100074032011eac7030b802000fa0710370190092030008f5638185c00fe07d03881900a00490187203201680ac054026012008a01200275638181fc0e206f03274037681f40da066016f141e009e038013009001ee046af0b0038010007d038814009e045010007758197438a04c0246ae0e2813009174014409800c5f010007d03981b0079da8d5e071037819009fbb42f80f2078038010007d03d01c00d406601e0077811abc2f80e004001fc0fa05a02b00eefc0f007002000fe07303800f803ff20f205d82dc13e09d04c824ae915541e00a204f02480e001eed46af03e81c40da066cb80ec05480e805c02c9400e00600290118023a01abc2fc07f03e81900a804f02080eefc08003f81f40dc05b02780fac008003f81840ae0500100067b5169c14405a02b0152c008003e81840aa05001000679f1bb6fc08003f81f40dc05e01d80bfab1c0caa812e05701b80c803e01d80c005e00e0027b02ec1700b7053027c06dda8d5e06a0330193f019c07c03501980c804e,0x17f1178e174516e2165516231589153d14cd1469142a13eb13c61362130912b0125711fe118f112910c610700fd90f5c0f370ed30e870ded0d7a0d310ccd0c5d0c110b940b070a870a0b09bf0973091c08820843081107df0795074906a2062205b1054e04e8049c045004060386032202be0272020e01f6019200eb009500560000)))) else (if page < 21 then (if page < 19 then (0x1b80c104e8264119e40e4067830417c0af0548288124084b804a01e008003e81c409204502080e006002d014e683141820a9051028013e09904902441099e0cd06082a4144099049024410918088012408a04101800b404001d00c8047a005f81fc0e004001fc0fa064030015009e03ef005402000e206e024811408203e01e00c005202000cf903b81c80c105f02bc1520a20490238109a00cd06082a41440a0049024411de00ae051024812007000f803c009cf8e2a06f02780bfab1c0c2e00f004001fc0fa0710280114082030016cb00d804501e00c005a005eac7030a081fc0fa071032012408a04101800740337004001fc0fa071024811408202f016c001c40d804902280e006002d0100074032011fe07903381900ac051027812409004001f80fa071032013809203c01800b40417e42e00f206702b810007f03e81c40dc06402a013c09204501f00c0040011aa80fc06702b012008404001f00e206e032017809e04902280c00580200025540a7824010808003881b809e04902280c0040011e7c715035019a5007102480e006002d0148066000f907903901b00c105f02dc15e0a9051024811c084e805540a7038019c06e03201800bc054028013c09200e0025540a7044019c06e028013c0920450180080022004aa80ce04202000e206e03601780a004f02280c005a02000880133810007103701b00bc050027812408a030016808002200ee800e003881bc0c8060027f003781820a804f82380c003601400629c12e08f03380e406e02f01500a004f024810405e02000f8013c00fa071028012408203001680a4011e00b604c01c00820398003e41ec0e806402e01600a904c02401098d01ec0be05c02c812c036e283e41e6041b002000c205e02c012404001188013c0920300178080032011ce06402400e20610288042aa04401fc0c805702b013c07e02800c005c020008d54088024010805002480c005e02000e8044009550220090042014009203001780b40400110025f81e00e004f02000fe07303800fa3c11004801fc0e407103081680ac05402480f8076030011008003e012008803ae00f004001c40dc0610248104053d5cd0e17e079033810007f01f5f81e00ce04001fc0e607001f7f033815c07e03881bc0d4064e806ed03f81bc0c802fbf02000fe071033817807c037d620f00385c0100071037019c0c20490187903c014409e04901c00d4066032007b5881a80cc064be02b813808003e81cc0c203c0174b80e206e01f00dc05e0290074001fc0fa07303701b007c03c8003881b80d806801b80bc052024c705702a014fd5cd63ac40272c03e81c407602f0168093ab1c0c0fa071036819aaa046013003801800a404c02000c805802800a,0x1f0d1ed11e541daf1d251cb51c2a1b901adf1a5519e519751936188f183817911713167c157d1488139312ec12ba125611a410e3103c0f6e0eb00e570dda0d0e0c910c480bbd0b640b340ad00a6c0a16096f08d5083b07ca06ca065905f3058f052c04e0047c045703f30376034402d3026f020c019c016d0155013d00e6009a0000) else (if page < 20 then (0x2e9027813801e00e5d204e0260038018ed406a033019002769c1f80c803e0122aa83f015c07c01755507f02b80fc02ee7e0fc07801f00e1d041e00a803800a2c01520a304c8247a083c015c0700175d0057024005c010e806082b41520a6ba00a20480042e8028813c01eba00a204e00725807203881a80cc03c01800b4054022009002800c004eac7032aa04b80e206e03200f807603001780380097e07f02000fe07d03701900bc05401f00dc044012ee068033417c0b0057828814009204882125e08003881b809204501c00c0052024f206a033c1820be051027c13a09204255408802100a004f02280c004001100455409701b80ce03e01d80c005e00e0024001fc0e206702f014007c030017803a000fa07a03a01840b805802800f0041bc0d705f02ec1440a004f82381097c09602000fa07103781ac06002d8003f81c40d605e02800f806002bd006682c01440a004c824812208eba04001e808203b01b80c0054020bf02000fe07d035817809e03e8801c40c2030010004401c008b002000fe06102c012403e011bf02000fe07d03380ec06e02fbf02000fe07d03b01b807c03bb001f40e206102c014004001db002000fa06102f016004001d9701b808203e01780a802200ee406a03300a404a012005001ae008003881b80a004902080a6c008003f81840b004f0248083f81d80e206102c013c07c0208f017807602000f805801d1002800b404001100700225807d03580ec06002d0124b00e206b01d80c005a024fe06702e815c04e02080fff815c09e048010407e010fe06702b813c04e02080ff601900b8054028013209404802136c17c0bc05d82c815403ae706f034019e0ca047013a220f005702700e006e02c010407c030015006401c008fe07e03c81e00ce06402e815c0a204f027013009204802100d4068032015009204502080f806002a0100060018004d860fe07e03c80f805f027807fe41ea0f2072033417c0bc05c02dc1600af056828806dc507e03e41e00cd06082b00c004101800833418a0c105802a41440a0049024411c088f905f02ec16e0b005782a414409f049021006dfc0f007002f81600a303000bb60114078030016808002200e002f4007001fc0de06403000bfab1abc1fc0e407002000fe07d03881900c0054027812407c030b802000e206e036012408a030,0x1a9e1a5f1a2019e119a21963192418e518a6186a182b17ec17b0177e174c171a166815c1151c14921414139713171297121a119d112d10bc104c0fdc0f6c0f080ea40e400ddc0d780d140cb00c4c0bea0b860b220ac00a690a1209bb0964090e08b8086207f2079c07460694052004ba0409037e02f4025d01fa018b013200640000) else (0x155022004f02480c005a020008d54088014009e02d0148080023fc0fa06102f01540a003b0104780fe06102080dc03e01900744009e04902080a40400110074b80e206701f00dc06002f01579035019e0be050027c13408ebe04b00fa07a038810405a02a8c018409203801b807c032014b082000fa07a02e008003a01af206b03341760a004e8246c008003081700ae01f00cdd22aa83c01300920380062aa83c81e00e004901c00c10007c83c81ce0d805b82a71b15541e00ae04901c005d0007d03d019406002d0157803380e006a033019009d7c03f81f40e807103580f3f81c007e03501980c80609600f005e02d01200440172e03f819c06e03001780ab5815541fc0ce04901f809d2802480dc06002f0148092fc07f03e81b80bc04101ddc00fa07103701a00a0030b801fc0e206c034010405f7c04001fc0fa07403600ef6011006c03001700780123c06102780f803e016008df010007d03601840b603b9601b008202f01680900191c030815407602000f8076000e206e02480a404c011b801f40e2068028010405b5541f80e004901f00c15541fc0a204e01f80395541f809e04901f003d5541fc0ac04901f8059abc1c007f02f815003f5541fc0a204f01f803d5541f80ac05101f005955419009e049012003dd60cd05802b414808b8c015c09202000c801eaa83f814409803f0062aa83f819009203f0122aa83f81c00a203f0183e41ae0bb05b827c06dc08d5e06102f815003f18030815406e01f00cdf00fe07d0308154077f80f006082b41460919601f40ca03001680aa300580208074032016be02000fa07a03280b63807d02a808003a01aeb06682ec1600ad0466682ec13e09d04cf3f07f03f00fc07ce7e0fe07801f80e1d041e00900380042e9027812001e0085a7064027809001e,0x1499143313cd136b130712a3123f11dc1178111410b0105a10030faa0f510efa0ea10e4b0df50d9e0d480cf10c9a0c410bea0b930b3c0ae50a8e0a3a09e3098c093508de0888083107e50799074d070106b50669061d05d10588053e04f204a6045a041103c5037b033102e8029e0254020a01c00177013b00fc00bd007e003f0000))) else (if page < 23 then (if page < 22 then (0x3b51abc0fe07103781935885f810007f03e81b80c805e02b80fbf81f20de06d83501900c105f02b81580a004f824809004101f80bb5783f80e206f03200bec0024812002f00f804801e004fc05d02700f804101ef703ac1820be05782b411dabc1fc071037819009fc541fc0fc03e01c40de04ffe06702b80e206f03200bf9f1c540fe06f017f1507f03f00f807103780bf9f1c540e206f017d0416c07f038819c07c03801b80c00534007e0320158080038812008203e01800a40414103401240700300148080032016fe06402e813c04802080fff819009e024010407e03bfe06402e815c04802080fff81900ae024010407e03be283e41e40d405f02f01760b705702b013e09204500ebe41ee0f2072035017c0bc05d82dc15e0a204900eb4419a0c506082b41530007f037017808203e01d80e006002f010007c01dfc0c8057027809004101fe402b813c07f024010407fc0c1e00e607201c00cc064eac70307303900cc064fe071030816009e04101e00e006002f01044018209d04d026412c030010006002200efe07e03b01d40be05e02ec1600ad05500ebf010007f03e81d00e203b01780b40497408003d010407603701800bc05a020aa811004802100a004901780b4040011e0617e0be03c80fe07d038817807c03be046af0b001fc0fa06102f01400400198003f81e80c2057028012407c03701075638185c010007d03881b80a004901870231a85f817407f03e81b80c2054020ee02f00f806002f013008003e0160075701b80a003e01800bc05a020008802eaa044010805002480c004001d008803a000e206e03601400780300168090019550220084028012406002d010004401de40d406782f815e0a004f82681258409e03e018007c02c0110070023ab1c0c2f807f03e81d00e206601dd5404001c40ca05001e00e005a029ed46af0b802000fa0710278124061f40b603e01e00ec05402000e8066000fa07a02a80f004001d00a0032000fa06c03081780b605001d8082000fa07403081780b605001d80838813c07c02f015008002200e00477039c17c0bb05802bc12408e0424001f40f407403881b80a002d008ed833417c0bb05802b415403acf06683041520a204f8248123100278124060029010007c023e40d606a03341760a004e8232fc08003f81f40c204f01d80befc03e41ce0b805b82c015a028be04b010007d03580ec06002dbe02000fe07d032811407803b,0x1baa1b5e1ade1a0619ba1954190b18b51869181017ba177b172216e3166515cd155c150614b0145a1404135212ae126511c1116b111510bc10700fe70f5c0ed20e550dd80d580cd80c580bdb0b5b0adb0a5f09e2096208e5086507f50786071306a0062d05be054e04de046e03ff038f031f02bc025901f50192012e00c800640000) else (0xe8017e05f02e016e0a604001fc0fa06e03301900bc04101f00dbc81e00d406082f814409204201fc0e006f032013805e01e00e554088014009203001780a40400110027400bf038010007f03e81b80c806002f015007df20f0070036419a0c806082f816e0ae04901fc0e004101fff03c81c00cd064030417c0a8051024810007e03e81c40b0050024010407c020ed46af0b802000fa071037014006002f014ff03f01c00810388107f816c0ae03f01c40de06401b7f03f01f20f006683201820b605702a012408003f01c40c004902080f8060020e046af0bf058010007f03701840bc05802280f806e020a003f01dc0c806082bc11c08003e01c409004101f00c0052020d6208003f81f40dc06102f016008a04101f00dc060020d6207f03e81c40dc06102f016008a04101f00c0052020fe07e03e41e00c105f02bc147e40e4070030417c0af056828812408403f81c40de0640307e03c81e00c505702a00fe07c03881840b0049022810407c0370180083b51abc1e007f03881900c205802a01240820290107f03c81e00cd064030417c0b605702a013e09203f81f40e206102c010407c03701800838a14107f03c819a0c806082f816c0ae04f824810007f03e81c40c205802400f807803801b80c0052020e285f02c00f206683201820be057027c12408003f81f40e2066030816009003c0170082fc1700b003f81e40f0066830417c0ae054027c12407f03e81c40c2058024810407c030010740376850416c08003f81c40bc03e01c00dc06002f014ff03c81e00cd064030416c0ae054027812407f03e81c40c205802080f806e0300107142fc17c0b003c819a0c806082b813c08003f81f40e206102c012007c02e01057027812407f030817c0a802ef207803341900c105f02d815c0a804f82480fe07d03881840b004101f00d8060020fe07e03c81e00e006683201820be05b02b815009e04901fc0e205802080f806c0300107903341900c105d82d815c0a805101fc0fa07103081780b004101f00d8060020d906b82f814009f0477f02e816c09e03f010407ff80f206403141740b604001fc0e206102c01140740360180083f81f80f907803341820be05b02bc12406002080e806c030010007bf81740b605701f808203ffc079032018a0b605702000fe071030816008a04101f80c0041fc0b6057027808203ffe07002d815c06002080ff1b02d815c07f02080fe800fc06402e815c0ac05401fc0fa071024010407c0300107f03801900ba05702a00fa076038818009004101f0083e81c40dc050024810407c0290107c83901b60c105f02ec16e0a204f8258083fc0fc05d02b80f804101ffe02e815c07f03e010407fb60c105f02dc13e0990477f03801740ae03f018008203fe283e41e40cd05f02ec16e0ad051027c12c092f003e81c40dc061024810407c0290107f03c01c00db06282f81780b205702b015009e04e022c0fa07403881840b0049022810407c03a0180083f81900ba05702a013c07d03b01c40c204802080f8074020fe07e02b813c07c02080feb81580a8051027812407f03e81c40c205802a012408203f01800836c19a0c104e8264123b60c105f02f01760b20550107e81c409204101f00c005202601000476c1820be05e02ec1640ad0458106000fe07d03b01840b005001f00ec04001fba04001e808203e01d80c004001f00e8033b81bc0d006783281820ae051024812008d0420107f81f80ba03e010407e01ffe07802e81580a804f02400fa071024810407e030fe05d02b813c04101ffe03e41e00e10608104060020e807303041700b605702b41520a4,0x28fc282e276326e32649258b248c23ff23b62353225421a020d420201f6c1f091e4b1d661cbf1ba61a58193e181717631657155714f413e812cf11d01187113110660f8e0f380e6d0e240dce0d820cc30c120ba30b190ac30a6d0a1709b4091c089f07520694063e0566051d04ba043e03ce034402ba021601c0011c00d300700000)) else (if page < 24 then (0xa083c81e00cd06082f815c09204001fc0fa07603a01c00c204902080f8076020e284001fc0f9078036019a0bc05c02c815c09203f81c008203ff004001c40d6061024810407c0300148080011fc0fc07903c01cc0cd06082bc14808003f01f00e2061024810407c03001480835783f81f80c806082f815e09204202000fe07c03881bc0c204802080f8060029010702357850410007f03881b80c204902280c00415501fc0fc078033418208003f01f00e2061024810407c03001780a4041e008003881b80d0061024810407c0300148080011da81e00ba04001fc0e206e03201840a8049022810407c0300148083c0100071037018409204101f00f0052020e2a0fe07e02b80fe07c03881bc0c9ac438a17c04001fc0fa07103501980ac03ceac6af0be03f010007f03e81d00e206603081580772c03e81c407803001680a80537c06402b013808003e81e80e80710308120079b00c806082e016e0a8051025012404801400780312802280e00600290130017b51abc2e008003e81c40d405002280c005e029e285f81900ba05702000fe07603881840a804c02400f8075c08cba0d406402000fa06102a014008a04101b80c004001ff506d82f81760a004f8238075c507903b81cc0cd05f02dc1600af049023bac19a0c105782b4149fc0fc06082f815c0a303f010407ffc0f206683181820ae051027c12407e03881bc0d4064020eaf0bf05f01f80f204001fc0fa07403881840b205601f00f0077f80f206683201820be05b02a013c09204001fc0fa071030816009204101f00c0050020a8051027810007f03e81d80c205802a014007c03b0140083f81f80f907a83c019a0c105f02bc12406002080e806c030010007bf81f80f207803341900c105f02d815c0a804f82480fe07d03881840b004902080f8060020f205b02b815008003f81f40e2064028012408203e01800b8050020f2078035819a0c505702a013c09204001fc0fa07603a01c40c2049022810407c0300107902b815009e04902000fe07d03881900c205802a012406002e0140082aa058023c0fe078033418208003f01f40e006102c015009203e017808003e004fe06683201600ad050024810807e03881840a2048e8071709403f81c00cd06082c015e0ad03f01c40d406403000dc060029ed41700b004d82500fc078033c19a0c105b02c015c0a8050024810007d03881840b004902080f806e0300148082e00fe05702a010007e03e81c40c80610248114060028a003f816c0a804001f80fa07102080f8060020b805802500fe07e03c019a0c105802b814009e04902000fc07d03881840b004902080f807003601800a4041d0038a17e0be03c01900c105f82dc10007f03e81c00c204c02400f005fd0426c0f207802d815c07001f00e006e029f207802d80fe070030817c0a8036dd807f02f815003ff80f207002e816c0a804001fc0f8071032018009204502080f8060020d5e17e0be05801e40cd06402e816c0b0057828012408404001fc0fa07103081780b0048022810407c020d5e17e0be03c80fe07d03881780b405402080f8076037a0032016c0a804001f40e204802080f8060020d5e0f207003201740a804f02000fe07d038818009004502080f8041c08bf217e05d02b80fe07d03881840a8041e285f82e016007902b810007f03e81c40c2058028013009003e01800a4041d58e0617004001f40e205002280c005e029bf038015c08003f81cc0e206001f7560b8038015c0a804001fc0fa07103201800a004902080c3c81c80e005702a014408003f81f40e2064030015009204502080f806002000f8044009bb00c205f02a007fc016c0a80380104073fc0f2078038019a0c105f02dc15e0ad051024810007f03e81c00c004902080e0060020e283e41c00de06c83501900c105d82dc13e08ee046af0b002000fe06102c014008a020fc078038010207f0380106fc16007903c01a80c105f02b812408404001fc0fa07003201840b0054028013807c020dd807f030817c0a9d00d5e17e04001fc0fa06e03201780a803e,0x2dfc2cfc2c302b992a9a298b28f128092765268a2600258d2500245923f5235d22b9226221c8210920481fe51f5a1f111ea11de31d151bfc1b3e1a6619401868174f166a156814c413dc127211c011280fcd0ee50e580de80da90cc40b740ac00a28094d08c007cd074006cf060e04f504b6046d035402bc023c01e600cc008d0000) else (0x1c00d906b03501900b704f825fc81e00e406282e815c0a804f024810007f03e81d00e206102c012408a04101f00c0050020a083f81e40f0066830417c0ae05402480fe07d03881840b004902080f80600208083f81e40f0066830415c09203f81f40e2061024810407c0300148083f01f20f6078036419a0c806082f81780b705802b81500a004902000fe07d038818009204101f00c0041e40e006683201780b005702b41500a2050024810808003f81f40e2064030016009204502080f80700300100013c81c00cd06402f01600ae05682a01440a0049021010007f03e81c40c806002c012408a04101f00c0052020fe07e03e41e00d906683201820b705702a012407f03e81c409204101f80c0041e008003f81c40c205802781240820290104001fc0fc07c83c019a0c806082a012404101800839f1c540fe06102f010407c03c01b80c005e02901055409604a00fa06502280f007003001680a7a0058010007f03e81c80e006f03501980c806102a012408a02e0110082fc17c07903c01c00d406082f814409204202000fe07d03981c007dd00d5e17e0be05802500d404001fc0fa07403201840a804902280f80780300148083a01bb42fc12e078036c1900be05e02c810007f03e81d80e006a032012007c03001780a7a01abc2fc08003f81f40dc064030815007d6009b04a01e40f006a02d815c0a804001fc0fa07003081640a804902280f807003001063405b02b8150027e046af0b0035010007f03e81840a80500248114041e40f005d02b80fe07003781a80c803a,0x11d51172104c0f4c0e660d190bb20a58095908cf082a078306f6060e05350426030a027d01630124007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1557 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8750 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x102500100008000008080000000000000000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8751 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8751 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8751 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8751 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8751 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8751 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8751 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8751 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8751 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8751 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8751 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8751 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8751 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8751 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8751 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8751 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8751 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8751 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8751 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8751 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8751 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8751 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8751 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8751 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 21, refAt (1536+i.val)<8751 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1557) : refAt i<8751 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8751, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1557) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8751, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1557
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb930131c098c061706a30185c07e406170175039340b2e101a02cb831d80b2e0c7e02cb832180b2e0c8e02cb835e80b2e0cfe02cb820f80b2e0ca602cb83ee80b2e049a02cb812780b2e00fa02cb82b080b2e03da02cb80f480b2e13ae02cb837a80b2e0c0602cb818580b2e128a02cb82ac80b2e12c600668102c0404040b0a310102c1b14040b07010102c057c13bd020383ed8080e183a0203808f8080e02c6020380488080e172e0203832982e52030f018500c3c1f74030f070700c3c305c030f01db00c3c079c030f01e100c3c0794030f024b00c3c093c030f024d00c3c07b4030f01eb00c3c07a4030f093900c3c017c030f006100c3c0154030f01870101c080c040b03990102c2b3c040b0adb0102c287c040b05c70102c176c040b018f0102c2cb4040b01c50102c0604040b05e10102c17cc040b0b11057d4080e00aa020380308080e00be020383ee8080e0e0e020381278080e049a020380f68080e03d6020380f48080e12720203803d8080e00fa020380f98080e1086020382e38080e0406020581a080816143e020582ed80816162a020580c780816165a020580e2808160302020582f0808160be6020582dd81c82040705c70101c02a4040707dd0101c09340407024f0101c01ec040700550101c01840407005f0101c1c1c040701ed0101c07a4040709390101c174c040702030102c0704040b01bf0102c16dc040b05f30102c1e6c040b05e70102c1ce4040b05d10102c06ac040b02050165c2c640597034b0165c02641281020582f9808160b8e0205850f808160c16020582ed808160392020582dd82f5a035701ab04634080e0b8e020380548080e0fba020381268080e049e0203803d8080e00aa020380308080e00be020380f58080e03d20203849c8080e03fe020381008080e0bca020382ed8080e040e0203858a8080e038a020380d68080e031e020381a58080e16320203804c8250203e700a900f9c200403e7068300f9c11b403e7064500f9c194c03e7064900f9c1bbc03e7084d00f9c22ec03e7012300f9c1dd403e706d700f9c02c403e700b704284061e0fba018783838061e03b6018780f08061e03ca018781278061e049a018780f68061e03d2018785818061e1272018784c78061e1312018781a98061e08d20187850f8061e1646018782e38061e0bb6018780c08061e162205f280c2c1f74030b070700c2c305c030b01db00c2c079c030b01e100c2c0794030b024b00c2c093c030b024d00c2c07b4030b01eb00c2c07a4030b0b0300c2c24e4030b05d300c2c08c4030b020300c2c0814030b083300c2c0b2c030b05dd00c2c0dbc030b018700c2c0fac030b010100c2c0d14030b01f300c2c171c030b01c100c2c06fc030b05df00c2c16dc030b05db00c2c1cc4030b05f300c2c061406cb0b1101b2c1e640c210345811b80d16018e0345806180d16068a0365820480d9618520365837a81c8a03e703ff00f9c04bc03e7081300f9c190403e7063d00f9c1a1403e7056100f9c293c03e7079500f9c058403e7016700f9c150c03e7055900f9c1dcc03e709b700f9c012403e708ab00f9c08d403e7030900f9c085c0c55018782e98061e0fba0187849c8061e06de018781188061e0e0e018781278061e049a018780f68061e03d2018781168061e0fb60187803a8061e01c20187808f8061e028a018780b18061e0f82018785cd8061e015e018781b28061e169e018780f98061e0202018782e38061a06cb05d301b2c20cc06cb07dd01b2c1c1c06cb024f01b2c093406cb01ed01b2c07a406cb0c2901b2c06fc06cb01bb01b2c172c06cb05b501b2c1cc406cb0b4501b2c1bd406cb06f9013e407ce0fba01f38116807ce046201f383ed807ce01c201f381b7807ce02c601f3808f807ce173601f383e0807ce028a01f3803c807ce00ea01f38039807ce0e0e01f382b0807ce049e01f38126807ce03da01f380f4807ce169e01f38080807ce030e01f382e4807ce044e01f380f980d9606ca05e98402817a6018e05e985b2822ba03e7010100f9c1f3c03e7062900f9c30ac03e700c700f9c088403e708c701a64061e015e018781178061e1066018780e08061e037e0187810e8061e1216018782ef8061e0b6e018783bc8061e0bb6018783988061e0be6018783cd8061e0422018780c3807ce03e605e982f481e8e0e5207a380fb824ca06df022d01b7c22b406df083301b7c1c1c06df024f01b7c093406df01ed01b7c07a406df08d101b7c11d406df03bf01b7c102c06df02b101b7c22bc06df010101b7c155c06df07db01b7c18fc06df007101b7c01d406df063b01b7c18dc06df068101b7c18c406df066501b7c1e8c06df05c701b7c070406df01bf01b7c087406df0c2901b7c2f7c06df077901b7c1c0406dd07a3820581e8e0fb607a380b181e8e028a07a3835e81e8e0cfe07a382b081e8e100a07a385cf81e8e025e07a3855d81e8e185207a383c481e8e046e07a3846681e8e0e4607a3837a8138a0bbb0acf02eec2b6c0bbb0c2902eec171c037d02cb860b80b2e03b602cb82e980b2e040602cb841980b2e046202cb83ee80b2e0e0e02cb82b080b2e03ce02cb80f080b2e03ca02cb812580b2e049e02cb812680b2e03da02cb80f480b2e160602cb849c80b2e183602cb861080b2e184602cb861280b2e00ce02cb82a580b2e059605dd82fa817760b8e05dd80e081776037e05dd82ef817760b6e05dd8614817760bb605dd8398817760be605dd84398177616220b1e8165c1584059707dd0165c24e4059702310165c3094059700670165c15640597054b0165c150c059705d30165c20cc059707070165c093c0597024d0165c07b4059701eb0165c07a405970c270165c30a4059701bf0165c06ec059705cb0165c2d54059705b50165c1cc4059702cb02eec17740f47012f03d1c17dc0f4702170024416d60fba05b5849c816d6049e05b58438816d6164e05b583d1816d60df205b582da81ee21857012f002542d5602c20b55808e82d5601be0b548614c177c1851) (ReplayFast.packedGroup 3 0x3458393809fa061705c70185c076c061701e10185c1f740617024f0185c0934061701eb0185c07a4061709390185c07fc061702010185c1794061705db0185c06b4162902cb820580b2e0fb602cb80b180b2e028a02cb803680b2e08ea02cb808080b2e045a02cb83ee80b2e115a02cb82b080b2e049e02cb812680b2e03da02cb80f480b2e166202cb826180b2e173e02cb809780b2e149e02cb83c480b2e119a02cb82b680b2e09c602cb843a80b2e13ae02cb847380c9a04c707dd0131c093c04c7024d0131c07b404c701eb0131c01ec04c7007d0131c01fc04c702030131c203404c7041f0131c18ec04c706530131c18fc04c706430131c191c04c709830131c105404c702cb0131c0d1c04c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b1820580ac609da02b1815880d160d7a0345808080d160c7e034582ab80d160fb60345832980d160cfe0345831d80d1600e20345803a80d16023e0345831b80d1617320345834080d16045e0345831880d160cca0345816580d160b8e0345818580d160382034580df80d16043a034582db80d160ef2034585ef80d160d520345810880d1610ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b180f080ac603ca02b1812580ac6045a02b1858180ac6127202b1812680ac60ba602b1846880ac6131e02b1842280ac604c602b1845680ac608ea02b1845780ac6077e) (ReplayFast.packedGroup 0 0x2b180c380ac60fba02b1838380ac6182e02b180ed80ac603ce))))))
def a0 : List (Nat × Nat) := [(194,0x1fc0fc07c83c01b20cd064030416e0ae05402480fe07d0388104060020), (195,0x1fc0fc07c83c019a0c806082dc15c0a804901fc0fa07102080fc060020), (213,0x3341780bb05802b414808b), (249,0x7902e815c08003f81f40e2064030815009204501d00c005c020), (257,0x1e40e006683201780b005702b41500a2050024810808003f81f40e2064030012408a04101f00c0052020), (258,0x7563819abcaa80e004001fc0fa071032015007c03b01800bc03e004), (305,0x1fc0f207003341900c105f02f01600ae05682a01440a004902000fe07d038818009204101f00d8060020), (344,0x1fc0fc07c83c019a0c806082dc15c0a804901fc0fa0710300104060020), (357,0xfe079038019a0c806082f81740ae054028812408003f81f40e2060024010407c020), (389,0x4041f20f706683041760b70568288124041), (1450,0x13b07f03c81e00cd06082f815c0a804f82480fe07d03881840b004902080f8060020), (1556,0x3801b20d406402dc13e097), (1557,0x13a05d01fc0fa03e01e00ec06402a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33f812580cfe0fba033f812780cfe049a033f80f680cfe045a033f801480cfe1086033f819f80d060ace034182b280d060fae034185a780d06158e034183b880d060ee60341807880d06045e0341805780d06018e0341812e80d06069a034181b680d0602ea0341835181c9a067f05c7019fc17d4067f07db019fc058c067f0075019fc1f74067f0707019fc076c067f01e1019fc092c067f022d019fc0824067f0307019fc0404067f0625019fc1d94067f0249019fc0914067f01c7019fc0704067f0221019fc08740c01030783ed80c1e02c60307841380c1e0ca6030780a280c1e01c2030782ab80c1e0ac20307811680c1e0fba0307812680c1e1002030785a780c1e0c7e0307845780c1e0dde0307810680c1e0eca030783ca80c1e0ad20307809682142041b01450106c047c041b00f90106c22dc041b09030106c1614041b05810106c1b4c041b00d102fc400a60fb6002980b1800a6115a00298126800a6060e0029801480836041a033f808080cfe0fde033f81da80cfe118206288183c0514060f00e10183c1584060f05670183c1594060f0a190183c1e24060f07730183c05341639020d83ed8083602c6020d8126808360052020d8080808360412020d8444808360eca020d831280836100a020d809680836115e020d85b2808360ad208508104c031c0413084d0104c2794041308af0104c18dc0413063f031d400a602c6002980a2800a61002002985a6800a608ce0029831f800a6157600298377822ba002702b10009c061c00270c170009c076c0027024b0009c1f740027024f0009c0934002701e90009c24e40027007b0009c02a400270c230009c20340027063b0009c18fc002706430009c191c002700130014c1fbc005308430014c2e740053016706014004e0fba0013849c8004e182e001381588004e030e001386118004e030a001383838004e03b6001380f38004e03c2001380f28004e0496001381278004e049a001380f68004e03d6001380f48004e0ba6001380148004e0bea001382e38004e00260209850f808260bb60209858a80826031e0209859680826038a020980c0808260bc2020982f9808260b7607208009c171c0027080d0009c18ec0027063f0009c190c002706470009c02a40027007f0009c01f40027007b0009c1584002701ed0009c07a4002702090009c0404002702d10009c0c1c002701c10009c06fc0027021d0009c16dc002702150009c17cc0027079b0009c0834002702390009c179c002707390009c1744002701ab0009c004c067f0169019fc048c067f0149019fc1b0c067f0c03019fc296c067f065303684004e0202001384068004e0c760013831f8004e0c86001383238004e1302001384b08004e01d60013819f8004e0706001381f18004e018e0013843d8004e00260ab08183c0914060f020105e040b46015202d182b080b460a9602d182d080b4600ce02d1832980b46023e02d1855a82fd20413080d0104c02a4041306890104c2d34041303f10104c2efc041306410104c194c041300b10104c1914041306490104c1bbc041308510104c22dc041308bb0104c04b40413016903b1400a60fba0029849c800a6182e00298158800a6030e00298611800a6101a0029831d800a6015200298126800a6049e0029803e800a600f6002980c2800a60e0e002980ed800a603ce002980f0800a603ca00298125800a603d6002982e9800a6068200298014808260d06020981f48082608060209832280826020202098329808260c920209837780826109a0209845d8082602d20209857e808260ec602098096821420053080d0014c18ec0053063f0014c190c005306470014c02a4005307dd0014c09340053024f0014c01f40053007b0014c1584005301e90014c24e4005305d30014c0d0c005303450014c0404005300290104c025c041300b10104c1d6c0413011f0104c05a4041301490104c019c0413054b05e6400a60fba00298126800a6049e0029803d800a600fa002981a2800a6025e0029810c800a601520029803f800a60e0e002982b0800a6184a002985aa800a600ce002982a1800a60a92002982a5800a60ab200298615800a6009200298560800a6139e00298110800a60a7a002980148082600560209810b80826046a0209805b808260172020983d08082610f20209810480b4605a2030782e480c1e0b960307846380c1e0e9203068168c070405a301bf0168c1e6c05a3017d0168c08e405a302d1034a40d16101a0345805480d160d12034581f880d160c820345832980d160c8a0345832480d160dde0345842680d16116e0345845d80d1602d20a4e81a1c04bc0687080d01a1c02a40687056101a1c09140687020101a1c0d0c068b064901a2c1914068b064101a2c18f4068b068901a2c1a14068b010101a2c26ec068b016301a2c059c068b016901a2c019c068b0a4d01a2c1564068b009701a2c22ac068b09b901a2c209411ed0343842680d0e0ffa03438058817fa0683080d01a0c18ec068300a901a0c01f40683007b01a0c15840683034101a1c04040687034301a2c0d14068f05a301a3c0914068f065301a3c0d1c069705cd01a5c1ce40697023b01a5c1c6c0697075b01a5c08e40697011f01a5c05a40697014901a5c019c06970ab301a5c152c15450347803d80d1e00fa034781a080d1e0202034781a180d1e101a0347831d80d1e0c7e0347832180d1e0c8e0347805480d1e0382034780df80d1e0b6e034783cd80d1e0472034782f380d1e0e720347812180d1e184e0347804b80d1e0162034783ad80d1e02920be681a1c20340687063b01a1c02a40687068301a1c100c0687034301a3c1914068f065301a3c031c068f064901a3c1bbc068f08bb01a3c05a4068f0afd01a3c1d8c068f012d042840d160152034585e480d1613760345804b80d1602d2075a81a0c2034068300a901a0c1a2406830b4d01a0c0fc4068303e901a0c0d04068b064101a2c194c068b064501a2c1924068b06ef01a2c22dc068b08bb01a2c05a40d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34380a280d0e023e0343803c80d0e045a0343845680d0e0ffe034382b080d0e049e0343812680d0e03da034380f480d0e06820343808080d0e068a0343844480d0e0686034783f782302068b07db01a2c058c068b055701a2c1584068b024d01a2c2014068b0bdb01a2c22bc068b084d01a2c1e54068b0b6501a2c04b4068b0569042840d0e02020343836180d0e0ca60343809780d0e11120343854380d0e11820343842680d0e17320343833c80d0e019a0343837a80d0e0f6e0343853980d0e042e004881a0c058c0683014501a0c20040683046701a0c18fc068308af01a0c1bbc0683084d055d40cfe0fb6033f80b180cfe028a033f807080cfe0aae033f82b080cfe03b6033f80f380cfe03ca) (ReplayFast.packedGroup 2 0x1a1c1f6c0687014501a1c03840687056101a1c093c0687024d01a1c07b40687034301a2c159c068b056501a2c2864068b07d701a2c1f04068b077101a2c0ed4068b00f101a2c1304068b022f01a2c02bc068b044101a2c1bd4068b027501a2c05d40e4d034383ed80d0e02c6))))
def a1 : List (Nat × Nat) := [(9,0x1fc0fc07c83c019a0c806082dc15c0a804901fc0fa0710248104060020), (20,0x1c507f03c81900ba05702a013c09204001fc0fa071030813009004101f00c0052020), (260,0x1c505102780fe06102f8150098048), (262,0x756381850410007f03e81c40de06102c8114078030), (360,0x1abc1e408003f81f40ea071037018409204502080f8060020), (387,0x7903341900c1057027810007f03e81c40c205e02a012008203e01800b8052020), (415,0x4041fc0fc07903341900c105c02dc15c0a804f02480fe07d038818409004101f00c0052020), (416,0x7142820f206402e815c07f03e81c40c2054026012007c02e), (417,0x38a0f2066832017c0ba05802b814009f04902000fe07d038818409004101f00c0052020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298030800a600aa002981cd800a606aa00298235800a60b8e0029850f800a60bb60029858a800a6031e00298596800a6038a002980c0800a60bc2002982f9800a60b7607208009c305c002701db0009c079c002701e50009c092c0027022d0009c2c0c002707dd0009c24e40027024f0009c0934002700130014c04fc005301850014c061c005308130014c2e84005306410014c0514005301630014c18f4005300290101c2034040703eb0101c20d4040703f90101c1a140407063b0101c18fc040708af0101c033c040700c70101c2134040709e50101c159416b500cf80808033e0ac200cf81268033e0c4a00cf83b28033e123a00cf85b38033e025600cf82b482fa2005307dd0014c09340053024f0014c04fc00530ba10014c058c0053011f0014c08b4005308ad0014c080c005301010014c1b0c005306530014c00a4019f08430067c098c019f02b10067c1594019f02a10067c2304019f00cf05cc40ac60aae02b185d080ac60ac202b183ee80ac616b20b4a8150c040405430ba10150c01d4054306c90150c155c054301630150c01dc054300710150c1894054307650150c04b4054302a10158c006c0563087f0158c1f4c13b902a1811680a860fba02a1840180a86168e02a1831f80a860ad202a18428822ba04c707dd0131c093404c7024f0131c04fc04c702630150c159405430b5105a44098e0fba026381268098e049e0263809f8098e1742026380b18098e0406026380808098e0d860263803a8098e0d92026382ab8098e00ee026380388098e045a026381048098e0c4a026383b28098e0256026380968098e04c602a1857280a86003602a1809480a8610fe02a183e981a8204c7022d0131c1f7404c708030131c2d2404c7063f0131c15a404c708510457400a6045a002981a1800a2040705570101c2e84040701630101c05140407011f0101c204c040706410101c15840407022d0101c1f740407024d0101c2004040708170101c11e4040702a10101c0e5c0407063f0101c2b94040706530101c22bc040706ef0101c240c040707d70101c2134040703070101c2d6c0407020d0101c1d740407058104ee4061e0ac2018780ed8061e0496018783ee8061e049e018781268061e00f60187803e8061e0152018786118061e101a018785e18061e0202018780c38080e012e020380588080e149a0203808f8080e02d2020380338080e0aaa020383458080e0c82020383228080e0c92020384268080e10a20203809681892030f0bc505e5406160fba0185812680616049e0185849c8061616060185860b8061604960185800980616027e018580ed8061603ce018580f08061603ca018580f580616045a018584c780616108a018580c28061e115a0187823a8061e0816018782768061e1742018782508061e05960187835e8061e02020187800d8061e0aae018783298061e00e20187803a8061e15ca018782fa8061e0cfe018783e98061e0dd6018785648061e0442018782f18061e151e018784638061e0f2e018782e48071a030b056100c2c1f74030b024f00c2c0934030b01ed00c2c01f4030b007f00c2c098c030b020300c2c1554030b03ed00c2c019c030b0c1f00c2c0404030b011f00c2c025c030b00910526404fe00be013f802d804fe166a013f859b804fe08be013f8231804fe0c82013f859d804fe00f6013f803e804fe0152013f8329804fe0c8a013f8058804fe0c92013f8428804fe0dde013f8426804fe016e013f845d804fe024606d68009c305c002701db0009c079c002701e10009c07940027024b0009c1f740027024f0009c0934002701ed0009c07ac002701e90009c08b4002709390009c174c002707070009c0614002701870009c0ac400270013009fc204c027f0641009fc18f4027f033f009fc0fac027f0835009fc103c027f0685009fc194c027f0345009fc2794027f013f01a5c17d4069705c701a5c287c069705db01a5c2c540697018f01a5c2cb4069701c501a5c0604069705e101a5c17cc069705bb0390404fe045a013f841a804fe1026013f8320804fe0c7a013f8342804fe07d6013f8207804fe0ca6013f81a2804fe13ca013f83ee804fe101a013f831d804fe0c7e013f8457804fe049e013f8126804fe03da013f80f4804fe07fe013f81a5804fe0186013f8426804fe0812013f850c804fe13ae013f837a804fe027e0353818480d4e14e60353810b8283a069703ff01a5c04bc069703eb01a5c04040697022d01a5c20d40697056101a5c22240697079501a5c058c0697016101a5c150c0697055901a5c2ccc06970c2b01a5c2f840697022101a5c173c118d0345808080d16045a0345841a80d160fba0345838380d160ac20345812780d16049a034580f680d16018e034581a280d2e0bea034b82e380d2e068e034b80b180d2e02b2034b80b380d2e02d6034b803380d2e0a96034b81a580d4e0ace035382b281dca0697056101a5c296c069705f501a5c08b4069707dd01a5c20340697063b01a5c18fc069708af01a5c1bbc0697024f01a5c0934069701eb01a5c07a40697066901a5c0d2c06a706c701a9c1dec06a7078301a9c19c406a700b701a9c0f8406a7065f01a9c201c06a701ad058a40d2e018e034b812480d2e025a034b80e280d2e10a2034b840380d2e042e034b80c480d2e0c36034b84db80c22068f05c701a3c1d8c068f076501a3c0924068f024501a3c0714068f01c701a3c0704068f01bf01a3c16f4068f05b702f940d160ac2034581ff80d16025e0345844480d160f2a034580b080d1602d6034582a180d160a96034582ac80d160092034583bd80d16059a0345810b80d1600320345811a80d160c560308819fc1f74067f0707019fc076c067f01e7019fc0784067f01e5019fc092c067f024f019fc0934067f01ed019fc07ac067f01e9019fc24e4067f05d3019fc0cfc068b034301a2c17d4068b084301a2c171c068b0a1f01a2c176c068b0b1501a2c063c068b0b2d01a2c0714068b018101a2c1784068b05f301a2c16ec0e41) (ReplayFast.packedGroup 3 0x18784f68061e1002018783858061e0c7e018783218061e0c8e018786068061e1806018782a98061e012a0187804981daa030b056100c2c076c030b01e700c2c092c030b07dd00c2c093c030b024d00c2c07b4030b01e900c2c13ac030b048500c2c1074030b03cd00c2c1434030b007b00c2c01f4030b055700c2c194c030b006700c2c1984030b006b00c2c058c030b070b00c2c2614030b097300c2c2de4030b067f00c2c13fc030b023700c2c2ea4030b060900c2c275c030b06f500c2c0cc4030b07a700c2c1c8c030b02f900c2c0854030b053b00c2c1e2c15c1002983ee800a60e0e002980ed800a603ce002980f0800a6049e00298126800a603da002980f5800a603d20029849c800a600be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33800e800ce181a003385bf800ce0c8e00338083800ce123e003380198098e006e026383218098e11ba026383498098e0d36026383f28098e1492026383be8098e0f02026383588098e1366026384028098e0492026383e28098e0b8e0263810b80712040700990101c025c040700b10101c1cbc0407081d0101c08740407001f0101c247c16fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x33836b800ce016e0033805c800ce04060033849b800ce0eea003384d7800ce012a00338049800ce112e003383b5800ce0e5e003382a9800ce0a7e0033810e800ce003e) (ReplayFast.packedGroup 0 0xce0ac2003382ab800ce00ce003380b1800ce028a00338070800ce00e2))))))
def a2 : List (Nat × Nat) := [(9,0x7f03f01f20f006683201820ae05402480fe07d0388104060020), (20,0x8083e41e00cd06082dc15c09203f81c008203f), (25,0xe800d405f02f01700b704001fc0fa07203801900c205e02a013009204502080f806c03001780a4040004), (103,0x35887142fc17c04001fc0fa071030817808203e01b80c005e020), (159,0xfe07e03c81c00c806282d815c08003f81f40e204502080fc060020), (194,0x10107f03c81e00e006683201820b705702a012407f03e81e00e006002080f8060020), (195,0x5f82f816009403c01a80ae04001fc0fa07003201840a804902280f807803801800b8052020), (419,0xbf02f81780bb05c02dc14409204202000fe06e02f00f8074036)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18583838061603b6018580f0806160496018580f68061603d60185849c806160ba6018582ab8061617da018584d88061617de018582a6806160ab6018580b480616022e01858421806160b8e018581a3806160d86018583e58061617060185832a80616043a0185800f806160cde01858290806160382018580ff819ca029b00a900a6c193c029b086300a6c2004029b039d00a6c0fcc029b063f00a6c2fb4029b09b100a6c2fbc029b064300a6c156c029b016900a6c0d1c029b08c10323400fe0fba003f8383800fe049e003f8126800fe03da003f80f4800fe1606003f849c800fe0ba6003f84c7800fe090e003f8277800fe0842003f8080800fe00f6003f82ab800fe01d2003f8049800fe0a9a003f801f8053602b6014d80b4805360ed6014d804a826c20127064f0049c218c0127067f0049c1af4012704ef0049c1084012700e90049c155c012703cf0049c25c4012700670049c0bec0127011f0049c26c40127081f0049c08bc012700ad0049c0a3c012706a304e3400fe0c9e003f8431800fe0cfe003f835e800fe0c8e003f8321800fe0c7e003f831d800fe0c6e003f81e7800fe0abe003f82ad800fe0666003f8402800fe02ee003f81a3800fe1512003f85d4800fe143e09e48019c1f74006707070019c193c006708630019c093c0067024d0019c07a4006709390019c091c0067005f0019c2c6c00670b2b0019c00a4006706050019c2004006703f30019c11ec00670a1f0019c18fc0067007b0019c01f4006705db0019c190c006702330019c191c006707eb0019c02c416b90013860b8004e03b6001380f38004e03c2001380f28004e0496001381168004e0fba0013849c8004e049e001381268004e0ac200138009800ce123600338324800ce0c8a00338320800ce0066003f85c7800fe166a003f8033800fe00d6003f8038800fe00ea003f803b800fe01c2003f80a2800fe02c6003f80c2800fe0126003f8206800fe115a003f8159800fe0786003f81e0800fe08ee003f8251800fe115e003f835e800fe175a003f800d800fe0c7e003f85ef800fe0c76003f831b800fe0d02003f8318800fe0cca003f8101800fe123e003f80c3800fe0f0a003f83bc800fe0ace003f82b2800fe0f12003f8370800fe0ee6003f80a6800fe0a5a003e8101c16040fa90187835e8061e123e0c088049c07b4012701e90049c01ec0127007d0049c301c012709af0049c2e140127022f0049c02ac012700950049c024c030f01870101c080c04c703890131c105c04c702650131c1a8c04c707270131c271c04c701730131c0b3c04c7030d0131c14ec0ea1020383b58080e0e5e020382a88080e0036020383a88080e0756020382558080e0e06020381718080e0d4609c680c3c061c07dd0185848d806160c9201858322806160c820185859a80616171e01858581806160fba0185849c80616049e018581268061609d6018584c780616090a0185820e8061609620185803e80616175a01858528806160036018584c28061604360185830080616044208c68019c004c006705610019c305c006701db0019c07840067024b0019c1f740067024f0019c0934006701e90019c08b400670b030019c24e4006702470019c1c1c006700290019c0614006700330101c1034040708ad0101c13cc040704770101c155c040706bd0101c194c040700670101c1984040700710101c01cc040700750101c0514040701630101c1c2c040702030131c02f404c700c10131c031c04c708c10131c228c04c703710131c020404c707890131c131404c7012b0131c053404c705c70131c287c04c70c0b02ed4080e0566020381e18080e07820203848d8080e045a020383ee8080e115e0203831f8080e0c760203831b8080e0d02020383188080e0cca0203849c8080e09e6020383298080e0cc2020384568080e0d7a020382ab8080e0e0e020382b08080e03b6020380f08080e0496020381278080e049a020380f68080e0ba6020380a98080e098a020382e38080e068e0203848f8080e0b0e020382c08080e1826020383b78080e08920203810e8080e061601c080a9c2a0402a7091f0444400ce0052003382b0800ce03ce003380f2800ce0496003383ee800ce049e00338126800ce03da003380f4800ce00f60033803e800ce0066015384068054e07de015381c48054e13e20153831d8054e0e160153831f8054e0c86015383238054e0d7a015384608054e123e015385c08054e02c6015380b38054e00ce015386018054e0ab2015381178054e0146015380558054e059e0153820b8054e04ca015383518271a006707dd0019c09340067024f0019c01fc0067007d0019c01ec006700290019c1c1c006705610019c076c006701e70019c07840067024b0019c07b4006701eb0019c07a40067022d0019c2c0c006709390019c174c006705570019c019c006700710019c0384006701450019c058c006701870019c080c0067003300a9c08dc02a701530131c210c04c705c70131c287c04c705db0131c063c04c70b2d0131c2c5404c707210131c060404c706f50131c1be404c705bb03a24054e0fba015381268054e049e0153803d8054e1706015380618054e046e015380b18054e028a015380368054e00fa015380ed8054e03ce015381258054e03da015380f48054e02a6026383618098e0ca6026383308098e0e16026383f38098e1812026385598098e0c8e026384058098e0c76026383218098e13ae0263837a8098e0c6e026384028098e0e420263847b8098e042e062680a9c1f7402a7024d00a9c093c02a7007b00a9c2e0c02a7007d00a9c076c02a7024b00a9c041c02a7091f00a9c054c04c70c010131c198404c70bff0131c16840ca5003382b0800ce0aae00338033800ce02c600338413800ce00660263832981982040705610101c155c040700670101c058c0407092b0101c194c040706610101c1c2c040700330101c031c040708c10101c0ce40407033b0101c191c040706e50101c190c040706370101c18fc0c75) (ReplayFast.packedGroup 3 0x3c70150c0d1c098d0185835e8061602720185809b806160fd60185809281bc2029b07dd00a6c1c1c029b064f00a6c218c029b01db00a6c0784029b024b00a6c093c029b024d00a6c07b4029b01eb00a6c24e4029b05d300a6c01ec029b007d00a6c02a4029b081500a6c2fac029b014d00c2c06140543080d0150c10a40543038b0150c18ec054306550150c18fc054306430150c191c054308c10150c0994054301670150c05a405430b890150c025c0eb50265831f809960c8602658323809960d7a02658377809960c9202658322809960ec6026583b28099604c60265809c80996026e026583f580996024a06f08131c0d1c0d0501858054806160fba0185812680616049e0185803e8061600f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1570165c057c05970ae30165c188c0597054f0165c156c059706f70165c131c059701770165c171c0597030b0165c2a24059701c10165c06fc0597021d0165c08540597017f0165c1e1405970901017840ac6020202b1832780ac610c602b183b180ac60eca02b1815080ac60ab602b180c280ac600ce02b182c180ac60b0202b1808f8292a0543) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f900abc18c402af066500abc155c02af03c700abc1f7402af070700abc076c02af01e700abc092c02af024f00abc093402af01e900abc24e402af05d300abc058c02af) (ReplayFast.packedGroup 0 0xabc0ad402af))))))
def a3 : List (Nat × Nat) := [(9,0x3f81f80f907803341900c105702a012407f03e8104060020), (25,0x10107f03f01f20f006683201820b705702a012407f03e010407e020), (31,0x3f01f20f006683201820be05e02dc1600ae054028012408003f81f00e206002080f8060020), (73,0x1f80f007003341900b005702a014009204202000f8071037018008a04101f00f0060020), (166,0x8083f81f80f907803341820b705702a012407f03e01c40c204902080f8060020), (169,0x3a01bb42fc17c04001fc0fa05e02280f007602f), (171,0xbf84041f80f906683201820b704901f00e206e030812008203e01800bc052020), (194,0x7403811abc0fe07b03b81900a803b), (195,0x1d00d5e17e04001fc0fa064030815007c02f), (257,0x4a00ca04501c00c0052026), (305,0x65e31a85f817c0bc05c02dc14409204202000fe06e02f00f8074036), (306,0x1d00e046350bf02f81780b805b828812408404001fc0dc06402f015007c036), (336,0x2fc0fc06402f81780b805b824810808003f81f00dc05e02400f8074036), (344,0xe806af0bf03f01900be05e02e016e09204202000fe07c03881780a8048022810407c03801b00c005e020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b80c08056e0c160804809ac093c026b024d009ac07b4026b01eb009ac183c026b060d001f4024e01d2009380548024e0dae009383ba8024e016e0093804c8024e0162009384a08024e0e5e009384288024e043a009383248024e0c8a009380418024e0c76009383418024e0b8e0093856a80702010706370041c203c010709e50041c26440065004781278011e049a004780f68011e04820047807f8011e01e60047807c8011e122a0047801f8011e10be004783068011e13ca0047833c8011e0c6e004783218011e0c7e063a801fc2f54007f01a1030f400f60fba003d8383800f603b6003d85b1800f603c2003d80f2800f6049e003d8126800f603da003d80f5800f603d2003d8581800f61272003d82e9800f6131e003d85e3800f60066003d81b3800f60b8e003d856a800f6034a003d80e0800f6162a003d80e3800f6033e003d83cb800f60bd6003d835481ba20067085f0019c00cc007b05e5001ec0684007b01ff001ec187c007b01bb001ec1cb4007b0713001ec30a40e71003380fe800ce035200338396800ce0e32003380cf81aa200270c170009c092c002707dd0009c093c0027024d0009c07ac00270b030009c004c0067064f0019c218c006706ef0019c1924006706450019c190400670033001ec2cd4007b003f001ec13d4007b050f001ec0f54007b0519001ec27cc007b0425001ec0ae4007b048b001ec2e3c007b04bb001ec01ec007b007d001ec01fc007b088b001ec006c007b0815001ec2e0c007b0aeb001ec3054007b0545001ec1534007b0a51001ec056c007b003d0023c011c010707630041c1d94010706eb0041c1e14010707790041c0114010701270041c167c0107052d034f400fe0026003f8327800fe10c6003f8377800fe0c92003f8322800fe0c82003f8019800fe166a003f860b800fe03b6003f80f3800fe03c2003f80f2800fe0496003f83ee800fe049e003f8126800fe03da003f80f5800fe03d2003f8116800fe1606003f849c800fe007e008380498020e115a008382088020e08f60083815a8020e09f2008384fc8020e094e0083835e8020e0caa008383188020e0cca0083809a8020e0ace008382b28020e010200838041807c60cde01f180f880b3e0ab602cf82ae80b3e0dee02cf826380b3e089a02cf80bb80b3e141a02cf832e80b3e05c602cf83b980b3e02ce02ce8171c0f1c05c700c70171c030c05c703730171c275c09cd02cf808080b3e0ee602cf83b180b3e01ba02cf82cf823ba03e3052100f8c129c03e3001b00f8c040403e3055700f8c019c03e30ac700f8c01d403e300e100f8c2b9403e30b5300f8c139c03e3091100f8c1e1403e3077100f8c19cc03e3023700f8c084403e3065900f8c08bc03e301f104cc404d6094e0135800d804d60c9e0135827c804d60caa01358080804d60aae0135835e804d6078e01358431804d61182013585a9804d615c601358311804d60a9a013582ad804d60dee01358263804d602ee01358506804d61512013582f2804d60fd20135811c804d6059601358378804d6026a02cf83b180b3e02b602cf80af80b3e17be02cf83b480b3e122202cf83c280b3e0a5206e08165c160c0597058104864024e0c9e009384318024e0dde009383248024e0c8a009383208024e166a009383ee8024e049e009381268024e03d60093803d8024e00fa009380548024e102a009385f58024e012602cb840680b2e07fa02cb831d80b2e16be02cb831f80b2e012e02cb805880b2e0c8602cb83ad80b2e0c8e02cb80b480b2e024602cb846080b2e0fd602cb83b180b2e0aea06d68049c1f740127024d0049c093c012701eb0049c01f4012708150049c2fac012700930165c02a40597007b0165c193c059708630165c1bbc059706490165c1914059706410165c2cd4059700e90165c2fbc059709b10165c2fb405970bf10165c045c0597054d0165c157c059700990165c002405970a510165c0c7405970b490165c282c05c9009383278024e10c6009383778024e0c92009383228024e0c820093859a8024e07e60093840b8024e01d2009385af8024e01320bf0801fc193c007f0863001fc1bbc007f0649001fc1914007f0641001fc2cd4007f07dd001fc093c007f024d001fc07b4007f0b03001fc263c007f0487001fc13bc007f0421001fc12d4007f0101001fc155c007f00e9001fc006c007f0093001fc28f4007f054d001fc0a3c007f09d9001fc2434007f0175001fc23bc007f023f001fc08840e3100338009800ce182e003380ed800ce03ce003380f0800ce03ca00338125800ce0fba00338127800ce049a003380f6800ce03d600338581800ce0ba600338383800ce0066003f801f80b2e09ea02cb828780b2e13e602cb821280b2e07ae02cb824580b2e00f602cb803e80b2e0aae02cb840a80b2e15d602cb80ab80b2e02c602cb80ad80b2e00ce02cb82a680b2e0ab602cb82ae80b2e0f9602cb826e80b2e08b202cb810e80b2e0b8e02cb81858070202af09f300abc222c02af0b8300abc0f5c02af076300abc1d9402af014d00abc019c02af055b00abc0d1c09b9014d84f9805361116014d85c18053607ae014d80358053601c2014d836b805360aea014d840e805360162014d842a805360ae2014d84d7805360eea014d8149805360a0e014d811780536012a014d835180536138e014d83a180bfa007f0c17001fc004c007f0033001fc1f74007f0707001fc193c007f01db001fc079c007f01e1001fc0794007f024b001fc093c007f024d001fc07b4007f01e9001fc08b4007f0939001fc174c007f003f00a6c053402af08ad00abc104402af047b00abc13e402af03c700abc155c02af010100abc195402af01570165c0ac4059705670165c1594059702cb0167c08dc059f00c70167c030c059f03730167c139c059f06f50167c275c059f07a70167c1c8c059f06f70167c0cac059f02f10167c0854059f00670167c01ac142502cb815080b2e0ee602cb82ad80b2e01c200668158c193c056308630158c23040561) (ReplayFast.packedGroup 3 0x53100adc02e402b7008703bb4024e1272009380d08024e026a009383838024e049e009381268024e03da009380f58024e03d20093803d8024e00fa009380ad8024e008e009380498067a0343070700d0c093c0343024d00d0c07b4034301eb00d0c07a4034305c700d0c2b54034301bf00d0c0704034305b700d0c0684035305f300d4c17940353078f00d4c071c035301c900d4c17b40df5019f84068067e0c76019f80548067e0d06019f82018067e0c8a019f83298067e0c92019f83778067e1176019f80918067e0dae019f83ba8067e016e019f805882142012709270049c045c0127012300494056e046e015b80618056e109a015b846d8056e0cf2015b842f8056e0e42015b83918056e0c86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c100adc0ffc02b702ab00adc0ecc02b7068300adc1bbc02b7090900adc029c02b700ff00adc030c02b7063b00adc18dc02b7008300adc1a0402b700f100adc14fc02b7096700adc18c402b7061900adc2aac02b7011100adc045c02b7011900adc048c02b7066500adc159402b7052700adc29f402b70c1300adc2f9402b7060700adc158c02b7) (ReplayFast.packedGroup 1 0x12709390049c0684012708050049c04d4012707070049c093c0127024d0049c07b4012701eb0049c07a40127022d0049c024c02b7081300adc22bc02b7))))
def a4 : List (Nat × Nat) := [(9,0x1fc0fc07c83c019a0c806082b815009203f8104060020), (25,0x7c83d01e40e4070035019a0c805f02f01700b705802bc15a0a204f8248108036), (30,0x10107f03f01f20f006683201820b705782480c004101d00c004001e), (31,0x38a0f2077033417c0b705802bc12408e), (35,0x38a0f206682f816e0b0057828812407f03881bc0c801e), (65,0x2fc03e41e40e4070035019a0c805f02f01700b705802bc14409204200d805801e), (73,0xe283e41e00e0066832017c0bc05c02dc1600af054028814009204001fc0fa071030810407803a01c00c004001e), (154,0x38a0f2067833417c0b705802bc144092), (166,0x5041f80f006682c014009204202000fe07c03d81dc0e006102a012408a020), (171,0x5f81f80f006682f81780b805b82c014009204202000fe07c03801b80c2054024811408203e01c00d8060020), (207,0xf205d02a010007f03e81c40c806102f015009204501d00c0050020), (208,0x38a0f9079033417c0bc05d82e016e0b0057828812403a), (344,0xe806af0bf03f01900be05e02e016e09204202000fe07c03881840a8048022810407c03801b00c005e020), (357,0x8003881b80ca04501b80bc052024)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93803e8024e16c2009380498055e0352015780ab8067e10be019f82108067e174e019f82ab8067e1362019f80d28067e022e019f84638067e0e5a019f810d8067e043a07ca80adc183c02b7060d00adc187c02b706e300adc2bcc02b701a700adc179402b701a302f94055e0126015a801ec0184007b0055001ec016c167d0033860b800ce03b600338009800ce16c6003380f3800ce03c2003380f2800ce049600338116800ce1606003383ee800ce127200338126800ce0ba60033809a800ce007a003380f8800ce0066015780cf8055e02ae02fb820680bee115a02fb827980bee09ea02fb826280bee09ca02fb82ab80bee0d7a02fb832980bee0ac202fb809780bee018602fb803380bee0cc202fb83ca80bee028a02fb8540821f202af07dd00abc04d402af070700abc093c02af024d00abc07b402af01eb00abc01ec02af007d00abc205402af02fb00abc141c02af04dd00abc27cc02af042500abc156c02af055700abc019c02af016300abc055c061301090184c041412a902fb83ee80bee049a02fb812780bee00fa02fb803d80bee026a02fb80f680bee03d202fb82b080bee05f60309818380c2600ce030982ab80c26101a030984f880c26082e0309831d80c260e160309805180c2601860309831f80c2615660309832180c2602ce030983f18191a060f01450183c058c060f0c0f0183c194c060f06610183c3024060f06470183c202c060f06430183c030c060f0629040240bee0ac202fb83ee80bee049a02fb812780bee00fa02fb803d80bee123602fb809a80bee03da02fb80f480bee048202fb801f80bee10be02fb830980bee11b602fb817c80bee00ce02fb82ab80bee101a02fb84f880bee082e02fb831d80bee10fa02fb831f80bee0d7a02fb83238190a05f300e1017cc051405f30163017cc1b5c05f30c0f017cc02dc05f30653017cc198405f3070b017cc0b3405f309af017cc21f405f300b1040e40b36101602cd814480b36015607e280cfc1f74033f013500cfc093c033f024d00cfc07b4033f022d00cfc067c059b08ad0166c0b3405f3064f017cc104405f304c7017cc13e405f304e7017cc2fdc05f30863017cc195405f30557017cc156c05f300a7017cc030c05f30067017cc1e5405f300e1017cc047c05f30163017cc1f0405f3075b017cc1eec05f30565017cc1604030902cd83ee80b360ac202cd813280b360fb602cd803380b3607fe02cd820480b360a8602cd82ac80b36025e02cd805380b3601fe02cd806180b36059a02f9852780be602c202f980b380be6009202f9830380be6042e02f9811a80be6017202f9831580c2204cb07ff0132c093404cb011f0132c051404cb01630132c099405f302f9017dc0b8c05f70583017dc16040eb902f980a280be601c202f982b280be6143202f983e08130205c702cf0171c030c05c7084d033c40b3e149e02cf83b180b3e100a02cf809680b3e115e02cf857e8214204cb07ff0132c03fc04cb02ab0132c1ec40981019f809a8067e0e0e019f81278067e049a019f80f68067e03d6019f803d8067e00fa019f80548067e102a019f80cf809960c9e026584318099603fa026585f780996101a026582148099608320265831d809960caa026580618099604ca02cf80b380b3e02d202cf83ba80b3e012e075a80fec2bbc03fb00f300fec03e41101019f81268067e049e019f803e8067e00f6019f809a8067e03fa019f84068067e0c76019f831f8067e0c86019f81558067e033e02cf806180b3e109a067880cfc02a4033f019f0167c293c059f01670167c05a4059f07750167c025c149902ab807f80aae01e602ab807c80aae122a067880fec02a403fb024d00fec093c03fb007d00fec01ec03fb013500fec07ac03fb01e900fec1f6c03fb0b2100fec038403fb016300fec03fc03fb00f300fec03e403fb004700fec202c03fb00c700fec300c03fb0827042e400ce182e00338009800ce03b6003385b1800ce03e20033801e800ce0fba0033849c800ce03ca0033809a800ce0e0e003380f3800ce03c200338125800ce049e00338126800ce03da003380f5800ce03d200338581800ce0ba6003384c7800ce132200338019807f603fa02ab828780aae09d602ab820e80aae0aae0b8c80fec08b403fb07dd00fec093403fb01a900fec22b403fb0b9f0277407c603b601f180f0807c603ca01f183ee807c6127201f182e9807c60bea01a080d4c1f740353024f00d4c0934035301ed00d4c07ac035301e900d4c01ec0353007d00d4c01fc0353080900d4c2d840353009300d4c056c0353064f00d4c144c0353042100d4c28e40353037900d4c14040353065500d4c26c40353099300d4c1a9c0353012104a74056e165e015b84068056e083e015b820a8056e0c76015b83298056e1306015b831f8056e0c8e06428049c08bc012700a50049c02b4012702870049c184c012701750393400f60fba003d849c800f6182e003d80f2800f603b6003d8009800f616c6003d809a800f60e0e003d80f3800f603c2003d8125800f6049e003d8126800f603da003d80f5800f603d2003d8581800f60ba6003d8031800f600ca003d8030800f600aa003d801e8024e0342009384028024e0c86009383238024e0d7a009384458024e0126015b82628056e0802015b81b48056e09b6015b82668056e1236015b84f98056e00f6015b803e8056e10be015b83298056e0146015b80618056e0c92015b83378056e007e015b83308056e0c8a015b83858056e0d06015b83f18056e0c76015b806c8056e01b6015b80418056e0a7e015b83e58056e043a015b83968056e0442015b82f78056e0eda015b807781972012709390049c0684012708050049c190c012706470049c1af40127064d0049c04d40127024f0049c09340127009300adc131c02b7040500adc133c02b7064f00adc01ec02b700a900adc03a402b70aef00adc030c02b70c1900adc218c02b7075b00adc023402b700b100adc048402b7012300adc027c02b707eb00adc15cc0dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9380f38024e03c2009380f28024e0496009383ee8024e049e009381268024e03da009380f58024e16060093849c8024e131e0093801e8024e02b6009380498055e0a1e015785c78055e09d6015782868055e09fe015782b08055e00f60157803e8055e0ca6015780338055e0cc2015780b1825ca012707dd0049c093c0127024d0049c07ac012701ed0049c056c0127022d0049c024c02af08ad00abc13bc02af040b00abc13b402af0ba100abc128402af04e300abc1af402af055700abc194c02af011f00abc2b9402af00ff00abc19fc02af090300abc1d6402af08c500abc08bc02af027f00abc184c02af017503934024e0fba009381278024e049a009380f58024e03da009380ad8024e00f6) (ReplayFast.packedGroup 2 0xabc048c02af012100abc01f402af080300abc18fc02af064300abc0aac02af00a900abc01ec02af0b4100abc125c02af068300abc023402af00b100abc030c02af064500abc027c02af06d700abc192402af057304284024e00660093860b8024e03b6009380098024e16c6))))
def a5 : List (Nat × Nat) := [(25,0x1fc0fc07c83c019a0c806082dc15009203f8104060020), (30,0x7f03f01f20f0066830417c0b605782480fe06002080fc060020), (73,0x1fc0fc07c83c019a0c806082a012407f0300104060020), (171,0x2e20fc07903381900c505d02d810007f038818409204501d00d8060020), (173,0x3c81c80cf06082f81600af0568288124084), (248,0x2020f906683041760b70578288124041), (254,0x71507f03f019c07f03e01c40de064), (306,0xe2850419c0c805d02000fe07d038818409804802080f8060020), (341,0xd0e0ce03f81c40de064), (358,0x38105801e00d4067024010007d03801840bc054027012408a020), (359,0x38a17e05d02000fe07d03701900bc054026012008203e), (369,0x34387142fc0ce05d02000fe07d03701900c2054026012008203e), (380,0x14107903c01c00d4067030417c0a2049024010808003f81f40e006f03201840bc054024811407c020), (387,0x14107903c01c00d4067030417c0ba051024810808003f81f40e006e03201840a803e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d818680c3e0c9e030f820880c3e094e030f85b480c3e089a030f826380c3e0aae030f829f80c3e15ca030f803980c3e0aba030f836780c3e134a08828186c1584061b0ba10186c01cc061b01450186c0c34061f0be50187c29c4061f012f01ff40c360882030d821c80c36025e09c480a5c08b4029707dd00a5c22b40297024f00a5c0934029701ed00a5c07a40297014b0186c193c061b04110186c13e4061b04e70186c129c061b08630186c155c061b0bf70186c029c061b00c30186c1bbc061b08af0186c0a6c061b00e10186c047c061b01630186c2b94061b07c10186c181c061b075b0186c1d64061b07bb0186c1d8c061b05650186c1664061b05810186c04a4061b0575042b40a6e0c46029b857180a6e0ab6029b837b80a6e100a029b80bb80a6e034a029b850680a6e118e029b854780a6e0b92029b83cb8071a029707ff00a5c2e840297011f00a5c058c0297092500a5c052c0537029b0186c160c061b058103ae40a6e1742029b80b180a6e028a029b808f80a6e01c2029b82b080a6e0ffe029b814d80c360b52030d82b280c3614b6030d83e080c36093e030d820480c360cf2030d82aa80c3615ca0914814dc0c3405370385014dc0a6c061f03f90187c1024061f00c304ee40c36061a030f815780c3e014e030f83dd80c3e1126030f817d80c3e025207ea8157c1ffc055f03bd0157c0abc061f06790187c213413b9030d840180c36093e030d831f80c36014e030d806180c3605f6085a80a5c1ffc0297024100a5c03fc029702ab00a5c160c0297058100a5c17e40297022f00a5c02bc029709db013e401060fba0041812780106049a004180f68010603d6004180f48010600f60041803e801060082014b83078052e0c1a014b80ad8052e04fe014b830f8052e0dc6014b810e8052e0442014b81868052e0c9e014b84318052e0296030f85f780c3e101a030f81fe80c3e07ca030f831d80c3e0aaa030f82ae80c3e0c7e030f803380c3e0c86030f85fa8191a02970aff00a5c191c0297064300a5c18fc0297080500a5c18ec0297080300a5c156c0297054100a5c27140297080d00a5c15540297014b0187c188c061f0077002140c36061a030f832280c3e0c92030f837780c3e1212030f845b80a9a061b06410186c0c34061f080d0187c18ec061f068b0187c1a0c061f012f04e240c360ac2030d82ab80c360fb6030d803880c3600e6030d803c80c360f96030d85f280c360a8e030d840780c361856030d8341818ea008308150020c0104061b064f0186c07f4061b08630186c1bbc061b06490186c1914061b030d0187c2034061f03fd0187c18ec061f05550187c18fc061f06430187c191c061f0bf50187c019c061f055f0187c156c061f055d0187c0c3c063b0683018ec0f94063b0177018ec0694063b0a0d018ec231c063b0a8f018ec1724063b079700e340c3601d2030d85f880c360132030d860c80c3616ba080a8020c02a4008305610020c0104061b0b2f0186c2034061b063b0186c18fc061b06430186c191c061b02a70186c1924061b06450186c1904061b068b0186c1554061b00670186c047c061b01630186c2fd4061b0925045d40a9e015202a7837780a9e121202a780cf80a9e02460ab48020c02a4008300ff0020c03cc008300f90020c0aac0083080b0020c2454008306430020c18fc0083063b0020c200c0083080d0020c1554008307db0020c01dc008300e10020c058c00830c030020c2174008305a30020c169c008308270020c0104054f02370153c236c054f02150153c217c0e4501a983ee806a6049e01a98126806a603da01a980f5806a603d201a98031806a600ca01a98030806a600aa01a9802d806a6100601a9831f806a60c8601a98323806a60d7a01a980d480a9e123602a7825d80a9e093602a781af80a9e07f602a7825c80a9e054e030d81d480c360946030d832480c3604fe030d842f80c360ca6030d803d80c3600fa030d803f80c360c8a030d825580c360cc2030d833780c360c82030d805180c360e16030d843e80c360d16030d860180c360c6e030d806980c3601b2030d806d80c3601c6030d834080c360c62030d833280c36129a030d838180c360e96030d818480c360876030d829f80c360f96030d810e80c360e5a030d830f80c360442030d82f780c360eda030d807781972061301a50184c05d40e3101a9802d806a6100601a9831f806a600aa01a98030806a60fba01a98127806a6049a01a980f6806a603d601a98116806a603520309825380c2607f20309825280c2606b60309824a80c26115e0309832b80c260ca60309813f80c260dde0309840880c26014e0309807f80c2601860309817d80c260246030983e080c260c0e0309805b80c2601720309818d80c2614160309817080c260aca030984488214205f7075b017dc1d6405f700e70481406a600b601a98401806a60c7e01a98321806a60c8e01a9802a806a60fba01a98127806a6049a01a980f6806a603d601a9803d806a600fa01a98054806a6035202fb832780bee093a02fb81fe80bee10c602fb857f80bee16ba02fb813f80bee11e602fb849380bee011a02fb805880bee095a02fb809080bee024602fb83f580bee013e02fb82b981b5a035300a900d4c016c0353005500d4c1f740353024f00d4c0934035301ed00d4c07ac035301a9017dc056c05f7027f017dc2d0405f703f7017dc10dc05f7009904a0409fe0c1a027f8307809fe0dc6027f8549809fe036205e480d4c01f40353005b00d4c200c0353063f00d4c190c0353005500d4c0184035302ab00d4c055c0353092700d4c24640353098100d4c2034035300eb00d4c1a2c0353091500d4c19040353064903224055e01520157803d8055e10060157831f8055e0c86015780918055e02ae01a980cf806a60c9201a9833c806a60c8a01a98061806a60f1a01a98320806a60dae01a98345806a6017201a9831b806a613c601a984f2806a6141608aa80cfc2134033f06d700cfc1dd4033f00b700cfc02c410a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x14b80388052e01c2014b80a28052e02c6014b86078052e0ca6014b83308052e024e014b80a580c36061a030f840580c3e070e030f806180c3e1386030f808483042024f0c090093c191c024f080b0093c190c024f00c30093c26bc024f09c30093c224c024f063f0093c1d94024f00b10093c200c024f01270187c1bc41039030d811280c360296030d840580c360186030d84d780c361386030d808480c360132030d844b830420297024100a5c1c2c029706bd00a5c300c029708c100a5c21f40297022f00a5c276c0599004180d4801060fba0041812780106049a004180f68010603d600418116801060082014b84568052e0296030d830780c360c1a030d80ad80c3604fe030d837180c360442) (ReplayFast.packedGroup 2 0x10984f98042611160109835e804260c8e01098321804260abe010982ad804260aba0109819b80426100a0109822c8042602ee010980d280426141a0109846380426151e010982e4804260f2e01c68082c0424020b010504aa4052e0fba014b81268052e049e014b803e8052e00f6014b85c78052e044a014b80f68052e03d2014b82b08052e00ce))))
def a6 : List (Nat × Nat) := [(32,0x3f81f80f207803341900c105f02f016c0b005782a01440a004902000fe0710308104060020), (130,0x73e38a81fc0de04f), (132,0x7f03f01e00cd05f02f01600af03e01c008203d), (147,0x1d002fc16006702d810007f03e81b80c806102a012407c020), (165,0x7903c01c00ce066830417c0b605802bc1500a2050024810007f03e81c00c204902080f8060020), (171,0x17107e03c819c0cd064031416c0a204001fc0fa071030812408a03a01b00c004001e), (207,0x1ac42c008003f81f40c2054028012408a020), (212,0x1f80f207803341900c105f02f016c0b005782a01440a004902000fe06102080fc060020), (319,0x1e40e406782f81760b00578288124084), (333,0x19702800fe07e03341900be05e02c015e080038818409004101f00c0052020), (339,0x35882000fe07d03881b80c20540248114060020), (343,0x5f81fc0ce06402000fe07d03701900c2054027012007c037), (381,0xeac7030b802000fa0710370140060029), (388,0x7603341780bb05802bc15a091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70001c040c00070b730001c047c000701110001c048c000707db0001c22c400070acf0001c2b6c0007032d0001c287c0007089f0001c29ac00070a890001c0bcc000702850001c083c0007000303a6400260fba0009812780026049a000980f48002612720009803d8002600fa000980548002600820009805680026025200098216800260a16000982498002601d2000985f68002617e2000985f9800260abe000982ad800260012014b841c8052e145e014b851b8052e09c2014b844f80c02025300410094c02a4025306510094c218c02530b2f0094c20340253041b0094c2ed40253063b0094c048c0253063f0094c0424025306470321402b60fba00ad8126802b6049e00ad803e802b6008200ad80f4802b600f600ad8404802b6015200ad8383802b6015a0129858d804a6165601298216804a6141201298285804a6143e01298493804a6111601298091804a60a3e0129833d804a601620129805f81dd2015b00a90056c1f74015b024d0056c093c015b007d0056c01ec015b06510056c218c015b01e90056c02b40253080d0094c106c02530bb50094c18ec025301230094c18fc025301090094c191c0c8500ad83ee802b6049a00ad8127802b600fa00ad8020802b6015200ad803f802b600f600ad8383802b60ca200ad8431802b603da00ad80f5802b603d200ad849c802b6124e00ad8089802b6022200ad8091802b6015a01298084804a60c8e01298321804a60c7e0129831d804a6100201298028804a60c6e0129802e804a6100a012984f2804a6143e012982ed804a6165a0129810a804a602fa01298455804a6016a0129800481d0a0213083b03f1402b60ca200ad8431802b60dde00ad8241802b6134600ad8405802b614a600ad84cf802b616f600ad83f1802b6143e00ad8145802b6046e00ad82ed802b60df200ad80c781c82008309210020c2bb4008300f50241400ce002600338328800ce182e003380ed800ce03ce003380f0800ce03ca00338125800ce0fba00338127800ce049a003380f6800ce03d600338581800ce1272003381e8800ce131e0033828b800ce09e20033828a800ce084600338288800ce0caa0033801980106008200ad80ad802b6166e0b6c8020c12dc008306510020c218c0083067f0020c1af4008306470020c190c0083063f0020c18ec008306370020c1f740083024f0020c0934008301eb0020c01f4008307fb0020c01fc008303d10020c2884008305170020c07b4008305030020c0294008309470020c2cbc008309b10020c2cdc0083004f0020c0164008301110020c045c008301210020c2014008309e50020c2ee40083094d0020c06940083085f0020c08f4008302910020c1d2c158500338328800ce0fba0033849c800ce0a2a0033832a800ce049a00338127800ce09e20033803e800ce0ac200338288800ce0846003381e8800ce03b6003380f3800ce03ca00338125800ce03da0033801980106026a0041824480106008200ad8049802b6165e00ad84b8802b6045e00ad80568042605fa01098148804260d4609c68049c03dc012700fd040c401060fba0041849c8010603ca004180ed8010607a20041809a80106091200418383801060ca200418431801060cfe0041835e801060c8e00418321801060c7e0041831d801060c6e004180f380106049e004181268010603da004180f4801060ba6004185928010600ba004182e3801060616004184f280106110a004180df801060dea00418539801060b6e060a8019c1f74006707070019c1944006708630019c19fc006706bd0019c191c006706430019c18fc0067063b0019c24e4006705150019c19540067024d0019c093c006704f10019c01fc0067007d0019c088c006703d10019c2884006701db0019c0784006701e50019c092c006701ed0019c07ac006701e90019c174c006705030019c0294006709470019c2cbc006709b10019c0444006701210019c2534006702910019c00cc008301f10020c020c00830053026c400ce0a06003383ee800ce0e0e00338328800ce10c60033833f800ce0d7a00338323800ce0c860033831f800ce0c760033831b800ce12720033828a800ce0caa00338126800ce049e0033803f800ce00fa0033803d800ce07a200338510800ce03b6003380f3800ce03da003382e9800ce091200338592800ce0d760033802e800ce0b8e00338185800ce129e003384f2800ce110a003380df800ce046e0033837c800ce0b6e0033830581c8200270c170009c076c002701e70009c0784002701e50009c092c002707dd0009c093c0027024d0009c07b4002701eb0009c08b400270b030009c24e4002700130019c2d8c006700330020c024c008301a90020c01040213091b0084c2e3c021301090094c1034025308ad0094c13cc025302b30094c13d4025303c10094c128c025308af0094c194c025305610094c18fc025306610094c019c0253063b0094c01c4025300730094c0384025301450094c058c025306370094c1a04025306310094c19940253012900a5c13940297060f00a5c18340297027f00a5c1b8c029704c500a5c08840297012f04e2404a60e160129835e804a60186012980a5804a61126012985b5804a60eca012982b2804a6025207ea80a5c09040297087d00a5c2a040297020300a5c304c0297080500a5c08740297044900a5c06940e55010985c7804260fba0109812780426049a010980f68042603d6010980a5804260c1e010983068042602b60109813f804260c3e0109837180426043a0109811080426029a01098212804260212030d822c80c3600ce030d829f80c3600e207ca80a6c2e3c029b056100a6c019c029b007100a6c01e4029b014d0186c0fec061b04010186c04bc1389014d83e5805360a8e014d829f805361856044280a5c1f740297024f00a5c0934029701eb00a5c01f40297081500a5c01ec02970b8f00a5c07b40297014b00a6c141c029b09f300a6c030c029b010500a6c0424029b006700a6c1e54029b016300a6c05340ec9) (ReplayFast.packedGroup 4 0x2600ca00098031800260152000983ee80026049a000981278002600f600098383800260ca2000984318002603da000980f58002603d20009849c800260ba60009849380026022e0009808c800260246000980048040e0212010383238040e0c860103831f8040e100a0103831d8040e00a60103831b8040e0106010384f28040e17ca0103829f8040e10be010381108040e0f960103810e81cb2001300650004c02a4001307dd0004c09340013024f0004c01ec001307070004c1944001308630004c1bbc001301ed0004c07ac001301e90004c24e4001305d30004c202c001306790004c1344001300090081c1f8c020706430081c014c0207085f0081c08dc0207063f0081c1e9c0207063b0081c0bdc020709530041402b6049a00ad8127802b600fa00ad8383802b60ca200ad80f6802b603d600ad80f4802b6127200ad8120802b6007e00ad842f802b60c2600ad8583802b6044600ad8004802b6114e00ad8323802b60c8600ad831f802b6100a00ad831d802b600a600828004c13440013005301bb4000e0066000380098000e182e000380ed8000e03ce000381258000e1606000383ee8000e049e000381268000e00060009803e80026001200ad8020802b6071e00ad81ef802b617a20b208001c1c1c000706510001c218c0007024f0001c0934000701e90001c08b4000709390001c13f4000708ad0001c104c0007047d0001c13a40007))
def a7 : List (Nat × Nat) := [(1,0x7f03f01f20f006703341900c105b82b81500920388104060020), (4,0x7f03e41e00e006703341900c105f02f01740b705802bc14409204001f80fa071037018409204101f80c0052020), (9,0xfe07e03e41e00cd064030415009203f8104060020), (25,0xfe07e03e41e00cd06403041500920300104060020), (32,0x3f819c0ae03f01c40de064), (73,0x1d001c007103781900c002f), (86,0x38a0fe07c83c01c00ce066832017c0bc05d02e016e0b005782a014409203f01f40e206f024810407e030), (132,0x70235785801a808003e81840a8050027812408a020), (148,0x1fc0d406702b815008003f01f40e2064030815009204502080f8060020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa070013c222c004f06bd0013c191c004f06430013c18fc004f063b0013c18dc004f06810013c18c4004f06650013c147c004f00fb0013c0144004f00090013c137c004f05090013c287c004f00a30013c25a4004f06bb0013c19ec004f00b10013c0224004f00bf0013c1dd4004f00e3004e4000e182e000380ed8000e03ca000383ee8000e1272000380018009e004e003785b1804d2004f00330013c004c004f0c170013c076c004f07dd0013c093c004f024d0013c07ac004f0027001bc0e3c006f03df001bc0f2c006f03a1001bc20dc006f0bd1001bc2c84006f007d001bc20841029002780018009e0fba002783838009e0066002780098009e0ca20027860b8009e03b6002780f38009e03c2002780f28009e0496002781278009e049a002780f68009e03d2002781168009e1272002780048009e004e0037801b8040e09fa010384568040e08260103823e8040e0fb6010380398040e023e0103802e8040e045e010380578040e1776010381428040e089e010383518040e0e4e010380788040e0a7e010381078290200bb0b73002ec03dc17b9003783ee800de049e00378126800de03d60037803d800de00fa00378054800de102a0037801b80176085a005d8504801760926005d81c08017601d2005d84458017615d2005d85c880176124e005d85f8801760246005d804c81dd2006f00a9001bc1f74006f024d001bc093c006f007d001bc01ec006f0651001bc218c006f01e9001bc00dc00bb080d002ec2ed400bb0349002ec18ec00bb0123002ec18fc00bb0643002ec191c00bb0a1d03f1400de015200378328800de0fba00378126800de0aae00378074800de1642003783ed800de00d200378038800de01c20037808f800de12f6003782fc800de17620037811f800de0132003783b5800de0e5e0037810d800de0b260037844d800de0c8e00378321800de0c7e0037831d800de10020037831b800de101e0037801b801760e2e005d83aa8017602ea09e68013c1f74004f09390013c093c004f024d0013c07a4004f01ed0013c305c004f01e70013c076c004f00030013c0024004f00330013c004c004f00650013c2c14004f0b1b0013c2b3c004f00fb0013c18fc004f06430013c191c004f0027002ec0fd400bb005d01a44009e0152002783ee8009e049a002781278009e00fe0027803d8009e1272002780f48009e03da002780f38009e03b6002780048009e0ca2002784318009e03ca002781258009e004e010384938040e0222010380918040e0fc60103850e8040e06b2010385178040e16f60103812f8040e0d46010380fc8040e0e4e010383948040e02ea010381058040e12820350807dc18ec01f70801007dc18dc01f7005d04f24009e01d2002780548009e0fba002781268009e049e0027803e8009e00f6002782e38009e0e0e002783288009e10c6002780ed8009e0496002780f48009e0ba60027857c8009e06b20027850e8009e0fc6002780918009e01b2002784bd8009e0bf20027821a8009e1136002781858009e0472002780df8009e0382002782db81e6a001306f50004c180c00130a730004c1c8c001301810004c060c001305f30004c06340bb5000380198000e0026000383288000e10c60003860b8000e03b6000380f38000e03c2000380f28000e0496000383ee8000e049e000381268000e03da000380f48000e045a000385818000e1272000382e98000e0006000985b18002603e2000980048009e09fa002784568009e0826002785118009e09d2002782648009e014e00278013803ee16ea00fb83ed803ee046200fb82b2803ee01c200fb8333803ee107600fb8458803ee0c0e00fb8196803ee016e00fb83f5803ee0cda00fb8059803ee05e600fb82df803ee162e099c8013c1bbc004f022d0013c22bc004f063f0013c18ec004f00a70013c155c004f05610013c22b4004f07070013c093c004f024d0013c07b4004f01eb0013c07a4004f09390013c2b7c004f00530013c217c004f00830013c00fc004f00f10013c14fc004f0aa10013c0904004f07590013c2aac004f01110013c0464004f01230013c0524004f05270013c29f4004f0be50013c22c4004f07d70013c158c004f0027007dc021c0eed0009860b8002603b6000980018002616c6000980f8800260066000980098002603ca00098125800260fba0009812780026049a000980f58002612720009803e80026102a00098004803ee01f6010382168040e0a16010382708040e15de010382ad82fb201f700a9007dc093401f7024f007dc01ec01f70651007dc218c01f701e9007dc03ec0207080d0081c106c0207063b0081c18fc020706430081c191c02070a9f0081c048c021100fb8054803ee049a00fb8127803ee00fa00fb803d803ee0ca200fb80f6803ee03d200fb8074803ee164200fb83ed803ee048200fb8034803ee00de00fb8070803ee023e00fb801f803ee0bf200fb8108803ee10be00fb8309803ee01d600fb8056803ee01f60103853b8040e13f60103812f8040e04f60103814b8040e04c2010380628040e0ec20103841e8040e0dce010382b581a82015b06510056c218c015b080b0056c0ddc015b0a1d03f1400260fba0009812780026049a000980f58002600fa0009840a8002600660009805480026182e000980ed800260006000985b18002603e200098383800260026000980f08002603ca000981258002603da000980f48002616060009849c800260ba60009803280026001200ad8216802b6141200ad8285802b609c200ad8584802b601d200ad8445802b615de00ad81c0802b60eb600ad835e802b610be00ad808b802b6023200ad8323802b6007e00ad8321802b60c7e00ad831d802b6010600ad829f802b6134a00ad83e5802b60cb600ad810e802b60bde072c8004c02a4001307dd0004c09340013024f0004c01ec001306510004c218c001301e90004c174c001300ad0004c00240207080d0081c106c0207063b0081c18fc020706430081c191c02070a9f0081c048c0211) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d83ba800b60dae002d8058800b6016e081c800fc0aec003f03db000fc0f64003f0a07000fc222c003f06bd000fc191c003f0643000fc18fc003f063b000fc18dc003f0681000fc18c4003f0665000fc1f74003f024f000fc0934003f01eb000fc01f4003f0815000fc07a4003f007b000fc2024003f0561000fc01fc003f0557000fc1c1c003f01ed000fc24e4003f048d000fc009c003f0067000fc01bc003f0075000fc0384003f001d000fc1424003f0009000fc0df4003f0bbd000fc1c04003f0b91000fc02c4003f075f000fc1b5c003f0577040e4007612d2001d835d800760eae001d83bc80076003e001d800e800b612aa002d801681b82004f048d0013c0aec004f03db0013c0f64004f) (ReplayFast.packedGroup 2 0x8385038020e11160083835e8020e0c8e008383218020e0c7e0083831d8020e049e008381268020e03d60083827b8020e00fa0083840a8020e07b6008383838020e03da008380f48020e06fa008380418022610be0089829f80226007e008983e58022615060089810e802260cb6008982f781cb2006f00bf001bc02ec1039))))
def a8 : List (Nat × Nat) := [(1,0x1fc0fc07c83c019a0c806082dc1500920388104060020), (4,0x1e40d406782f816e0a2050027c124084), (14,0x1cf8e2a554097021009e03e01800bc052004), (15,0x7f03e41e00cd06082f816e0ae050024810007e03e81c00c204902080c0052020), (19,0x1c54d860fe07c83c81e00d405f02dc15c0a0049021010007e038018409204101f80d8040004), (22,0x1bb02c008003e81840bc054028012408a020), (27,0x6ec030817c0a804f), (46,0x1da8d5e17004001f40e205002280c005e029), (65,0x7142f812c09403f81f20f2078038019a0c805f02f01700b705802bc12408003f01f40e003b01c00c005201e), (86,0x5801fc0d4067027810007e03e81840a8050027012408a020), (125,0xc680ae051027808203f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b85288006e0a8e001b82a98006e008a001b80218006e0ae2001b840e8006e016e001b836b8006e0af2077a8003c000c000f00330003c004c000f06510003c218c000f06ef0003c305c000f01db0003c079c000f01e10003c0794000f024b0003c1f74000f024f0003c0934000f01ed0003c07ac000f022d0003c2c0c000f09390003c006c000f0b630003c001c01d304fd0074c22b401d304130074c12a401d308af0074c158401d300e90094c0a6c025300710094c01cc025300e10094c047c0253012900a6c13a4029b015b00a6c183c029b060d00a6c113c029b06e300a6c088417c901298209804a60aae01298116804a60fba01298456804a60ca201298431804a6049a01298053804a61162012985ba804a6016601298073804a6065a01298118804a605e601298453804a60e2a012981058208a01d306510074c218c01d3004f0074c016401d304c90074c0dd401d3027f0074c217c01d304e90074c045c01d300a70074c090401d300e70074c048c01d308b10074c0cb401d30a0b0074c0bcc0167088d0059c20ec016707750059c181c016700b70059c02cc0fd500e783ac8039e149a00e780738226a000f02250003c1f74000f024f0003c0934000f01ed0003c07ac000f01e90003c01ec000f007d0003c02a4000f08150003c04a4000f00e90003c0944000f015b0003c183c000f060d0003c09fc000f07990003c1b8c000f061f0003c0884000f021d0003c0534000f01830003c0a64000f042d0003c0f74000f051d0003c2fe4000f000700c6c28f4031b023900c6c2fec0d99018385d98060e00e60183808f8060e028a018380c180636071a018d82158063607ce018d82038063601e2018d851d806361506018d84c08063601ca06cc80c1c158403070b1300c1c2f9404d9014d80fc8276a01d307dd0074c093c01d3024d0074c07ac01d3007d0074c205401d300a90074c01ec01d3014d0074c10b401d30a090074c142c01d300e900c1c222c03070aef00c1c00dc030709b100c1c2fc40307012300c1c02640ee9014d83ee80536049a014d81278053600f6014d83288053603d2014d805f805361766014d82aa80536029a018384068060e08360183831d8060e01120183831f8060e0c8e064280a6c047c029b00e100a6c01c4029b00a900a6c1f74029b024d00a6c093c029b007b00a6c1944029b01ed00a6c07ac029b01e900a6c03a4029b0b2100a6c25ec029b05f900a6c0904029b014d00c1c02240307064700c1c190c0307063f00c1c18ec0307063700c1c203c0307018300c6c2794031b085f00c6c1b8c031b061f00c6c2bcc031b01a700c6c1794031b01a302f94060e01c2018380388060e00d2018383738060e15160183804c8060e13ce018383978060e0c260183810e8187a029b00a900a6c1944029b080b00a6c02b4029b045500a6c226c029b085f00a6c2bcc029b023902f2404a60252014d8307805360c1a014d813f805360dc6014d830f805361686014d8553805360c06014d82de805360e46014d82db817ca025300a90094c04a4029b042d00a6c2824029b050b00a6c222c029b0aef00a6c00dc029b09b100a6c0484029b012300a6c1dd4029b06d700a6c0234029b00b100a6c027c029b0573040e404a60ca20129805f804a6009e0129802c804a60252014d8406805360836014d831d805360112014d831f805360c8e06428094c02a4025306510094c04a4029b008900a6c191c029b064300a6c18fc029b080500a6c18ec029b063700a6c2794029b085f00a6c045c029b024100a6c26c4029b012300a6c052c029b023700a6c1c84029b09cd00a6c063c0bb5014b83c68052e0dae014b84558052e0172014b85058278a025300a90094c1944025308630094c202c025304d10094c0ddc0253085f0094c045c025302410094c26c4025301230094c1f8c025302370094c1c84025309cd0094c063c0bb5011783718045e1526011780d881792017f0651005fc200c017f04af005fc18fc017f0089005fc191c0c85001b83ee8006e003600bf805f8045e07be011785e8804a200370651000dc093c0037024d000dc07b40037022d000dc13f4003708ad000dc104c003704fb000dc0adc0037047d000dc12a400370561000dc155c0037001b008bc015c022f0623008bc01c4022f0075008bc047c022f07d3008bc2f7c022f005d008bc2be4022f022f008bc02bc022f0bbb008bc2444022f06eb008bc1e14022f0285008bc113c022f0211008bc0094022f0709008bc082c0e5100bf83ee802fe049e00bf8126802fe03da00bf80f5802fe03d200bf803d802fe00fa00bf8054802fe102a00bf805f8045e0206011780948045e085a011782498045e097e011785748045e17da011784d88045e0a9a0117808b82942025307dd0094c093c0253024d0094c07a40253007b0094c01f4025300bf0094c0944025300a90094c194402530bb30094c01c4025300770094c03840253011f0094c2ed4025305570094c03a402530b210094c17e402530b6f0094c03ac02530bb70094c0264025308970094c1cbc0253001b0094c164c0253049103664040e167a0103859c8040e0dea010383018040e14e6010384e68040e031e05da805fc0104017f00bb005fc04a4017f042d005fc124c017f04bf005fc155c017f0927005fc2fb4017f001b005fc045c017f054d03e5402ee0ca200bb800f802ee010600bb831f802ee0c8600bb8323802ee0d7a00bb8445802ee1412008980548022610c60089854f80226024601088041c200c0107005704004007e095e001f802b8120a000700330001c004c00070c170001c076c000701e70001c0784000701e50001c092c00070b030001c1f74000709390001c093c0007024d0001c174c00070003000fc109c003f04f7000fc281c003f051b000fc0f6c003f0557000fc01ec003f088b000fc1584003f001f0041c04d4010701f10041c1424010704df0041c028c010700370041c00b4010700e10041c0364010700db0041c051c010700830044c014c00cd) (ReplayFast.packedGroup 3 0x6bd0010c191c004306430010c18fc0043063b0010c18dc004306810010c18c4004306650010c07ac0043007d0010c2054004305610010c01fc0043007b0010c07b4004305090010c028c004300370010c00b4004300e10010c034c004300d90010c036c004300e30010c019c0043004f0010c0164004304df0010c0df40043085f0010c045c004302410010c2534004302950010c1d2c004303090010c116c0043053f0010c1f2c0043021d0010c00840087072d0021c2554008702210021c03bc0ed9001b85038006e1116001b835e8006e0c8e001b83218006e0c7e001b82b08006e097a001b82138006e171e001b82468006e180a001b80418006e00ce001b80388006e00ee001b80708006e028a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380098000e0066000380018001e000e001b85c78006e084e001b827b8006e0a36001b81ed8006e097a001b803d8006e0ac2001b800d800860042004380ad8010e0c1e004383068010e04fe0043822d8010e0c3e0043826f8010e0a7e0043810e8010e009e004383e58010e00e200668010c0aec004303db0010c0f6400430a070010c222c0043) (ReplayFast.packedGroup 1 0x383ee8000e049e000381268000e03da000380f58000e12720003860b8000e0496000380f28000e03c2000380f38000e03b6))))
def a9 : List (Nat × Nat) := [(1,0x7f03f01f20f006683201820a80490104060020), (15,0x7f033816c0ae03f013808203f), (65,0x63405b02b808203f), (68,0x76a357835010007d03881840a804f0248114060020), (89,0xe046af0b002000fa061028013c040019), (93,0xfe07e035019c0b605702000fc071030815009204502080fc060020), (95,0x3f81a80ce05b02000fc07d03881840a804902280d8060020), (115,0xed46af0b802000fa0710370140060029), (129,0x1fc0f206a033c17c0b6057028814009204201f808203f), (139,0x3c81dc0e405f02ec1600af051024811c084), (165,0xba016006682ec14409f04001f40c205e027812408a020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64500c6c1904031b063d00c6c0534031b018300c6c1a0c031b063b00c6c18dc031b080f00c6c279c031b09e500c6c03c4031b096100c6c003c031b00c700c6c1864031b011100c6c02641381018380548060e01d2018383438060e13ce018384f28060e001e018380638060e0d8a018380aa8060e02ce018384e08060e0132077480a6c0a9c029b064900a6c1914029b064100a6c07cc029b084f00a6c1a24029b062900a6c203c029b016900a6c03c4130101298054804a601e601298080804a601f201298400804a603e601298427804a6008a0129848a804a60c7e01298324804a60c8601298322804a60c8e01298320804a60d120129831b804a6101e012984f3804a601e201298077804a61476012980b4804a60246012980a4804a615760c028077c08ec01df00970077c2c3c01df09bf0077c091401df01470077c1cf401df0243052440366015200d9806480366054e00d98324803660c8a00d9806c803be100a00ef8341803be03e600ef8321803be0c7600ef833c803be0c6e00ef8407803be018600ef84f3803be01e200ef80088252201b300c9006cc0a9c01b30649006cc191401b30641006cc18f401b300a9006cc04bc01b300d90077c03a401df080f0077c1a1c01df063b0077c279c01df063f0077c190c01df06790077c2a1c01df016904ad403a6025e00e983608258201b30649006cc191401b30641006cc158401b307e1006cc1a2401b300c3006cc18dc01b3080f006cc1e5401b309e7006cc152c152100c9807f8032601e600c980808032601f200c9848a81f82014b07dd0052c1c1c014b024d0052c093c014b007d0052c01ec014b09390052c08ac014b005f0052c0184014b00550052c07cc014b05d50052c171c014b00450052c287c014b05db0052c063c014b01c50052c081c014b05e50052c07fc0f99004581ab8011613ca00458329801160c6e00458344801160c8200458322801160c920045837780116116e02a68019c20040067063f0019c190c006702ab0019c0a9c006706490019c19e4006706450019c030c006706410019c1a24006706370019c203c006709e50019c03c40067014b0019c048c1301001385818004e16e2001380018004e0fba001381278004e049a001380f68004e03d6001381168004e1272001382e98004e131e001382eb8004e036e001382e28004e15a6001384228004e118e001381108004e00e200138009800ce09860033856d800ce115a00338277800ce08ea003382ad800ce025e00338021800ce020200338250800ce11fa003382f2800ce0d56003382f7800ce035e003382f8800ce0e22003383d6800ce0be600338107800ce064e003383d5800ce0d4a003380ce800ce05da0033838f800ce0ab20033829d800ce153a003382d8800ce0f2a0033854d800ce10ea0033800d800ce019204e28009c174c002707dd0009c24e40027024f0009c0934002701eb0009c07b4002700030009c263c002705d70009c06dc002708450009c01c400270b030009c2344002706490009c1914002706410009c1714002708c70009c088400270ad30009c2dc40027007d0009c004c00670b350019c00cc008b064f0022c121c008b05130022c12d4008b04d70022c1954008b05550022c156c008b09c50022c019c008b01370022c01d4008b0a55040c400ce11a200338324800ce0c8a00338320800ce166a00338110800ce0fba00338126800ce0ac200338019801160aaa004580218011600ce0045826a8011600ea0045808f801160ca600448019c2344006706490019c1914006706410019c2cd4006707dd0019c09340067024f0019c01fc0067007d0019c01ec006708030019c1184006704b30019c0e9c006702a50019c1a2c006700330052c1264014b063f0052c0404014b06530052c18dc014b06430052c1a04014b06470052c18c4014b06bd0052c1994014b067f0052c0814014b035d0052c23ec014b07030052c22f4014b08770052c046c110d007182e2801c61186007180d5801c603f6007183da817ca008b00430022c11a4008b08050022c0404008b0a550022c190c008b09810022c191c008b09030022c19fc0d790043809782712006708d10019c1924006706450019c190400670b350019c1f740067024d0019c093c0067007f0019c01f40067007b0019c0884006708030019c1184006704b30019c0e9c006702a50019c1a2c0067063f0019c0404006706530019c18dc006706430019c1a04006706470019c18c4006706bd0019c19940067067f0019c19c4006700210019c28c4006707010019c0814006707570019c12640067015f0019c06b4006706250019c04ac0cbd002182b0800860fba0021812680086049e0021803e8008611be00218472800860ab2002184b18019a002707dd0009c09340027024f0009c01fc0027007d0009c000c0027098f0009c06dc002705c50009c175c002708c70009c0884002708450009c2b4c00270b030009c2dc4002701ed0009c07ac002709390009c174c002707070009c23f4002708ff0009c1ae4002705e50009c1aac0027023d0009c17bc002701af0009c17c4002707110009c1eb4002705f30009c083c002707ab0009c1ed4002706a50009c06740027023b0009c1c7c0027020b0009c16bc002705b10009c001c0027001b0009c00cc002700130010c0084008702450021c076c037500338243800ce147200338280800ce051e0033835d82a5200430b030010c001c004307dd0010c1c1c0043024d0010c093c0043007f0010c01f40043007b0010c2dc4004309390010c174c004305610010c004c004302450010c06ec004301bd0010c074c004302270010c1734004309950010c1cec004305590010c08c4004300670010c01ac004300790010c1ea400430c2b01914006e0fba001b81278006e049a001b8128807da002708d70009c004c003700a5000dc293400370169000dc0444003709bb000dc1d3404ed001382658004e0daa001381438004e1376001380b48233a000f005f0003c015408d1) (ReplayFast.packedGroup 3 0x670006c209c001b09c10006c1ecc001b05490006c1a64001b000d00d1c1e7c0ed9018d82e3806360e0e018d812680636049e018d803e8063600f6018d80f68063603d2018d849c806360192018d815380636031a01a380d18069602d201a581a380696046e01a5846d80696143e01a5856b806960bb601a580c5806960dbe099a80d1c19240347064500d1c19040347063d00d1c03240347096100d1c203c0347068700d1c18ec034709e700d1c18fc0347095b00d1c19e40c85018d8324806360c8a018d8320806361002018d83f0806360d12018d8061806360c6e018d84078063604c6018d84f38063601e2018d80b482312025300a90094c0364025300090094c04a4031b02a700c6c1924031b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd80808003601f2000d840080036109e000d802280036122a000d831f800360c92000d8321800360c8a000d8323800360c82000d8344800360c6e000d84078003613ce000d807880036001a01a3851d8068e02d201a380918068e104e01a3842e81f8a001b00a90006c025c001b009b0006c1dd4001b00e10006c059c001b00d30006c036c001b) (ReplayFast.packedGroup 0 0x360ac2000d80548003601e6))))
def a10 : List (Nat × Nat) := [(3,0x3801740ae03f818008203f), (6,0x7903901a80ae056028813c09204802000fe07d03881bc0c806102a012408a04101f00e8060020), (9,0x3f81f80f907803341900c105702480fe0710300104060020), (13,0x77034019e0ca063030411c041), (16,0x75638197401820a2050824810007f03e81c409204101f00c004001e), (25,0x33819a0bb05702b014408003f81f40e2064030815009204501800b804001e), (33,0x17408003f81f408203b01b80c0054020), (56,0xf9079039019a0bc05d82e01600ad0548288124084), (82,0x3e41c80d406082dc15c0a9051024810007f03e81c40c204902080fc060020), (100,0x19c0ae03f81c40de064), (108,0x7903381740ae056028812008003f81f40e2064030815009204502080f8060020), (116,0x10007f03e81c409204502080ec05e02d), (119,0x10007c82e010007f03e81b00d2061028012408a03e01d808003e011), (148,0x8003e41e40d405f02e81700b705702b01440a0049024010808003f81f40e2064030815009204502080f8060020), (166,0xf205d02b81580a204f024810007f03e81c40dc064030815009204501f00c005c020), (193,0xbf40ac051027812008003f81f40e206e030812408a04101d80c005e020), (198,0x7141f20ce06682f81780bb05c02dc1620ae056028814009204802000fe07d038818409204101f00e8060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d00d3c07b4034f01eb00d3c07a4034f093900d3c174c034f080f00d3c1a1c034f063b00d3c069c0353011f00d4c05a40353006700d4c098c0353055900d4c031c035308ab00d4c237c035309e500d4c05f411a901a784078069e0c7601a7831f8069e0c8601a783238069e054e01a783248069e0c8a01a783208069e0c7a01a783438069e039601a782ea8069e015201a784c08069e149a01a7848c8069e01d601a7804b8069e034a01a780638069e118201a784f28069e10ba01a784eb8069e11b201a7805c80c42034b034700d2c059c0ee9014d83ee80536049a014d81278053600f6014d8153805360c92014d8322805360ac2014d834180536100a014d831d805360c86014d831b80536101e014d83238053601e2014d84b08053605a2014d808f805360232014d80a48053600ce014d8369805360a92014d82ac80536046a014d805c805361482014d84558053613c6014d8107825fa008b07dd0022c0934008b024f0022c01ec008b018d0022c0a9c008b06490022c1914008b06410022c1c1c008b01ed0022c07a4008b06890022c0534008b06370022c203c008b05d50022c072c008b00f10022c0114034b098100d2c0864034b000900d2c2a34034b011300d2c0444034b08df00d2c2394034b097504f54060e0fba018381268060e049e0183803d8060e031a018381538060e0c92018383228060e0c820183831e8060e0ac2018380548060e0dfa018380978060e029a018380748060e101e018383438060e0c760183831f8060e0c86018383238060e05a2018380c18069611ee01a5805c8069611b201a583bd806960ca601a580b580696029201a5855a82aca030707dd00c1c09340307024f00c1c01ec030702a700c1c19240307064500c1c19040307063d00c1c07b4030701e900c1c068c0307018300d2c074c13ad01a383518068e03f201a380ca81e4a029b07dd00a6c0934029b024f00a6c01ec029b018d00a6c0a9c029b064900a6c1914029b064100a6c01f4029b01ed00a6c07a4029b068900a6c05340347063700d1c0864034701d300d1c002403470a8d00d1c237c034708e500d1c27ac03470559045f406360ac2018d83ee80636049a018d81278063600fa018d8079806360202018d807c80636122a018d8324806360c8a018d8320806360d12018d84078063601e2018d80c68068e01c201a3806d8068e028e01a3806c8068e00ce01a383d98068e115201a382a48068e0d3201a383b68068e0ece01a3829881e7a031b00f100c6c1f74031b024d00c6c093c031b007d00c6c2454031b064900c6c1914031b064100c6c1a24031b063700c6c2004031b063f00c6c190c031b064700c6c1584031b00a900c6c01ec031b01ed00c6c07ac031b01e900c6c300c031b085d00c6c0634034708a900d1c025c03470149051d406360eea018d84dc80636018e018d85a68063611ca018d80e98002201b30561006cc038401b30147006cc019c01b3054b0524400ce0fba00338126800ce049e0033803e800ce0152003380f4800ce03d600338052800ce001a00338094800ce0ac200338383800ce00f6003380f6800ce1272003382e9800ce019200338153800ce01b2003382fa800ce0baa003380e5800ce0b8e0033801980636031a01a3808f8068e02d201a380918068e029201a380338068e0d8601a381a38068e0a9601a383298068e018601a3846d8068e14b601a384058068e143e01a3856b8068e180601a382ed8068e0ce201a384cd8068e0366065e80c6c02a4031b0a4d00c6c2584031b009700c6c203c031b063b00c6c18fc031b064300c6c19e4031b00c300c6c1f04031b016701a3400ce019200338153800ce0c9200338322800ce0066018d810c8011201b307dd006cc093401b3024f006cc01ec01b3007d006cc032401b302a7006cc192401b30645006cc158401b300a9006cc01fc01b301ed006cc0364031b018d00d1c20140347068300d1c07cc0347064300d1c18ec0347067900d1c18dc0347080f00d1c030c034700f100d1c25840347090f00d1c18640347011500d1c046c0347012100d1c250c034700b500d1c2794034708df00d1c25e41155018d83ee80636049a018d81278063600f6018d803e806360192018d8153806360152018d809780636031a01a380748068e101e01a3831d8068e0c7e01a383218068e0cf201a385438068e02ce01a380b48068e135e01a3804b82932031b07dd00c6c0934031b024f00c6c01ec031b007d00c6c0364031b00c900c6c0a9c031b064900c6c1914031b064100c6c1584031b01ed00c6c1f84031b014d00c6c1a24031b00c300c6c064c031b097900c6c18dc031b079500c6c15641155012982b0804a60fba01298127804a6049a012980f6804a603d60129849c804a60ba6012982eb804a60b8a01298569804a6118e01298038804a611fa01298110804a611fe012982f2804a60d56012982f7804a6035e012982f8804a60e22012982f9804a6041e012983d5804a60f6a01298352804a6033a0129811d804a60e3e01298105804a60b620129800d804a6019201298526804a6023e01298088804a6023a01298033804a60e9a012982a1804a60ab2012986158094a001b07dd0006c093c001b024d0006c07a4001b01eb0006c0294001b05610006c1c1c001b00a90006c01f4001b007b0006c07b4001b09390006c174c001b01dd0006c078c001b01d70006c0794001b01b70006c06e4001b01290006c17d4001b05c70006c0634001b00090006c0034034702a700d1c19240347064500d1c19040347063d00d1c18e40347004500d1c068c034b011f00d2c05a4034b011900d2c019c034b034700d2c1524034b054b00d2c031c034b09e500d2c280c034b068700d2c2a44034b00f100d2c1db4034b024900d2c0884038d01a380548068e149a01a384b08068e012e01a3804d8068e0d0e01a384f38068e13ca01a380078068e137e01a3806982702008b06410022c2004008b084f0022c1a24008b02630022c203c008b01690022c03c41301) (ReplayFast.packedGroup 3 0xa5852680296023e00a580b480296023a00a5803380296156600a582a1802960ab200a581618011611d60c2a8019c04040067083f0019c2004006706470019c190c0c7d000d82b0800360152000d83ee80036049a000d81278003600fa000d80f58003603d2000d849c800360ba6000d805280036001a00338094800ce0066004580c68011603060045802280536029a01a782ea8069e039601a782e38069e034e01a98078806a612c201a9808f806a6023201a980a4806a600ce01a982a4806a60a9601a983b6806a60f0601a98110806a6049201c680d3c072c034f05d500d3c1f74034f024d00d3c093c034f007b00d3c0a9c034f064900d3c1914034f064100d3c18f4034f056100d3c1c1c034f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b50052c0674014b023b0052c1c7c014b075b0052c082c014b011f0052c0444014b00670052c1d34014b0559012a400360152000d83ee80036049a000d81278003600fa000d803d800361606000d85b8800360ba6000d82b080036001a00a583f780296109600a5842480296037200a584f780296142e00a583f880296108e00a5811d802960066) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1eb0052c24e4014b05d30052c175c014b01b70052c1714014b08c70052c23f4014b05e50052c23fc014b06ab0052c06bc014b07110052c17cc014b020f0052c1eac014b) (ReplayFast.packedGroup 0 0x14b07dd0052c093c014b024d0052c07b4014b))))))
def a11 : List (Nat × Nat) := [(6,0x1fc0fc07c83c019a0c105b82b815209203f81f40e20610248104060020), (25,0x3f815c0a303f81c40de064), (34,0x18d02740ba05702b00fe07d01f00f0076032), (82,0x3f01f20cd06082dc15a0a9051024810007c03881b80a004101f00f0060020), (108,0x2c208003f81f40d804101f00ec060020), (148,0x7c83341820b705802b815a0a9051024810007f03e81c40c805002080f8060020), (209,0x19e0cd06082c01520a204e8248122084), (210,0x2f81780bb05c02dc14409204202000fe06e03081780b005001f00e806c020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e28047c1584011f09810047c2464011f00eb0047c03c4011f080f0047c18ec011f068b0047c18fc011f05550047c190c011f00670047c191c011f01630047c2fd4011f06c3042e4012e0ac2004b83ee8012e049e004b81268012e03da004b80f58012e1272004b82e98012e0bae004b80db8012e0b8a004b84228012e118e004b80388012e0442004b80258023e023e008f808e8023e00ce008f82a18023e0aaa008f86158023e0d0608028025c1714009701b70025c260400970a4d0025c08fc0097023b0025c1c44009707b50354400360ac2000d8054800360fba000d812680036049e000d803e8003600f6000d80f58003603d2000d8079800360202000d807c800361002000d848a800360c7e000d8324800360c86000d8322800360c8e000d832080036102e000d8344800360aaa000d80338003601c2000d80a2800361806000d842e800360b42000d82d2800361152000d8489800360f06000d811f800360f5a080e8000c1f740003024f0000c0934000301eb0000c01f4000308150000c02a40003007b0000c2c0c00030b710000c087c000307070000c00340003064f0000c2fac000300010025c212c009707ed0025c21240097039d0025c06e4009709ef0025c285c009707e70025c0ee4009702c70025c2e0c009700e30025c02d40097012303ba400060c9e00018431800060fba0001812680006049e0001803e8000603d60001840a8000617d6000183838000601520001803d8000603da000180f4800061272000182e9800060096000180008023e0116008f8047804e602720181808f8060602d20181809180606030201a782ae8069e00ce01a782ac8069e030601a783238069e0c8601a7831f8069e100a01a7831d8069e0baa01a780e58069e0c6e01a781a38069e018e01a780618069e13ca01a7846f8069e0012080a80c1c230403070b8900c1c1d8c030706d700c1c02c40307057503f5406060c9e01818431806060dde01818324806060c8a0181840780606088a0181831d806060baa018180e5806060c7e01818131806060c86018184608191a0273064f009cc02a402730981009cc1d6c02730919009cc025c0273013900c0c0634030300ed00c0c191c030309fb00c0c190c0303063f00c0c20140303063b00c0c1754030301cb00c0c18dc030301a500c0c02f4030300c100c0c031c030300c300c0c223c0303085700c0c27940303080b00c0c18c4030306c300c0c2a340303066500c0c055403030abd04f3404e60c9e01398431804e6101e01398222804e60c76013982ea804e603960139831f804e6034a01398321804e6118206468047c193c011f08630047c2004011f046f0047c10cc011f063f0047c1754011f01cb0047c190c011f06470047c2304011f018d0047c05a4068d008b83ee8022e049e008b81268022e03da008b80f58022e1272008b82e98022e0bae008b80db8022e0b8a008b80528022e00e2008b847e8022e15ea008b835581eb20003064f0000c218c000307dd0000c1c1c0003024d0000c093c0003007f0000c01ec000301ed0000c07ac000301e90000c24e40003022b0000c017c00030b290000c2c6c000308010000c27dc00030a1f0000c18fc000305db0000c190c000302330000c2cb4000306470000c1fac000302150000c06040003017d0000c02c40003062f0000c0b7400030b890000c0004011700d503a14012e0c9e004b83ee8012e0e0e004b80548012e049a004b81278012e00fe004b803e8012e00f6004b810f8012e03da004b80f48012e1272004b837e8012e0ab6004b802a8012e014a004b80458012e011e004b80718012e023e004b808a8012e02d2004b80888012e0232004b808d8012e023a004b80918012e00ce004b83618012e0d92004b82a18012e0a92004b82ac8012e0306004b80118012e134a004b83ab8012e0c02004b83798012e009601398297804e60a6e01398523804e60a660139809c8069e13c201a783488069e0b2a01a782cb8069e018201a7805881f1a030702d500c1c25dc0307018300d3c180c034f06f503d34038e00aa00e382ad8038e015200e384c08038e0eb600e3848c8038e012e00e380718069e0c8e01a783218069e0c7e01a7831d8069e11d601a784078069e01da01a780d3806a60eea01a9805e806a6018201a9842b806a60b4a01a982d3806a60d8601a980b08012a034f016700d3c0374034f06c300d3c1b24034f075700d3c1804034f069700d3c14bc0f3900e380548038e0eb600e3804b8038e123200e3802a8038e0ab600e384318038e118200e385fa8038e110600e385c48038e00ce00e384e48038e026e00e3806f8038e0a86004a8047c193c011f08630047c2004011f048f0047c10cc011f063f0047c1954011f06430047c191c011f08c10047c0634011f01690047c1d8c011f018503b24022e00aa008b82ad8022e034e008b80478022e023e008b80b48022e0232008b808d8022e023a008b80908022e0246008b80338022e0d86008b83648022e0a86008b82a48022e0ab2008b80718022e0046008b84d28022e0eae008b83008022e0de6008b80258022e0a5e008b829b8022e148e008b82998022e0272008b83488022e13c2008b80608022e0162008b80928022e011607c68071c02a401c704530071c28b401c700c30071c1f0401c706bb0071c02340139008f83278023e0152008f84c08023e0eb6008f848c8023e012e008f80478038e01c601a98011806a6031a01a98076806a6101601a983e0806a6135a01a9806e806a60b4601a98364806a610d201a983ab806a60d2e01a9829781e7201c704530071c28b401c700c30071c1f0401c706bb0071c038c013901a783278069e10c601a784008069e090201a782478069e086601a7831f8069e018601a7832a8069e0c8601a783238069e031a01a780b48069e0f7601a780c281d8a031b098100c6c2464031b00ed04414060e145a0183814f8060e04d6018381a78060e0e1e0183842a8060e1062092880a6c114c029b0a2d00a6c030c12b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x169009cc048c02730183009cc191c02730643009cc18fc02730805009cc200c0273055b009cc155400cd004b82e28012e036e004b84c08012e0eb6004b811f8012e0476004b83888012e0f6a06a88006c000c001b00130006c0004001b00a90006c1f74001b024d0006c093c001b007d0006c01ec001b0b030006c2dc4001b01eb0006c24e4001b05610006c04fc001b000d0025c0a9c009706490025c1914009706410025c012c0273008f009cc047c02730119009cc052402730067009cc15240273054b009cc156402730555009cc1a2c02730817009cc18dc0273080f009cc03c402730a41009cc1b4c0273020f009cc08d4027300b9009cc038c027302c1009cc25fc060500e384558038e12fe) (ReplayFast.packedGroup 2 0x303086300c0c220c030308c100c0c2e240303059900c0c059c0ec5013f8327804fe1006013f821e804fe0c7e013f80c6804fe0c8e0642809cc02a4027307dd009cc09340273024f009cc01ec027301ed009cc07ac02730939009cc174c027305d7009cc06dc02730845009cc01c40273004b009cc047c0273))))
def a12 : List (Nat × Nat) := [(0,0xfe07e03e41e00cd06082dc15c0a904901fc0e20610248104060020), (6,0x7f03f01f20f006683201820ae04901fc0fa0710248104060020), (37,0x5c019a0c105c02b41520a204902000e206e028012408a030), (69,0x1f80f9066830416e0ad054828812408003e01c40dc05002080f8060020), (71,0xc6c17007202d815808003f81f40e206e032018409204502080f8060020), (113,0x17401b80c10510230038018), (156,0x38103f01f20f0066830416c0ad054824810007f03881b80c204902080f8060020), (159,0x2e00fc05b02b010007c03881b80c8061024811406c030), (166,0x3f019c0ac051024010808003f81f00e206e032018409204501800b0040004), (192,0x1da8d5e08003f81b80da06603201840b0054028011407c020), (193,0xe046af0bf058010007f03701840a8050024811407c020), (198,0x3b51abc2e008003881b80c8061024811406002d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14500f9c1dcc03e707d700f9c031c03e700f100f9c0d3403e70a8d0133405760ac2015d83ee80576049e015d81268057603da015d82a4805760ab2015d80df8057601e2015d83eb805760eba015d80b5805760282015d83b6805760442015d80ae807ce03c201f382ea807ce039601f382e3807ce038e01f384cd807ce049201f383cb807ce0efe01f3811e8245203c302e900f0c25dc04e9015d809780576134e015d83bf82452010f07dd0043c1c1c010f05610043c1ffc010f024f0043c0934010f01ed0043c08b4010f01e10043c18fc010f063b0043c18dc010f080f0043c279c010f00f10043c0794010f01bd0043c2014010f05d50043c072c010f03470043c058c010f015d0043c05ac010f00670043c2594010f05490043c152c010f05630043c1d9c010f076d0043c1b4c010f008700f9c14c403e700b903bb40796045a01e5842680796041201e58546819e203c3056100f0c1f7403c3024f00f0c093403c301ed00f0c08b403c308af00f0c195c03c3084d00f0c204403c301bd00f0c077403c3027500f0c0b3c03c3097700f0c058c03c302e900f0c156400cd01dd80de807760fba01dd8383807760ac201dd812780776049a01dd80f6807760baa01dd80e5807760b8e01dd81a38077602c601dd80ae8077602d601dd8033807760a9201dd82a5807760ab201dd80df8077601e201dd83c1807760eda01dd812480776044201c680dfc0b4c037f09770133406f60ac201bd83ee806f60dfa01bd8097806f60c5201bd83ca806f602c201bd80b5806f60a8601bd82a5806f60ab201bd83bd806f60f0601bd8024806f617c601bd811a806f605a601bd810b818aa036307dd00d8c093c0363024d00d8c07b4036301eb00d8c07a40363093900d8c174c036305d700d8c06dc036305c500d8c01c4036308c700d8c23f4036305e500d8c23fc036306ab00d8c17bc036305f100d8c09f40363027500d8c23a40363071100d8c1eb40363086100d8c04bc0363063100d8c083c0363025900d8c180c03630b0d0500404a60fba01298127804a6049a012980f4804a603d60129809c804a60ac201298094806c60b0601b182c3806c60b0a01b18040806c60b0201b183ac806c60d6a01b1808f806c602d201b180a4806c6025e01b18033806c60da601b182ac806c6017201b180d7806c6109203b480d7c1f74035f070700d7c1584035f081300d7c093c035f024d00d7c07b4035f01eb00d7c08b4035f093900d7c174c035f018900d7c06a4035f063b00d7c18fc035f068300d7c22bc035f05d500d7c072c035f084d01a3406260ba6018982eb80626036e018982e28062600e20189847e8062606420189835581eb2025307dd0094c093c0253024d0094c07a4025301eb0094c04e4025305610094c08b4025301890094c047c025301690094c048c025301490094c019c025305490094c152c025305590094c06b4025301a70094c22bc0253063f0094c18ec0253012900d7c212c035f02c500d7c06e413dd012982b0804a6025201a880d6c159c035b056503b8406a60c6e01a98407806a601e201a98555806a60da601a98107806a6046a01a9805c8038a034f084d00d3c181c034f0afd00d3c02dc10a1018983ee80626049e018981268062603d2018980f580626027201898526806260476018980c48069e105e084a80c4c1d64031300f100c4c03ac03130a4d00c4c15840313081300c4c19040313063d00c4c087c0313022d00c4c1f740313024d00c4c091c0313012900c4c10bc0313080f00c4c1a1c0313039100c4c112c0313063b00c4c1adc0313063f00c4c162c0313058f00c4c22bc0313013b00c4c159c031305a900c4c15940313077100c4c273c031300dd00c4c09240313012f00c4c18040313068300c4c0884031305d500c4c072c031305c700e3404ee0ac2013b8426804ee0eca013b80b1804ee02ce013b8033804ee0eea013b8303804ee0ab2013b8118804ee046a013b805b804ee0172013b809d806261156018984288062611ee01898412806260ad6018983158062613ca0189810b81aba025301b70094404e60fba01398383804e6127201398115804e600be0139802a804e6159a0139856d804e607320139850f804e60baa013982e3804e60bb6013980c7804e6038a01398103804e60bca013980ff81f32001b05610006c1f74001b024f0006c0934001b01ed0006c07a4001b022d0006c24e4001b02410006c03fc001b00f30006c0404001b00f90006c2004001b03990006c11cc001b04790006c18fc001b06530006c22bc001b06ef0006c2454001b09030006c1614001b00810006c19a4001b000d009cc04e4031300af00c4c09bc031301b900c4c25dc031301a300c4c0b640313031500c4c1564031300b900c4c019c031301450369404e6049a01398127804e6122a01398040804e6109a013982c0804e60bf201398091804e6029201398303804e6150201398363804e617d20139805c804e608ce01398124804e60e1a0139818a804e60baa013980e5804e60b8e013980c480712001b07dd0006c1c1c001b024f0006c0934001b01ed0006c07ac001b01e90006c24e4001b022b0006c2b34001b0adb0006c0024001b06030006c1bd4001b0a1f0006c079c001b06db0006c2e2c001b05db0006c298c001b06210006c16e4165900018009800061606000185b8800060006000183ee80006049e000181268000603d60001803d8000600fa0001805480006102a0001800080036001a01398327804e617d601398431804e60dde01398324804e60c8a01398320804e6166a0139809c8069e030201a7808f8069e02d201a780918069e030601a783238069e0c8601a7831f8069e0c7601a784018069e101e01a782aa8069e0aba006680c0c193c030300a900c0c26040303075b00c0c24640303009700c0c04fc0303055500c0c0604034f064700d3c190c034f063f00d3c18ec034f080f00d3c1574034f00ed00d3c019c034f00e100d3c058c034f077500d3c1b0c034f00bd00d3c030410ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8782e98021e036200878043805760fae015d807880576037e044680a0c2c0c0283000300a0c2dc40283001300a0c00040283000d00a0c174c0283014100aec212c02bb0a1700aec1fc402bb039300aec08ec02bb00f103ae4050602520141805780506014e01418117805060fba0141812780506049a014180f48050603d60141809c805060ac2014182e9805060362014180438050602ba0141831f805060c760141831b80506101e014184f38050601e2014183eb80506028a014180a0807ce00ce01f382a4807ce0ab201f383b3807ce115601f3810781eba02bb07dd00aec093402bb056500aec159c02bb056100aec08b402bb08af00aec195c02bb081100aec057403e7006700f9c038403e7) (ReplayFast.packedGroup 2 0x43c004c010f00030043c2c0c010f0b710043c0004010f000d0043c04a4010f00af0043c029c010f022f0043c1f74010f024f0043c0934010f01e90043c07ac010f01390043c1584010f01410043c047c010f01490043c019c010f05590043c021c02bb084b00aec0b1402bb01b904f74021e0ac2008783ee8021e049e008781268021e03da))))
def a13 : List (Nat × Nat) := [(0,0x3f81f80f907803341900c105702480fe0710248104060020), (6,0x7f03e41c00cd064030416e0ae054824810007f03e81c40de0610240104060020), (67,0xfe07e03e41e00cd064030416e0ae04901fc0fa0710320104060020), (148,0xfe07e03e419a0c806082dc15c0a904902000fe07d03881b80c20500240104060020), (156,0x1fc0f907203501900c105b82b815209203f812008203f), (157,0xd625d006082dc14408003f81f40ec06e03681840a805002080f8060020), (192,0x2e00fc05b02b010007f03e01c40dc064030815009204502080f8060020), (196,0x3e41e40e406683201820b705682a4144092042012007401c), (211,0x6b10bf058010007f03e81b80c806102a014007c020), (212,0x2fc05f01820ac05102000fa07403881b80c205001e00c0048018), (214,0x58010006102a814008a020), (215,0x5f82f80f906683201820b7054828812408003f81f40e807103701840a8050024010407c03a0180090038018), (216,0xf906803341900c105b82b815a0a9051024810007f03e813809004101f00c0040010), (222,0x64030415808003f81f40e206e030817809004101f00ec060020), (238,0x6783341900c105d82e016e0ac054828812408003f81f40e206e030817809004101f00c0040010), (240,0xcf06683201820ba054828812408402400e8030010), (242,0xd0e1c506683041520a204902440fe06102f815009c048)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa583ba802960c0e00a582ba802960ad207ea8017c0f1c005f00a70017c02bc005f04e70017c25dc05050025808e800960ab2002582a480096045a002583ee800960c9e00258431800960dde00258457800960c7e0025831d800960c6e002580808009600be002581e380096115a0025812780096049a002580f68009603d20025849c80096014a0025822680096005e002583ac8009602d20025808c80096024a002583b680096004a08828017c0bc4005f02b50017c27e4005f06310017c1994005f01010017c193c005f08630017c0f1c005f04f90017c07b4005f01e90017c03b4005f08530017c0494005f01550017c057c005f01670017c05a4005f01ad0017c1d6c005f08c10017c163c005f09d10017c1804005f02110017c00bc025b015d0096c0a0c025b01b90096c05c4025b019704c6404960c9e0125843180496025a01258092805d60b16017583ad805d60246017580d6805d61182017583f5805d60ec6017582ba8181a02bb087700aec14940e99012d81e3804b60eca012d83dd804b6018e012d8273804b606e6012d846f804b603a60008808ec0404023b005f008ec13e4023b07dd008ec24e4023b064f008ec1954023b024d008ec174c023b0067008ec01b4023b011f008ec058c023b011d0096c1d6c025b05810043404760fba011d8383804760202011d802f80476078e011d811680476115a011d812780476049a011d80f680476045e011d805380476015e011d8273804760506011d8546804760d46011d80dc8047606e6011d83c9804760346011d80638047603be011d80ec804760656011d815080476147e02b08043c058c010f011f0043c0384010f064f0043c218c010f03c70043c0f14010f04f90043c08b4010f07dd0043c22b4010f021f0043c0934010f02470043c0294010f075b0043c1d64010f01ad0043c1134010f00ed0043c2304010f06b70043c162c0ec9000d8000800361026000d8320800360026000d85818003616e2000d8001800360fba000d849c800360ba6000d82b080036001a0087859a8021e010e011d808e804b61096012d81d2804b6142e012d83f8804b60aaa012d81c9804b60476012d8033804b601e2012d808f81d72023b07dd008ec24e4023b0087008ec204c023b0641008ec2cd4023b0561008ec0934023b011d0096c029c025b00af0096c0504025b00670096c047c025b012d00aec160c02bb058103ae405060fba0141812780506049a014180f6805060ab2014182aa8050605c20141824f8050612ee07028096c0474025b00af0096c029c025b07dd0096c24e4025b00870096c204c025b06410096c2cd4025b05610096c08b4025b08ad0096c1ffc025b024f0096c0934025b01eb0096c01cc025b00750096c0514025b01630096c1b0c025b01410096c04b402bb063f00aec18ec02bb080300aec200402bb063700aec203c02bb06c900aec279c02bb00f100aec1f5c02bb01e500aec1d8c02bb09dd00aec247402bb012b00aec217410cd012d8409804b60c82012d859a804b60d86012d82b0804b6045a012d83ee804b6049a012d8457804b60cae012d8483804b61022012d80ae804b601e2012d83eb804b612ca012d8426804b60ec6012d857e804b6025a08b880aec204c02bb064100aec2cd402bb07dd00aec10e402bb042f00aec099c02bb00cf00aec2a3402bb00c701a6405060fba0141849c80506010e01418409805060c820141859a8050602c601418361805060ca6014180a28050600ea0141808e80506015e0141812780506049a014180f68050603d601418116805060ba6014182eb80506036e014182e28050600e201418463805060442014180a080576115e015d831f80576100a015d80218200a0283081300a0c190402830b3500a0c15840283022d00a0c1f74028306ef00a0c04e4028307d700a0c2134059d013982e2804e60bae013980db804e6118e01398110804e6047e01398481804e60e22013980ba804e604de0139853a81c0a023b07dd008ec24e4023b0087008ec204c023b0641008ec2cd4023b0561008ec093c023b024d008ec07b4023b01eb008ec0504023b0583008ec161c023b0585008ec1d64023b011f008ec047402730149009cc019c02730543009cc156402730555009cc1a2c0273013900d4405060fba0141849c80506010e01418409805060c820141859a805060ac20141812780506049a014180f68050603d60141811680506019a01418033805060a86014182a4805060a96014182ac805060aaa0141834580506102e01418401805060c7e014184578050602520141809c805060872014180d480506029207bc809cc174c027305d7009cc06dc027305c5009cc01c4027308c7009cc1254027302210615404a602c20129806f804a6035a01a68066c087c019b024d0066c174c019b02470066c01d4019b00e10066c047c019b01630066c06b4019b0a4d0066c1d64019b06c30066c069c019b023b0066c03ac019b00f10066c22bc019b063f0066c18ec019b08010066c203c019b06c90066c1714019b0b010066c08e40d6d008784098021e0c820087859a8021e0ac2008781168021e0fba008781278021e049a008780798021e02020087807c8021e10020087822f8021e08f20087831f8021e0aaa008783298021e115e008780338021e0dde0087848a8021e01c2008780a28021e02c6008781068021e0102008785a78021e0682008780e782d5a001b05610006c0004001b00130006c2c0c001b0b710006c000c001b07dd0006c093c001b024d0006c07ac001b01e90006c0034010f01390043c04a4010f022f0043c029c010f00af0043c021c019b05830066c1614019b05810066c1d74019b06b50066c047c019b01690066c0524019b012f0066c019c019b06d30066c1564019b00cd00a0c050402bb084901da405060fba0141838380506049e014181268050603da014182e9805060362014180a0805760982015d82ea805760396034680a0c1f740283024f00a0c0934028301ed00a0c077403c1) (ReplayFast.packedGroup 3 0xa50017c029c005f00af0017c00bc023b04e7008ec0a0c023b02f1008ec2a34023b0373008ec031c023b0a1b008ec1e44023b0a79008ec1d8c023b0533008ec15ec11e900a580b180296023e00a580708029610c600a580d6802960eb600a583ac80296118200a582c0802960ec600a5848e802960b3208828012c0f1c004b07dd0012c093c004b024d0012c07b4004b01eb0012c24e4004b00250052c157c014b055b0052c1574014b018902264009602020025802f800960c9e0025843180096045a002583ee80096115a0025812780096049a002580f680096023a002582ac8009605e20025801780096004a00a582c180296010200a583ac80296118200a580b480296024600a583b1802960eca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25823d80096078e0025802f8009602020025801280296094e00a582aa80296005e00a5803380296045200a582ad802960aba00a5826380296089a00a580db801c2005f02b50017c27e4005f06310017c1994005f064f0017c218c005f03c70017c08b4005f07dd0017c22b4005f024f0017c0934005f01ed0017c01ac005f006f0017c058c005f) (ReplayFast.packedGroup 1 0x61606000185b8800060006000183ee80006049e000181268000603da000180f5800061272000182e98000600260001800080036001a))))
def a14 : List (Nat × Nat) := [(0,0x1fc0fc07c83c019a0c806082b812407f0388104060020), (23,0x5041f80cd064030415209204001fc0f8071037018409004101f00dc060020), (67,0x5041f80f906683201820b7054824810007f03e01c40dc064030814009004101f00f0060020), (102,0xe285041f20c105b02b815208003f81f40e206e03201840a004c02400f8060020), (146,0x6af2e805f81f80f206a03201820b7049021010007f03e01c40dc067030814009004501f00c0040018), (148,0x35884ec10007f03e81b80c8061028011407c020), (156,0x75638184b819a0c806082d815c0ad05481f40e206d02400f8060010), (160,0x6683201820b6054828812404e0240104072010), (174,0xaa8110028011406002f010004401e00c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed005ec08ac017b0061005ec016c017b097d005ec0d84017b02a9005ec0eb4017b068b005ec07f4017b04ad005ec18dc017b013f005ec030c017b0681005ec0444017b0121005ec048c017b0631005ec1e34017b0665005ec0b94017b08df005ec2534017b097903814023e0c9e008f84318023e0dde008f83ee8023e1272008f81278023e049a008f80f58023e007a008f84c78023e0152008f803f8023e00fa008f803d8023e036a008f85818023e16e2008f80f68023e0ba6008f80e88023e0e0e008f80cc8023e16c6008f84be8023e008e008f80128023e0422008f842f8023e0c26008f846d8023e029a008f8047802f6017a00c180b480306024200c1809180306030600c183ba80306101600c1804680272017b00a9005ec2604017b0919005ec1d6c017b00ed005ec03ac1101008f80308023e00aa008f808080daa004b01990012c0744004b01b50012c174c004b07a50012c1bfc004b05ef0012c1c4c004b05e50012c1c74004b01ff0012c17240f99000d83ee800361272000d812780036049a000d80f5800360006000d800080036007a000d84c7800360152000d803e8003600f6000d80da800361606000d85b8800360ba6000d82b080036001a002580128023e011e00bd82e0802f60b8600bd83f7802f6109600bd83fc802f60e3a00bd80e6802f6047600bd8052802f6149a00bd808f802f602d200bd8033802f6156600bd82aa8200a014b02410052c03fc014b083f0052c2104014b017904054023e0ac2008f80548023e0fba008f81268023e049e008f803e8023e00f6008f80f58023e014a008f81538023e0c92008f83228023e0c82008f8047802f6023e00bd80a4802f600ce00bd82a4802f60a9600bd82ac802f60aaa00bd8345806a2014b05610052c02a4014b07dd0052c0934014b024f0052c01f4014b02250052c07b4014b01eb0052c07a4014b09390052c03cc014b00f90052c0294017b00f1005ec02f4018305f90060c047c018301190060c0524018300670060c1ecc018308a90060c15240183054b0060c1a64018307670060c1db401830a490060c14c40f3d00bd8078802f60fba00bd8126802f6049e00bd803e802f601f200bd8079802f6122a00bd8324802f60c8a00bd8320802f60ac200bd8054802f6044a00bd80f6802f603d600bd849c802f60ba600bd804b802f6017a00c18033803060ab200c182aa80306100600c18345803060c7e00c1831b803060c8600c1845580306055600c184bb8030612fa00c183818030603b600c180ea80306039a00c184f28030601de0682805ec03c4017b00f9005ec03cc017b0561005ec02a4017b024d005ec093c017b007d005ec01ec017b0073005ec01e4017b00e1005ec0514017b07b3005ec1dd4017b08a9005ec1a64017b00bd0060c0304023b014f008ec1a84023b0a71008ec148c023b0537008ec14e4023b079f008ec1bf4009100a583ee80296049a00a581278029600fa00a5807c8029601e600a5848a802960c9200a58322802960c8200a5831e802960ac200a580548029600f600a58407802960d0e00a5831d802960d1600a5831f802960aaa00a583218029600ce00a5832380296055600a580708029602c600a584be80296180600a580ea8029610ba00a584f280296018e0826801ec06d4007b05c5001ec2f4c007b0845001ec1794007b01fb001ec066c13d10025800180096000200258006800960fba0025812680096049e0025803e8009600f6002585818009616e2002580f68009603d60025849c800960ba6002581158009600c20025802a8009600b60025801e8009616c600258401800960152002584be800960c7e002580ab800960c860025815580096054e00258025800961302002583248009601e20025832280096101e0025832081a2a001b05610006c1f74001b024d0006c093c001b007d0006c01ec001b01b50006c2c0c001b0b710006c07ac001b09390006c174c001b01d10006c2d8c001b01350006c0034004b098f0012c02a4004b00250052c011c014b02a70052c0294023b0067008ec1524023b054b008ec1564023b011d0096c18ec025b080f0096c06a4025b00f10096c05241301011d8324804760c8a011d82e9804760fba011d849c80476049a011d81278047600fa011d8023804760152011d80da8047603a2011d809a804760332011d8383804760c7e011d8321804760cf2011d80618047601d6011d85268047602d2011d852780476020206828075c08ec01d700970075c1c7401d709ad0075c172401d7024500e040296015200a5807080296023e00a580b180296130200a5848c802960eb600a583618029601d600a5804b8029610ba00a584d78029617ea080a8023c06d4008f01d10023c04d4008f01990023c093c008f024d0023c07b4008f01eb0023c0904008f00470052c25bc014b072b0052c0864014b06130052c16ec014b061d0052c1a94014b05b30052c17240fb100258054800960fba0025849c80096049e002581268009603d60025800680096036a002580e880096026a002583838009600fa0025803d8009603da002580308009600aa0025802380096054e00258324800960c8a00258320800960c7a0025831c80096002600258078800961302002580888009602320025809180096029200258052800960eea0025830380096004a011d805a804760172011d8471804760202011d8341804760c76011d831b8047613ca011d84558047612f209e68080c0744020307dd0080c24e4020305d30080c1754034100a580a88029611b600a585388029610be00a5811081e92004b00a90012c0744004b07dd0012c093c004b024d0012c07b4004b01eb0012c24e4004b07750012c181c004b02310012c0264004b00b50012c08d4004b00b90012c1d34004b09c10012c083c004b02110012c038c004b09510012c18dc004b01f10012c1a0c0c75001383208004e0c7a001384078004e0d0e0013831d8004e13ca001384c581a0a001b01b50006c1714001b0bd30006c23f40bc9) (ReplayFast.packedGroup 3 0x1810075c047c01d701690075c048c01d701830075c191c01d706430075c18fc01d7063b0075c200c01d7080f0075c155401d7055d0033403060c9e00c18054803060fba00c1812680306049e00c1803e80306102a00c1803d8030601e600c1807c8030603fa00c1857f8030612fa00c183238030603aa00c180e6803060c8600c1831f80306100a00c1831d80306100600c182ad803060a8200c1831b803060aaa00c184f28030600ce00c180638030600f200c180708030602c600c183ba803060c0e00c1841380306016200c1842c8215a017b064f005ec218c017b06ef005ec1924017b0645005ec1904017b00a9005ec1f74017b024f005ec0934017b01eb005ec01f4017b0815005ec01fc017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc182d5803060b5a00c182e0803060b8600c18425803060ff200c181d7803060fe600c1838f8030613de00c1805280306045600c180ea80306146a00c1810580306058e00c180c080306016a00c1808981f42017b064f005ec218c017b00a9005ec1f74017b024d005ec093c017b007d005ec01ec017b01ed005ec07ac017b00bd0060c030401d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd81268003603d6000d8001800360002000d801e80036131e000d80da800361606000d85b88003603da000d82e98003600f6000d803e80036001a008f8047802f6017a) (ReplayFast.packedGroup 0 0x360fba000d849c80036049e))))))
def a15 : List (Nat × Nat) := [(6,0x1fc0fc07c83c019a0c806082480fe0710248104060020), (9,0x19781f20be05b82c015e0ac054828812408401d00d805801e), (18,0x7c83c81c80c105b82bc1520a20490238108036), (30,0x1f80f907903c01c80cd06082bc15a0a9), (35,0x38a0f206683041700b705782a414409203f81c40de064), (82,0x1fc0c1057828c12207f03881bc0c8041), (128,0x3e419a0c105d82dc1600af051024808203a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d70006c06dc00e1000185818000616e200018001800060fba0001812780006049a000180f68000603d600018116800061272000182e9800060002000d80da80036007a000d84c780036001a002f8456800be008e002f80178016e0b56005b82d68016e0b82005b82e18016e0fde005b84258016e0ff2005b81e38016e074a005b83f98016e0e3e005b84f78016e0456005b80ea8016e039a005b82b08016e0aaa005b85158016e0416005b81628016e076a005b80338016e018e005b800b8016e00d6005b80378016e0c2e07f48017c08b4005f07dd0017c22b4005f06bd0017c1934005f01b50017c093c005f024d0017c07b4005f01eb0017c0184005f064f0017c1134005f04a70017c1574005f05550017c016c005f00670017c047c005f002f0043c2bbc010f0aff0043c139c010f05830043c1604010f097d0043c1834010f05f90043c0764010f022f0043c02bc010f0793014140186036a006183ee80186049e006181268018603da006180f580186045a006182b08018600c2008780438023e011e00c1811780306014e00c1805780306028200c1803380306023e00c180a28030602c600c180608034612fa00d183068034603b200d180ea80346039a00d183c98034604ba00d1813a80346018e01bc8060c127c018304470060c03c40183075d0060c1f5c0183058101574023e0ac2008f84098023e0c82008f83ee8023e115a008f81128023e049a008f80688023e0182008f84be8023e03aa008f80e68023e011e00ef8457803be01de00f382aa803ce00ce00f38070803ce02c600f380d68069a01df04950077c0d6c01df00c700de403460ac200d183ee80346049a00d182c1803460b0e00d182c2803460eb200d1808f80346029200d18033803460ab200d182aa803460d1601a88060c1584018307dd0060c0934018300c10068c155401a300670068c038401a3011f0068c058c01a302650068c06b401a307590068c17d401a301a70068c08fc01a300f10068c22bc113100c1812680306100600c1821c80306093e00c1831f8030601e200c1806180306115e00c183ac803060c3200c180b480306024600c182b28069a010f00610043c1584010f022d0043c1f74010f08ad0043c06d4010f024f0043c0934010f01ed0043c07ac010f02410043c03fc010f00870060c08bc018300af0060c043c018301410060c019c018300e10060c0514018301630060c1f5c018300bd0060c0764018301d50060c0734018302090060c099401830ba50060c1834018300d10060c1e4c01830829013a402f612fa00bd84b7802f60c2600ea8043c03e4010f00f30043c1584010f07dd0043c22b4010f024f0043c0934010f0087005ec25f4017b01d5005ec0734017b008f005ec22bc017b06ef005ec2424017b0915005ec240c017b0081005ec1604017b0209005ec17e4017b011f005ec05a4017b0149005ec019c017b0abb005ec15540929008f82b08023e0c7e008f84028023e0c76008f84018023e0c6e008f84078023e0aaa008f84f28023e01e2008f80338023e018e008f854c8023e028a008f80b18023e14f60ba28043c03fc010f05610043c1ffc010f049f0043c0aac010f04470043c1554010f05810043c019c010f011f051d401860ac200618409801860c82006183ee80186049e006181268018603da006180f580186045a006181158018600c20087802a8021e00b6008784be8021e092a008784018021e0546008781d18021e0d160087821c8021e093e0087831f8021e0c6e008780788021e014e0087807f8021e0186008784578021e0d02008783ac8021e0c32008783188021e0232008780918021e0aca008783328021e12ca008783038021e12960087805b8021e0172008783818021e10360087818d8021e11ca0a6a8023c08b4008f07dd0023c0034008f08ad0023c1af4008f064d0023c24e4008f024f0023c0934008f01eb0023c000c008f00010023c00f4008f098f0023c06d4008f0b030023c2dc4008f01ed0023c0744008f07070023c2d8c008f097d0023c0094008f02110023c217c008f06130023c023c008f00eb0023c011c010f02b50043c27e4010f044d0043c139c010f03730043c0a0c010f06310043c2bbc010f00c30043c1994010f0087005ec160c017b008504a54021e045a008783ee8021e0c9e008784318021e0dde008784578021e0c7e0087831d8021e0c6e0087815a8021e13f2008783188021e0cca008782738021e0186008782ae8021e078a0087827c8021e115a008781278021e049a008780f68021e03d20087849c8021e010e00bd8033802f60ab200bd805e80306022a00c180b480306022200c1852280306024a00c1843780306138200c1843580306129600c1829581ab2017b04e7005ec030c017b064f005ec1d6c017b0759005ec03b4017b0883005ec1634017b0125005ec05940139004783ee8011e1272004781278011e049a004780f68011e03d6004780e88011e12fa004783838011e004a004783098011e01d60047842f8011e0422004782e98011e0ac200478023802f6017a00c18060803be023e00ef80b4803be029200ef82c1803be0b0e00ef82c2803be010200ef8033803be150200ef8369803be0ab200ef805c806ba01d700af0499403060ba600c183ee80306127200c1812780306049a00c180f68030603d600c1838380306004a00c1830980306008e00c1842f80306042200c180e88030612fa00c183ff80306036a00c1811680306017a00c180b480306024600c180d680306041200c1817180306037a00c182ea80682017b0199005ec06d4017b075b005ec1d64017b023b005ec03c4017b071d005ec1cfc017b0447005ec099c017b034d005ec1724017b020b005ec2a94017b021503ec4011e0fba004781278011e049a004780f68011e03d6004780e88011e12fa004780cc8011e036a004781208011e01fe00478023802f60e5600bd8223802f604fa00bd82c0802f6044200bd8057802f6147600bd808c82852011f00550047c040415bd) (ReplayFast.packedGroup 3 0x5b82e881ed2008f00a90023c1944008f08630023c03ec008f063f0023c190c008f06470023c21b4008f08650023c2be4008f04350023c0d64008f0a3b0023c2874008f00e50023c1f8c008f06cd0023c036c008f014704e5400be0fba002f8126800be049e002f803e800be03da002f80f5800be1272002f82e9800be0bae002f80db800be0b8a002f8038800be11fa002f8582800be0bca002f847f800be0d56002f811e800be1452002f8388800be0be6002f8107800be033a002f838f800be0416002f82d8800be179e002f8025800be0222002f83a6800be04e6002f8028809ea001b07dd0006c093c001b024d0006c07b4001b01eb0006c2c0c001b09390006c174c001b098f0006c2c94001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2410023c02a4008f002f0023c0194008f022b0023c01ec008f01ed0023c07a4008f09390023c174c008f00470030c2a3400c300090030c180c00c306f50030c275c00c301e30030c079c00c301910030c1b6c00c3005b0030c08ec00c30a3b0030c09b400c303130030c22fc05ad005b849e8016e03fe005b81008016e0e62005b83108016e0e4a) (ReplayFast.packedGroup 0 0x8f07dd0023c093c008f024d0023c01f4008f00410023c0944008f))))
def a16 : List (Nat × Nat) := [(0,0xfe07e03e41e00cd064030412407f0388104060020), (6,0x7f03f01f20f0066830415c0a905102480fc06002080fc060020), (23,0x3f81f20cd06082dc15c0ad054828812408003f01c40a004902080fc060020), (35,0x5c01fc0f907003341900c105b82b81520a204902000fc07d03881bc0c204902080fc060020), (45,0x2000f907403801a80c806382e016e0b00548260120084), (94,0x1e40ee07203201820be05782a414409204201c40c2051), (117,0x19c0c804801c40c2051)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1808f80306023200c1809180306029200c18033803060a9200c182a5803060ab200c180d4803060c7600c18344803060c7e00c18321803060c8e00c18044803060fc600c1833c80306143a00c180608034601e200d183b6803460f0600d1848280346044200d18124803460d0600d182ea80346039600d182e38071a018306510060c218c018306ef0060c1924018306450060c19040183063d0060c1a1c018303510060c237c018301d30004400c60ac200318054800c6008e003183ee800c6049a00318127800c600fa00318328800c610c600318377800c60c9200318322800c60c8200318043800c601e20031801880306147600c1808f80306023200c180a48030600ce00c182a4803060a9600c182ac803060ece00c1836980306041e00c1811a80306017200c18071803060c6e00c1831d803060d1200c1831f8030615f200c183238190a006307dd0018c09340063024f0018c01f4006300410018c02a4006301ed0018c025c0063009b0018c00c4018301b90060c25dc018301a30060c030401a30af90068c191c01a306430068c18fc01a3063b0068c18dc01a308f70068c22ac01a309b90068c03540f5100c1818c8030605be00c184dc8030601aa07a88018c0394006307dd0018c09340063009b0018c025c0063023b0018c093c0063007d0018c0104006302510018c0904006300a90018c01fc0063007b0018c07b4006301e90018c24e4006305d30018c00c4018301d30060c0024018306030060c1bd4018301e30060c079c018301910060c016c0db500318043800c601e2003182b0800c60ca2003180188030615f200c1807b803060c8e00c184fd803060c8600c1831f803060c7600c1831b803060c6a00c184f38030613ca00c183198030615ee00c184d48030601a600c1809e803060eea00c1845480306172200c1832a81c12006300870018c0e7c006304910018c27d4006302730018c1b34006309310018c166c0063059d0018c00c40183013d05384021e086a008784078021e15f20087831d8021e0c8e00878321818fa008f07dd0023c0934008f024f0023c01f4008f01ed0023c07ac008f09390023c174c008f05d70023c06dc008f05c50023c2b4c008f08c70023c23f4008f05e50023c23fc008f06ab0023c17bc008f0a290023c17c4008f07110023c17cc008f020f0023c1a94008f019d0023c1eac008f071f0023c082c008f05b10023c006c008f00410023c012c008f011f0023c0444008f00670023c1d34008f0559012b400d60fba00358126800d6049e0035803f800d600fa00358328800d61606003585b8800d603d60035849c800d6131e0035828a800d6144200358244800d60ff6003582eb800d6036e003582e2800d6118e0035832a800d601260035847e800d6044200358290800d611fe00358339800d6052200358467800d610ee0035808d81d5a001b07dd0006c0934001b024f0006c01fc001b00010006c1944001b0b030006c2dc4001b00030006c07b4001b01e90006c24e4001b022b0006c0194001b000d001ac02a4006b002f001ac00d4008f00390023c044c008f01110023c048c008f00470043c021c01830a8d0060c0024018309d70060c0644018300c10068c03c401a3008f0068c034401df02570077c096c01df00b504dc40346157a00d185128034612ea0a368060c10d401830a330060c09b40183092f01894021e0152008783ee8021e049a008781278021e00fe0087803d8021e0ca2008784318021e0dde008783248021e0c8a008783208021e0c7a0087831c8021e03da008780f48021e01f60087831f8021e0c86008783238021e0fc60087850e8021e06b2008781a88021e145e0087804380306037200c184bb80306034600c1815f8030613fe00c1805a826e2010f092d04d04011e0152004780178011e0fba004781268011e049e0047803f8011e00f6004783838011e0ca2004780f68011e03d20047849c8011e008e0087804380306037200c1837c80306032600c184bc80306131a00c181058030602da00c1806080346011200d18323803460c8600d1831f803460c7600d18400803460c6e00d1802880346115600d1840280346016a00d183d480346143e00d185358278a018306510060c218c018306ef0060c192c01830a530060c268c0183080b0060c0bdc0183062f0060c287c01830a27033e4021e0fba008781268021e049e008780f48021e00f6008780308021e0ca2008780238021e0432008780548021e04560087803f8021e03da0087849c8021e010e00c18044803060c8e00c18321803060c7e00c1831d80306100200c1831b8030600a200c184f380306100a00c1855e80306126a00c182ea8030615ae00c180a580306144a00c1846f80306031600c1811b8030602fa05f68043c1944010f08630043c1bbc010f0a530043c120c010f028b0043c21dc1551006183288018608aa006184078018601120061831d801860c8e00618321818fa008f099f0023c03ec008f00890023c18fc008f06470321400e613020039848c800e601e20039844d800e6101e00398323800e60c7600398321818fa006b00a9001ac00bc006b0065001ac08ac006b0561001ac1f74006b024d001ac093c006b007d001ac01ec006b0651001ac07b4006b01eb001ac07a4006b0939001ac174c006b0241001ac0104006b0251001ac011c006b0111001ac0464006b0123001ac0524006b0061001ac2a34006b0009001ac180c006b06f5001ac275c006b01e3001ac079c006b0191001ac1b6c006b005b001ac07ec006b05e5001ac08f4006b0039001ac03c4006b07b3001ac22a4006b0655001ac021c006b008f001ac0144006b00350060c03f401830a710060c1a740183057903994023e04e6008f818c8023e12be02de8043c02a4010f002d0043c1b5c010f07050043c02e406310039821a800e6146600398136800e606260039801c82ab200c300a90030c194400c308630030c03ec00c3063f0030c190c00c306470030c2be400c307e30030c287406b1) (ReplayFast.packedGroup 3 0x358033800d6006a004782ac8011e0602004784bb8011e125a0298801ac2824006b088b001ac142c006b06bb001ac00dc006b009d001ac02340ee9003184c0800c612320031807682552005f04930017c1f74005f07070017c093c005f024d0017c07ac005f01e90017c24e4005f022b0017c2cac005f0b1b0017c0144005f002f0018c1754006305c70018c287c00630ad70018c176c00630b150018c06cc006305e50018c07fc0f99000d83ee80036049a000d81278003600f6000d8000800360ca2000d8431800360dde000d8324800360c8a000d8320800361606000d85b8800360006000d80f68003603d2000d849c800360ac2000d8006800c6006a00318054800c6008e00318018803060072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd80f58003600f6000d803e8003600fe000d840a80036001a002f8504800be057a002f81ee800be0a2e002f8249800be1116002f8054800be15d2002f835e800be0c8e002f8321800be0c7e002f831d800be0c6e002f8340800be0c62002f8332800be005e00358045800d608ba003582ae800d600620035808f800d6022200358090800d60246) (ReplayFast.packedGroup 0 0xd8000800361606000d85b8800360006000d83ee80036049e000d81268003603da))))
def a17 : List (Nat × Nat) := [(6,0x7f03f01f20f006683201820b705702881240710248104060020), (24,0x1cf8e2a17004001c40dc061024811406002d), (28,0x1da82e00ac04001f40e206e030812408a030), (48,0x3f81a80ce05602000fc07d03881840a804902280c0058020), (67,0x7f02b815807e03881bc0c802c), (71,0x7f02b813809804802000fc071036012408a03801800b805a020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47803a8011e0ca2004783ee8011e12720047827d8011e0caa004781168011e115a0047835e8011e049e004781268011e03da004780f58011e0ba6004782eb8011e036e004782e28011e00e2004784638011e0992004781108011e0a82004784e28011e009a0047853a8011e02620047810b8011e0de20047847c8011e0b0e004782c28011e046a0047805c8011e0d1a004781968011e0426004780bb81d1a006b000d001ac0004006b0b03001ac2dc4006b0003001ac1f74006b024f001ac0934006b01eb001ac01f4006b0815001ac00d4008f00470028c02a400a300510036c282400db04930036c12fc00db0ae70036c155400db006d003bc117400ef055d003bc00c400ef011f0033401b60fba006d8127801b6049a006d80f6801b603d6006d849c801b60ba6006d82eb801b6036e006d8025801b600e2006d808f801b609c2006d82ad8019a00a300a90028c194400a308630028c1bbc00a306490028c191400a306410028c1f7400a309390028c093400a305610028c014400db006d003bc00e400ef011f003bc052400ef0067003bc152400ef054b003bc156400ef0555003bc1a2c0351006d83ee801b6049a006d8127801b603d2006d803d801b600fa006d8036801de0ac200778054801de101200778328801de03da00778120801de16de00778043801de15f200778020801de0aaa00778078801de0c8e00778033801de0c8600778035801de01c20077808f801de028a0077831f801de147600778454801de0c760077804b801de01360077832a801de0c6e007783ba801de1372007783b8801de0e0a0077811b801de17220077811a801de016e00778335801de0fee007784f2801de01c6007780f7801de151a007780fa82c2a00db05610036c02a400db06510036c200400db039f0036c124400db04650036c10d400db063f0036c155400db00f10036c190c00db00670036c191c00db00730036c047c00db01450036c022400db09810036c28ec00db09cb0036c03940d99005182b0801460152005183ee80146049e005181268014603d20051803d8014610120051803e8014603da005180f5801461272005182e9801460bae005180db801460b8a0051803880146118e005181108014600a2006d8036801de00960077808f801de023600778033801de0c02007782ac801de0aaa0077810e801de05ce0077838e801de0e3e007780fd801de02de007782f2801de145205f28036c158400db00a90036c194400db0b6f0036c2be400db00f70036c03f400db00410036c155400db06470036c019c00db06430036c01e400db00e10036c201400db05410036c271400db004d0036c169400db02490036c04cc00db02170036c195400db08570036c1c1400db07870036c19ac00db002d0036c08d400db01ef0036c08dc0e69005182e2801460bae005180db80146118e00518110801460ac200518054801460fba0051812680146049e0051803e8014600f6005183288014610c6005180f4801461002005182328014608e20051831f801460aaa005184e2801460a82005183218014600ce00518098801460266005183238014600ee0051807080146023e00518441801460fd60051842d801460096005182b781b2a008f0b030023c00d4008f07dd0023c0934008f024f0023c01f4008f0b710023c07b4008f01eb0023c24e4008f05d30023c263c008f05170023c1224008f04b70023c175c008f01b70023c1714008f05610023c1554008f00710023c231c008f00670023c1364008f02210023c01d4008f0a750023c2714008f0131052c400d60fba00358126800d6049e0035803d800d616e2003580f6800d603d6003580f4800d61272003582e9800d6045600358032800d6166e0035859e800d6167200358041800d60176003582ea800d613ae0035831f800d6020600358546800d60c86003580f1800d6032200358323800d600e20035835e800d6111600358504800d6005e00358078800d6011e0035802b800d6063e00358381800d6117e02e68017c10fc005f0057021a400360002000d85818003616e2000d8001800360fba000d812780036049a000d80f6800360ba6000d8006800be0b56002f82d6800be1096002f81ef800be0796002f81d0800be07a2002f8424800be0fe6002f80dc800be13de002f850b800be0fe2002f82b0800be0152002f81dd800be1466002f8164800be0476002f8028800be0ab2002f851d800be023e00668006c0004001b06510006c218c001b06ef0006c2c0c001b0b710006c000c001b07dd0006c093c001b024d0006c07b4001b01eb0006c07a4001b022d0006c0034005f04fd0017c22b4005f04f10017c11f4005f08af0017c1584005f063f0017c18ec005f002f001ac00d4008f044f0023c03c4008f00470036c029c00db00af0036c13a400db02850036c06e400db09770036c2a3400db01a30036c0bcc00db03750036c0cb400db05590036c14ec00db00b90036c019c00db006d0060c0384018301450060c1d3c01830a690060c1f5c018307370060c15ec0fd5004782278011e01e2004782b08011e008e00c1857c803060eb200c1808f80306029200c18033803060a9200c182a5803060ab201a88023c1584008f07dd0023c0934008f05810023c28ec008f01190023c0524008f06bf0023c2854008f06c70023c1324008f02210023c0924008f05d50023c072c008f05c700e3400d60ca200358431800d60dde00358116800d60fba00358457800d60c7e0035831d800d6043e00358127800d6049a003580f6800d603d60035849c800d60ba6003582eb800d6036e003582e2800d6150a003582f2800d611fe00358355800d6145200358142800d60e22003582f9800d6015e00358107800d6033a003583d5800d60e3e00358179800d60416003582ac800d60e9a003580348019a005f07dd0017c1c1c005f09390017c08ac005f0adb0017c2b64005f0acf0017c1754005f05c70017c287c005f05db0017c063c005f01c50017c081c005f05e50017c07fc0f99) (ReplayFast.packedGroup 3 0xa17001ac1fc4006b0561001ac02a4006b0555001ac015c006b0a33001ac08ec006b0067001ac047c1475001780068005e0002001783288005e10c6001785818005e16e2001780018005e0fba001781278005e049a001780f68005e045a0017801a8005e09fa001784568005e1446001782788005e08fa001782548005e0ac2001782aa8005e00ae001780338005e00de001780398005e023e001780a28005e008e001782278005e01e2001784b28005e0c2a001783eb8005e09d2001780268005e015e001781428005e12ee001785468005e05e6001781ba8005e002e0051850e801460e0207608026c1d64009b05f90026c160415f1004782aa8011e00ae004782b08011e00ce004780a28011e00f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1783098005e12ba001780448005e0c8e001783218005e0c7e0017831d8005e0c6e001784f28005e00a60017808082012001b00010006c2c0c001b0b710006c000c001b07dd0006c093c001b024d0006c07b4001b05d30006c0034002f0017001ac16ac006b05ad001ac212c006b03df001ac0f2c006b03a1001ac0f44006b03b1001ac1fcc006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1781278005e03d20017803d8005e1272001780f68005e03d6001781158005e12fa001780308005e00fa001780318005e036a001783288005e0e0e001780128005e10be) (ReplayFast.packedGroup 0 0x1783ee8005e049a))))))
def a18 : List (Nat × Nat) := [(6,0xfe07e03e41e00cd064030415c0920388104060020), (11,0xfe07c83341900c105b82bc1580a9051024810007e03e81c40c204902080fc060020), (23,0x7f02d815c0ac03f010407e02c), (38,0xd5e17007f02000e206c028011406002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f808f8013e028a004f80238013e045e004f80538013e015e004f82748013e050a004f84be8013e0c1a004f80ec81e4a008f00f10023c28ec008f07590023c1604008f05890023c272c0d6d00398078800e60ac200398511800e60796003980da800e60fba0039849c800e6049a003980e8800e60e0e003980cc800e612fa00398012800e609d200398108800e610be00398309800e6014e003981ba800e6050a00398062800e6130e003984a5800e6048200398578800e60e56003982c0800e604420039851d800e6023206ce8018c005c006307dd0018c24e40063024f0018c0934006301eb0018c000c0063000d0018c00f40063098f0018c06d4006300010018c2c0c00630b710018c174c006300a90018c00c4007305c1001cc170c0073084b001cc0f7c007307f9001cc0e540073071d001cc1c7c007309ef001cc0754007301d1001cc08ec0073020b001cc0b240073033d001cc0ec400730a3b001cc02d40073011303e8400c60fba00318127800c6049a003180f5800c600fa0031840a800c60152003180f6800c603d20031849c800c6007200318504800c6057a003181ee800c608ba00318445800c60aba0031835e800c60c8e00318321800c60c7e0031831d800c60c6e00318340800c60c6200318332800c6008e0031825f800c60aaa00318033800c600d20031808f800c60062004f85778013e0a16004f84be8013e0c1a004f80ec8013e03aa004f81c08013e1192004f814c8013e03f2096c8023c0af4008f03dd0023c2824008f088b0023c1af4008f06470023c190c008f063f0023c18ec008f06370023c1a04008f06310023c1994008f07dd0023c0934008f024f0023c01f4008f08150023c02a4008f007f0023c01ec008f09390023c0744008f07070023c25f4008f00250023c142c008f02110023c217c008f06130023c2bbc008f00370023c0e04008f02990023c1b64008f0957004e400e60152003983ee800e6049a00398127800e600fa0039803d800e6044a00398328800e61272003982b0800e6008e00398027800e601e200398028800e60aaa00398033800e600e600398070800e6023e003980a2800e60f660039801c8014e1476005384548014e13960053804b8014e01ca0053832a8014e0eea005383668014e0de200368028c02a400a307dd0028c093400a3024f0028c01f400a3007b0028c194400a308630028c1bbc00a306490028c191400a308030028c02fc00a3063f0028c25f400a306430028c075400a301cd0028c191c00a303630028c1a0c00a30a1d0028c1f8c00a301230028c036c00a301470028c28ec00a30a830028c03941105004f80548013e0fba004f81268013e049e004f803d8013e0ca2004f84318013e087e004f84078013e00c2004f831d8013e12fa004f831f8013e03aa004f85ec80d42008f05610023c02a4008f07dd0023c0934008f024f0023c01f4008f007b0023c06d4008f06510023c24e4008f05d30023c0744008f07070023c0664008f097d0023c0094008f00610023c0844008f085f0023c184c008f00f10023c2574008f00890023c191c008f06430023c18fc008f063b0023c18dc008f09e50023c279c008f00c50023c2524008f02410023c1cac008f05bb0023c17cc008f06a50023c16cc008f05c903ec4005e0fba0017849c8005e049e001781268005e03d6001780018005e001a0017801e8005e131e001780da8005e0002001783288005e10c6001783778005e1606001785b88005e03da001781168005e0456001785b18005e12fa0017800b8011e09fa004784568011e115e004782278011e09d20047831f8011e01e2004780538011e006a004784018011e009e0047802c8011e0992004781ba8011e10be0047837f8011e0482004783ac8011e0246004780598011e1162004781798011e1416032c801ac08ac006b01b5001ac1f74006b024f001ac0934006b01ed001ac07ac006b0939001ac174c006b0707001ac0094006b085f001ac2b7c006b0add001ac17540341001783ee8005e1272001781278005e049a001780f68005e03d6001781158005e12fa0017803d8005e00fa001780548005e102a0017800b800d614120035822e800d60a1600358445800d615de0035801b800d6006200358090800d60246003583ba800d60dae00358046800d601620035804f800d60ae6081c800bc1f74002f024d000bc093c002f007d000bc01ec002f0939000bc07b4002f01eb000bc08ac002f097d000bc0194002f0063000bc06d4002f01e9000bc0184002f00f1000bc005c006b00bf001ac013c006b0059001ac00d4008f01130023c0444008f01190023c048c008f07b30023c011c00a300510029c014c00af0647002bc202c00af0643002bc18fc00af0805002bc18ec00af0637002bc279400af014b002bc064c00af0237002bc1c8400af098d002bc062c0dd9005380548014e049a005381278014e00f6005383288014e10c6005380f48014e0112005383f18014e015a005382688014e046e005380c98014e0e42005384c68014e031606ec8028c014400a706470029c202c00a706430029c18fc00a708050029c18ec00a706370029c279400a709e70029c1a0400a7014b0029c29fc00a706310029c08dc00a706650029c14d400a706dd0029c22ac00a708df0029c1c8400a707230029c05ec0c1500518054801460ca200518431801460dde00518044801460fc60051833c80146015a005182688014605160051811b801460c860051831f801460c760051831b80146000a005184558014611be00518390801460e46005180bd8182a000b00b50002c001400a307f50028c02dc0ee10047842f8011e0c26004784ae8011e145e0047853f8097a006b00a9001ac1f74006b024d001ac093c006b007d001ac01ec006b097d001ac1944006b0039001ac28ec006b0241001ac026c006b00e5001ac25bc006b085f001ac184c006b095d001ac0dfc006b0a2f001ac097c006b00f5001ac2754006b0655001ac1bc4006b00d3001ac00dc0059) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d70006c06dc001b08c70006c0884001b05d30006c1f74001b09390006c093c001b024d0006c07ac001b01ed0006c01c4001b007f0006c01f4001b04850006c1434001b0a650006c134c001b00070006c194c001b00430006c1984001b04b10006c2614001b08fd0006c23fc001b06ab0006c0a34001b07110006c21dc001b09b50006c083c001b003b03e44000600060001810f800060fba0001812780006049a000180f68000603d6000181168000616060001849c80006048e000185b8800060002000d80068005e036a0017801e8005e131e0017800b800c600620039827e800e6115a003981e5800e609f6003981e4800e6089e003982b0800e60072004f82548013e0aaa004f80338013e00e6) (ReplayFast.packedGroup 2 0x6301c30018c06ec006302270018c091400610011800b8004608d6001182668004604f2001186008004605d600118008800e60e9a0039805a8265a006305610018c04bc00630c2b0018c01e4006301610018c019c0063062d0018c156405e90017802f8005e00aa046a8006c1714001b))))
def a19 : List (Nat × Nat) := [(0,0x7f03f01f20f006683201820920388104060020), (2,0x702357858023008003e81840a004901b8080032011), (6,0x3e41e00e0066830415c0ad054828812408003f81f40e00600248104060020), (8,0x1e40f006702e815c09c04c02400fe07003501900c205002481040740300150080018008), (11,0x3c01740ae03f81c008203f), (24,0x78033817c0ba05c02dc14c09804b02000fe07d038010407c03b01b00c0054020), (26,0xfe07c83341900c105b82bc1520a2049012008203f), (35,0xbe05c025808003e81e00e4071028012008a04101800b4050022)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582c8822d200530029002ac028c00ab00ab0144400a60fba00298126800a6049e0029803e800a600f6002980148015600720055848d8015600aa006380e98018e11b6006380248018e09b6006384028018e099a006383298018e0c86006383308018e0c8e006383858018e1812006380b380422009300390024c15840093012f0024c1e54009305430024c152c0091005783ee8015e049a005781278015e00fe0057803e8015e00f6005785c38015e1236005783248015e0c8a005783208015e0c7a0057831c8015e043e005780f18015e03ae005780dc8015e00ae006380518018e0156006381388018e05120063813c8018e04d2006384f38018e140a006380048018e00460063831b8018e14060063831d8018e12d60063831f8018e0c86006383238018e0d7a006380c38018e123e006380af81d5a00af01d7002bc078c00af07dd002bc093400af024f002bc01f400af007b002bc2e1c00af0055002bc094400af0009002bc015c00c70063003ac136c00eb0805003ac194c00eb0643003ac198400eb0647003ac1c2c00eb0187003ac059c1805006383ee8018e049a006385c38018e049e0063803d8018e00ae006380eb8018e00fe0063803e8018e00c2006380368018e0046006384758018e00c60075831f801d60c8e06428036c04bc00db05610036c019400db05430036c152c00db0c2b0036c058400db00df0036c050c00db06290036c2e1400db00cb03bd40196123600658324801960c8a00658320801960c7a0065831c8019600ce006583ca8019600ea00658063801960eae0065850180196113a08768031c1f7400c7024d0031c093c00c7007f0031c115c00c702690031c17f400c706530031c031c00c7096b0031c2b4400c706c50031c198400c7054b0031c059c00c7016b0031c1c2c00c70855041640186025e006180838018602160061848b80186018e006184b58018600b20061848f80186005a0061806b8018602ce006184d5801861062006183df801860ae2081c802cc031c00b30661002cc281400b30653002cc168c00b308a1002cc115c00b305ff002cc055400b3009904d44015e1236005783248015e0c8a005783208015e1002005784f68015e14c2005782188015e04e2005782fd8015e0c7e005783858015e1192005783218015e01a6005786018191a00ab0561002ac1f7400ab024d002ac093c00ab007d002ac01ec00ab0029002ac00e400ab0307002ac019c00ab0543002ac152c00ab0049002ac136c00ab0805002ac133400ab0653002ac190c00ab0661002ac191c00ab070b002ac302400ab0167008440126025e004980298012601860049854380126152e004980b08012602ce004980b58012618560049802480156135e0055852480156005600558011801560a6e00558058801560d660055822b81a3a00a700390029c141400a7080b0029c114400a706530029c008c00a706610029c30ac00a701610604400e6020e00398085800e6021a0a5c8014c246c005306490014c1914005306410014c2004005309ed0014c29840053046b0014c10c4005302710014c11fc0053063f0014c29fc005306430014c0554005308950323400460fba001182e9800460456001180148004616ee0011800b800460baa001182e382ff2001b07dd0006c093c001b024d0006c07ac001b007d0006c2054001b007f0006c2c0c001b00010006c2e1c001b00030006c087c001b01ed0006c24e4001b05d30006c175c001b01b70006c1714001b08450006c231c001b00710006c0884001b00170006c00340023048b0008c27cc002303d50008c0ae4002304dd0008c222c00230aeb0008c1af4002306470008c190c0023063f0008c18ec002306370008c1a04002306310008c199400230011001cc178c00730a85001cc196c007304bb001cc04dc1389001184f980046036e00118422800460bae0011847f800460d560011833a800460526001183888004610ee001181078004613a60011801d81f22001b00010006c174c001b07dd0006c24e4001b024f0006c0934001b01eb0006c07b4001b00030006c175c001b01b70006c2114001b00710006c005c001b05c50006c231c001b02210006c01f4001b007b0006c2c0c001b0b870006c246c001b06490006c1914001b06410006c07a4001b05610006c003400230011001cc00e400a700510029c205c00a708030029c1a2c00a704b90029c013c00a7063f0029c18dc00a706530029c02ac00a706430029c198400a709e70029c191c00a709770029c061c00a7093f0029c058c00cd005182b080146002e005182aa801460086005180338014608d60051826d80146100a005180b1801460ca600518321801460cc2005180c38191a009f091b0027c1924009f06450027c1904009f08170027c200c009f04b90027c18fc009f06530027c190c009f06610027c191c009f070b0027c061c009f01670601400e60ac20039800b800e60072004f82aa8013e0086004f80338013e08d6004f81568013e076e004f82668013e02c6004f80618013e021a09dc801cc158400730017001cc246c00730649001cc191400730641001cc2eac00730817001cc126c007304ab001cc04bc0073010d001cc2a1c00730795001cc058400730543061540046160600118001800460002001185c380046036e0011842280046001a001182e2800460bae00118463800460442001182e9800460fba0011849c80046049e001181268004603d6001180f68004600e2001185698004611fa001182f28004611fe0011835580046047a001182f7800461452001182f8800460f5a00118388800460be600118107800460d4a001180ce800460f56001183da800460e3e0011811d800460416001182d8800460b5e0011800d80046002200398051800e6015602888008c1f74002307070008c1584002300170008c09340023024f0008c01fc0023007d0008c01ec0023091b0008c004400730031001cc074c007308db001cc2654007300b5001cc156400730775001cc038400cd) (ReplayFast.packedGroup 3 0x6380b38300a00c308d90030c02e40669005b80978016e0fba005b81278016e049a005b81288016e0ac2005b803f8016e00fa005b803d8016e03da005b80f58016e03d2005b849c8016e0ba6005b81208016e020e005b80858016e00c2005b810c8016e03a6005b80048016e0c06005b837a8016e16fa005b80f38016e0322005b836d8016e0172005b802d8018e03f6006385658018e00c600758323801d60c860075831f801d60c7600758475801d60c6e007583ef801d611be0075805a81dc200c706bd0031c300c00c701470452401561002005584f68015608d600558218801560c7e00558385801560c8600558323801560d7a00558460801561806005580b38015601b2005583df801560c52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d8036801de043200778004801de11ca0077846f801de01720077805a801de0fbe0770803ac169c00eb06c3003ac115c00eb0161003ac008c1855006383858018e030e) (ReplayFast.packedGroup 0 0x6d8097801b60fba006d8127801b6049a006d8128801b600fe006d803e801b600f6))))
def a20 : List (Nat × Nat) := [(6,0x3f81f80f907803341900c105702b412407f0248104060020), (8,0x1fc0f9078038019a0c806082dc15c09203f81c008203f), (20,0xf207803801a80ce06082e816e0ae056028812409004202000fe07d038018409804902080f8060020), (28,0x3c019c07f03801bc0c802f), (36,0x1e40f006702e815808003f81f40e006403081780a8050026012408203e01d80c005e020), (39,0x1e40f006a02d815c08003f81f40e006403081500a004902280f806c020), (40,0x7903c01740ae04001fc0fa07003201840a804101b80c0054020), (41,0x1e40f006702e815808003f81f40e0064030815009c03e01e00ec06402f), (42,0x3c01a80ba05702b010007f03e81c00c2054028012408a04101f00c005c020), (43,0xfc07903c01c00d406082e816e0b105702b01520a204902100fe07d038018409804902080f8060020), (44,0xe820f2078038015809004001fc0f4070030814009204501f008003e00e), (45,0xf9078038019e0cd06403041740b705802b81580a9051024812008003f81f40e006f030814009204101f00ec05e020), (48,0x3c013808003f81f40e6070037018407c03c), (49,0x1d00d5e0d404001fc0fa06403081500a004902280f805e020), (50,0x78028813c09204802000fe07a03801b80c204101f00f007003001780a8040004), (54,0x5d007903c01a80cf06082f81740b7057028812409004202000fe07d03801b80c2050024810407c03b01800bc054020), (58,0xf005d02b010007f03e81cc0e006e01f00f007602f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15002dc028c00b70091002dc02ac00b70095002dc00a400b7005b0030c06e400c3006d0030c25dc00c301a30030c018400eb0647003ac190c00eb063f003ac18ec00eb0637003ac279400eb08ab003ac23dc00eb00c7003ac26dc00eb00d503d4401860ac20061848d801860c9200618322801860c820061831e801860c720061803a8018600c200778329801de0cc20077803b801e60e1608c0803bc158400ef0347003bc058c00ef0167003bc019c00ef09b7003bc156413f90075835e801d602160075848f801d6159600758330801d610ca06528036c072c00db05d50036c17d400db07dd0036c1c1c00db05610036c093400db024f0036c01f400db091b0036c07b400db00390036c236c00db06790036c0d1c00db06430036c058c00db01670036c18fc00db00670036c1b5c00db09b70036c18ec00db05590036c08d400db032f0036c18dc00db017300714016e1236005b83248016e0c8a005b83208016e0c7a005b831c8016e13ce005b85028016e1406005b831b8016e12d6005b831d8016e0c7e005b83218016e0c8e005b835e8016e030e005b848f8016e02b2005b80af8016e1056005b83ab8016e042e005b811080722005305610014c1f740053024f0014c0934005301ed0014c213c0053047f0014c09c4005309770014c06e4005302db0014c068c005305590014c0c5c005300670014c0384136d001580e5800560baa001582fa800560fba00158383800560ac20015812680056049e0015803e8005600f6001580f68005603d6001580f48005600520015802b800560c8e00158321800560c7e0015831d800560c6e001584078005613ca001580638005600b6001580dc80056002a006d84bb801b60346006d8455801b611ee006d805a801b60ab2006d84db801b601c20066800ac031c002b0039000ac202c002b0347000ac0694002b00150036c059400db008d004e401960b8e006580e5801960baa006582fa801960fba006583838019612720065850f8019615ae006582ed8019603660b14802dc279c00b701cb002dc175400b705f5002dc1f7400b70707002dc093400b7024f002dc01fc00b7007d002dc031c00b7096b002dc016c00cb00650036c247c00db06610036c016400db05a5032940196068e006580d28019602aa0065804c826a200b700c7002dc279c00b70635002dc158400b707dd002dc093400b7024f002dc01ec00b707e5002dc00b400b700e1002dc035c00b700d3002dc019c00b7082b002dc1d8400b70abd002dc1f2400b70559002dc085c00b70215002dc199400b7000b002dc22ac00b70ac5033b4015e00c6005783308015e0ca6005782be8015e159608648024c07fc0f99002980e5800a60baa002982fa800a60fba00298383800a60ac200298126800a6049e0029803e800a600f60029848d800a60c9200298322800a60c82002980f6800a603d200298400800a60d12002984f6800a614c200298218800a60c7e0029831b800a60e1600298321800a60c8e0029835e800a6180600298460800a601c2002980b3800a601a600298033800a6068e002982ac800a610fa0029816d800a608fe002984bb800a604e200298464800a606aa0029846f8002200330b03000cc000400330011000cc1f740033000d000cc263c0033024d000cc093c0033007d000cc01ec00330b87000cc000c003301ed000cc07a40033022d000cc24e400330057000cc00a400330049000cc028c00330091000cc006400b70053002dc136c00b70805002dc133400b70653002dc190c00b701a3002dc198400b70647002dc0c9400b7070b002dc061c00b708c1002dc059c136d005383ee8014e049e005381268014e03da0053800c8014e1236005383248014e0c8a005383208014e0c7a0053831c8014e025e005380298016e151a005b84bb8016e0346005b84698016e0ca6005b83308016e00b600658323801960c860065831f801960c7600658475801960c6e006584f28019611ee00658063801960172006583ef826da00b7070b002dc158400b706bd002dc061c00b708c1002dc247c00b70167002dc1e5400b709b7002dc156413f9005382b08014e0072005382828014e1016005380298016e0ca6005b82a18016e0cc2005b80338016e02c60c08800cc246c00330649000cc191400330641000cc1a240033046b000cc11fc00330637000cc04bc00330a8d000cc068c003309e5000cc23dc0033084f000cc02e400330019002dc29b4136d004983ee80126049a004981278012600fa0049803d8012603d20049802a801260092005b826d8016e100a005b83298016e0c86005b83308016e00c606468024c1f740093024d0024c093c009301e90024c01ec009300550024c01f4009301ed0024c08b40093012f0024c012400b70a8d002dc25dc00b701a3002dc234c00b70653002dc198400b70063002dc191c00b70643002dc18fc00b7063b002dc23ac00b70637002dc279400b708ab002dc23dc00b700c7002dc02d400b700b9002dc1f7c136d004982b0801260072004980248016e00ea005b80618016e0ca6005b84058016e0cc200628014c1584005307dd0014c09340053024f0014c01f40053007b0014c00a400b700ab002dc09c400b70279002dc09a400b709e7002dc281400b7012f002dc008c00b70637002dc1c2c00b7063b002dc18fc00b70643002dc191c00b706bd002dc061c00b708c1002dc247c00b70161002dc1e5400b705430615400a60fba00298126800a6049e0029803e800a600f6002980f4800a612720029802a800a60052005b826d8016e100a005b83298016e0c86005b83308016e00c606468014c1f740053024d0014c093c005301e90014c01ec005300550014c24e40053022d0014c07b400530029002dc158400b7007f002dc01f400b7012f002dc016c00cb00750032c194c00cb06610032c018c00cb06470032c190c00cb063f0032c18ec00cb08eb0032c18dc00cb006d0032c074c00cb0065003bc279400ef0543003bc031c00ef06c5003bc05840089) (ReplayFast.packedGroup 3 0x7030014c2afc04d10019823f8006604e200198546800a2002b091b000ac1924002b0645000ac1904002b0b35000ac1584002b004f000ac0154002b0555000ac0144002b0067000ac0514002b0163000ac0054003304db000cc201400330653000cc190c00330661000cc018c0c8d0015829e80056025e00158015800560046001584de80056156e0015822b80056053a0015846e80056148606a08008c1f740023000d0008c263c0023024d0008c093c0023007f0008c01f40023007b0008c2c0c002300010008c2e1c002300030008c07b4002301eb0008c07a4002309390008c174c002307070008c0044002b0019000ac17d4002b05d5000ac072c002b05c7000ac0124002b05e5000ac0194002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24d000ac093c002b007d000ac01ec002b01e9000ac08b4002b00150014c028c005300910014c02ac005300190014c00a40057049b0015c136c005708050015c1554005706530015c190c005700670015c1984005706470015c058c030d0029848d800a60c9200298322800a60c820029859a800a6003200298097800a60052002b80dc8014a0053) (ReplayFast.packedGroup 0 0xac246c002b0649000ac1914002b0641000ac2cd4002b0561000ac1f74002b))))
def a21 : List (Nat × Nat) := [(8,0xfe07e03e41e00cd064030416e0ae05102480fe07d0248104060020), (10,0xfe07903c019a0c105d02d815c0ac054828812408003f81f40e00610248104060020), (12,0xf0066830415c0a9051024810007f03e81c00c205802a013808203e01800b8040010), (36,0x3e41ce0be05b82c8152036), (43,0x1abc1e40f007303901a808003f81f40e006403081500a004902280f805e020), (50,0x3e41d60d406082ec16e0ae056027c124041)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6610007c017c001f000d0007c1124001f00110007c1754001f05f50007c1c2c001f08c10007c093c001f024d0007c07a4001f06670007c0f0c001f01eb0007c1c1c001f01cb0007c171c001f00490007c1794001f00650007c0dc4001f000f000ac0a04002b0015000cc059c003300db000cc051c0033002b000cc285400330a11000cc08840033024900e3400560c0e0015855c80056016e0015805c8005605de0015833680056162e03288007c08b4001f07dd0007c22b4001f04770007c24e4001f04f30007c194c001f06610007c0044001f070b0007c2304001f02b30007c0f0c001f03c10007c246c001f08af0007c18fc001f063b0007c18dc001f06810007c18c4001f06650007c017c001f05610007c093c001f024d0007c07a4001f000f000ac005400330583000cc161c00330085000cc232c00330329000cc0064004700670011c1564004702ef0011c2384004708730011c16fc11e1001980078006600d2001980378006600e6001983aa800660ec20019852b800660a5606e0800ac1af4002b091f000ac061c002b0aaf000ac0554002b015f000ac1d4c002b0755000ac23b40ef1001183858004611820011802f800460ac20011835e80046098a001180978004600460011852f80046123e001180c3800460f2a001180b0800460a860c2a8006c246c001b022d0006c1f74001b08af0006c18fc001b063b0006c0f0c001b021f0006c093c001b024d0006c07b4001b01eb0006c24e4001b05d30006c175c001b01b70006c1714001b0ad30006c231c001b00710006c0884001b04c50006c010c001b012f0006c200c001b0a850006c1794001b08ff0006c1aac001b0a290006c17c4001b05ef0006c0a04001b07ad0006c1c44001b05f30006c0ca4001b020f0006c1a94001b019d0006c1eac001b00b90006c2c34001b071f0006c1f7c001b08b30006c16c4001b05af0006c1f0c001b01d30006c07dc0061000b85818002e0002000b85c38002e1236000b83248002e0c8a000b83208002e0c7a000b831c8002e0006000b83ee8002e049e000b81268002e03da000b849c8002e0ba6000b803d8002e001a000b84c78002e0016001182d5800460b5a001182e0800460b86001181eb8004607a600118425800460736001183f9800460ac200118329800460372001184f78004600be00118533800460cc20011838f80046016a001182ac800460fce001181058004600ce001185c18004600d600118070800460ea2001183d4800460dae0011810980046060a0011811a800460bb2001180b980046032a07408005c1f740017000d0005c263c00170b030005c000400170b870005c000c0017024f0005c0934001701ed0005c002c0023048b0008c11640023005f0008c157400230011000ac028c002b0091000ac02ac002b0095000ac141c002b0293000ac25dc002b01b9000ac0bfc002b01a3000ac1564002b0337000ac019c002b006b03d4400460fba0011812680046049e0011803d8004613e600118445800461706001182ae8004603d60011803e80046102a001185758004600be001180f48004610120011858180046170e001180f68004600220015800a800660976001982aa8006600ce001983ca8006601c2001983ba800660dae00198058800660aea081c800ac1374002b05d5000ac27cc002b088b000ac1af4002b0647000ac190c002b063f000ac0934002b024f000ac01ec002b0b83000ac147c002b05d3000ac1c1c002b01cb000ac171c002b01a5000ac02c4002b00b5000ac19ec002b02ff000ac0804002b017f049d400460572001181ea8004613e600118445800460d7a00118323800460c860011831f800460c760011831b800460d0200118318800460cca001183ee80046049a001181278004600f6001185c18004603d60011803e80046102a001185758004600be0011803f8004603da001180118004600220015800a800660a0e0019835d800660eae0019806e800660142001983ba80066011a009c800ac0ae4002b03d5000ac27cc002b088b000ac1af4002b0647000ac190c002b063f000ac18ec002b0637000ac1a04002b0631000ac1994002b005f000ac1f74002b024f000ac0934002b01ed000ac2a34002b0977000ac0dec002b02ff000ac1c04002b055905684004605260011855e8004610ee0011801d81d5a001707dd0005c00340017098f0005c09340017024f0005c01f40017007b0005c2c0c001700010005c2e1c0017091b0005c1924001706450005c1904001700030005c07b4001709390005c1584001700110005c2cd4001700150005c002c003300a3000cc0244003300ab000cc0064005300290029c013c00a700670029c01ac00a701630029c00ac00a706470029c202c00a706430029c18fc00a7063b0029c200c00a7063700284013e0fba004f81278013e049a004f80f68013e0aaa004f849f8013e12ee04aa8015c061c005706610015c194c005709230015c2a341255002982b0800a60e06002984f3800a6140a002982aa800a60c6e00298033800a60c76002980b1800a60c7e002980c3800a60c8e06428005c246c001706490005c1914001706410005c2cd4001705610005c1f740017024d0005c093c0017007f0005c01f40017007b0005c07b4001701eb0005c07a40017004f0005c1554001700670005c01a40017006b0005c0384001701630005c00a40017002b0005c191c001706430005c18fc0017063b0005c18dc0017080f0005c002c00a700510029c00e400a709230029c049c00a706530330401460372005185468014612ee005180d18014613ca005184558014611ee0051829d829ba001709e70005c002c00a309af00284002e13ce000b804c8002e016a000b83aa8002e0e9a000b84558002e12d6000b80058014e13ca005385058278a00a30b850028c26fc00a301cf04f2400ae00c6002b802b800ae1806002b8330800ae0bc6002b8338800ae0ca6002b82bf8198a005308010014c27b40053063f0014c1c2c005306430014c300c0c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x91f000ac0384002b0167000ac051c002b012b000ac04bc002b0067000ac1974002b04c5000ac1554002b05d5000ac200c002b0baf000ac0194002b0347000ac031c06e1000f82758003e08ee000f802f8003e001a000f82248003e1236000f81168003e0fba000f84578003e0c7e000f831d8003e0c6e000f849c8003e09e6000f83298003e0cc2000f83858003e0ac2000f81e18003e115a000f81278003e049a000f80f48003e0cce000f84608003e0022000f8007800561006001582aa8005600ce00158070800560c0e0015855c80056016e0015805c8005605de0015833680056065200158470821ca001f04eb0007c08b4001f07dd0007c22b4001f04770007c24e4001f04f30007c194c001f) (ReplayFast.packedGroup 0 0x2b05a9000ac1594002b0081000ac06b4002b09cf000ac19bc002b))))
def a22 : List (Nat × Nat) := [(5,0x1fc0fc07c83c019a0c806082b812407f0248104060020), (6,0x1f20f006683201820ad054824810007f03e81c00c204802080f8060020), (7,0x3e41e00e006683201820ae054824810007f03e81c00a80500240104060020), (8,0x74035783c01900ba04001fc0fa070030815009004101800bc05a020), (10,0xe806ed31a07141f20f007203501900c506082e015c0ac051024810808003f81f40e006102e01540a004c024011408203e01e00c005e020), (39,0x7803341820b605482881240910380138082039), (40,0xba011806783341820a905102481220840308124070037)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1558 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1558 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1558 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1558 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1558 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1558 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1558 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1558 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1558 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1558 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1558 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1558 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1558 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1558 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1558 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1558 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1558 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1558 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1558 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1558 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1558 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1558 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1558 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1558 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1558 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1558 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1558 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1558 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1558 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1558 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1558 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1558 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1558 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1558 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1558 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1558 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1558 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1558 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1558 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1558 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1558 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1558 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1558 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1558 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1558 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1558 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1558 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1558 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1558 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1558 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1558 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1558 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1558 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1558 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1558 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1558 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1558 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1558 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1558 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1558 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1558 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1558 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1558 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1558 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1558 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1558 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1558 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1558 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1558 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1558 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1558 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1558 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1558 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1558 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1558 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1558 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1558 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1558 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1558 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1558 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1558 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1558 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1558 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1558 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1558 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1558 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1558 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1558 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1558 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1558 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1558 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1558 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1558 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1558 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1558 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1558 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1558 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1558 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1558 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1558 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1558 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1558 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1558 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1558 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1558 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1558 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1558 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1558 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1558 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1558 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1558 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1558 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1558 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1558 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1558 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1558 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1558 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1558 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1558 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1558 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1558 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1558 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1558 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1558 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1558 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1558 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1558 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1558 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1558 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1558 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1558 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1558 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1558 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1558 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1558 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1558 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 25, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1558 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8729) : outRef i%2≠0 → outRef i/2<1558 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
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
      · by_cases he51_59 : i<3776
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
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases he59_63 : i<4032
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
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
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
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
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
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
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
        · by_cases he102_106 : i<6784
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
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
        · by_cases he110_114 : i<7296
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
      · by_cases he119_128 : i<8192
        · by_cases he119_123 : i<7872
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
        · by_cases he128_132 : i<8448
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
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
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8729 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8729 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8729 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8729 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8729 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8729 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8729 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8729 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8729 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8729 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8729 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8729 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8729 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8729 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8729 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8729 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8729 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8729 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8729 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8729 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8729 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8729 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8729 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8729 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 22, newAt (1536+i.val)<8729 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1558) : newAt i<8729 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
