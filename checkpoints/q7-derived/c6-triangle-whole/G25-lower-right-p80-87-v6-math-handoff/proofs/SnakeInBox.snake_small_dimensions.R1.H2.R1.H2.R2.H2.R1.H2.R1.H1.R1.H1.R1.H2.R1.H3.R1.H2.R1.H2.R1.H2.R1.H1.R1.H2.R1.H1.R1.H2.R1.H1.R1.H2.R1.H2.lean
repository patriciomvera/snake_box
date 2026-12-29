import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1584fde3860e173c445573c40e0483ee0ec83460c482bcffd83ae0d082b827e09f4e7309f027a39ac27939aa0ad34f0d47057c15d34f815c34f4bfe2214a0f214885127ba0ac82ac6a20be08ef09a820408001ff08041541bf41521be824d0bf82470918212082020507c813504cc132 else (if page < 2 then 0x5913ef4fb80f74f480f44f3d3cd4f300f14f153c34efa11b844e10983fa0ef831e0b2825cb782de50292e8cc0241c8bf12fc0bf74b40bf9419cb2f3fa0ff92cb8fea3fbd14184208cc39508cd23e4e7a39e210783b46ca1b2cd241c58d4d1c34d4c1c487131544e261574f293844e10 else 0x82d4c152cf8b3f54a952654a0a292894a3228a14b928c4a2728c15c322888ab228544e229d59722a544d56b144c81e144815e94b35458576511144352c14af50fa10b83c60b40df03800dfe100832030b0c293cb4f1c2880a1d46a0a11462518545108553c408513c1084d3ba4ee4168)) else (if page < 5 then (if page < 4 then 0x495569785d616b855214f850612a846210e84120f483320b7571d15e457516345995b559fa16a854e14084a611f843610383ce0b64019003405d004406500554e4f393cfd4bd3d18f3e599cf455308f445304e3b38e8e435158e3838f945338f566438e4e405154e3f515215284a210c else 0x71c5a3267299cd67319c763e1c3d6ec5ba960a5ba66e9588d670d8926245954654d88b66e99be66f5817638d95b65657ad5eb17ab5e857a05e7d80d4d993674db563a4da136e4dc96d24da536f4dcd6d34dda17a85e617785b6156850e12c84415fc85e217685b212b843e1054919245) else (if page < 6 then 0x7dd9aad6ab1aa77dcdf9b65f1f4a4f713db4f993e44f8d3e24f857dd7cfdcd74d3d3a64ea13a34ea93a44eadcf44e953a74ea5cb978cdcc378edcba72f5c37481d20d498125a445d118446916d45c116a7625aa06a21a866a55a946a05a9865c59066415de277798ad760d840699dc05 else 0x8700f87ca9f2b7cb9f2c7cbe01f7cc5f2d7cc20207cc9f33808e04f81320467b91ee37b9a0087a2de917fb9ff080d5fd37f55fd17f4a03880da0407865e227ec9e1e7eb60297ec5e2080f9dce7735dd47e11dd07e0dcce7345fbf721dfa8722600170bdf7c70adc2e7099ab06aa9aa9))) else (if page < 10 then (if page < 8 then 0x503461547cd1e63f085fa3edcf003bf05ee17b45e917885e11768cbd18d46251880afc2bb449212bdf384edd7445cd97185c516fa5bd56db5ac96a45a6168c59fd66d590960057a95dc572d57253114744b9d29b429d092408cf483a04e443554d0d2d5890622bc71c1abc5830edc310 else (if page < 9 then 0x204c81b1ff07f01fb87df1f507dd1f487cf1f387cd1e887a11e807a61e7879d1e7079b1e687991e4c7921e447961e3c78d1e3078b1e287891e187821e0477f1e1477d1dec77a1de47761dc47701fd87ed1ce47371ccc7311ca47281c9d7045bf96c25af962258454e6538d4d952954a1 else 0x47d11dd47451c846fcf843b249cf26f89bd27109b026a09ad267499b26589852628982260097f257495c256c960256095725589552550953253094b252894f251c9452510943250894124f893a24e493824f493624d493424cc93224c492e24b49b6268c995257c94e24ec8262054814)) else (if page < 12 then (if page < 11 then 0x3af8eb73ad8eb53ad0eb33a34e8c3a28e893a20e8537b8de1377cde33760dd33730dca3714dc33708dbf36c8dab36c0da8369cda63694da43600d7e35f4d7c35e8d7835a4d673594d64358cd6135656ba58ad61858494e753694ce52994a2527948d51f143850b942a508941850391f7 else 0x524947750214034c9d32d4c8130d4c4d30a4c053044be12fc4bd92f44bb92ec4ba11b74330fc03f24fc53eccfb93ea0fa63e8cf973e70f8b3e24f853decf733dc8f713de0f6e3db4f6c3dacf603becefa3c1cef13bbcef43b98eea3b84edb3b64ed73b48ecf3b28ec73b0cec03ae8eb9) else (if page < 13 then 0x59f4caf59a56665988904575d46f575546e574871b4ff471a56c15ad4fed5ab4f453d018f40a34a48a224888a1f3cb5220464c89a38b513f2258e2b44f46ae34306a54a64d0742986a834150a0340ccff33f4c5431186a31a70280092013187021bc5b0161353914d6528149a5255493 else 0x7bddeb179d5e7079b97d45f4dd5774add22745dd165eedb7a6d2db036bd1af363798d660397d55ef57b35ec57ae5e9d7a56c698ff63c58255f497ba59ad59f59a96f35b816df39f4e8051cce7f5a554715a44d545000d5359f0d5259e567734213d6342d3d559a0d0a4f51665598d696)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x601544280b6058814a04177c603f80f5f677631f6580b9d617d4df527d46025744dd3e74f5d3c80c5d3b80a20247155f91714e0026efdfe97d41fe17d3dfde7d39fdc6ba80016d71fef7fa9b5b7f8dfdb5e59c807bcdc7f7841ec671f1e0d7b15c1f7ad1c1e7711c187701e806dc1b8e else (if page < 16 then 0x79f91375cd172b86e61b286c61b086ba1ad86b21ab86aa1a986a21a7869a1a5861971e6f5143a7db41c97e55aed6bb1acf74508d06d3d7225ce9faf5c84df56c54b716c5dafc4554fdc7dc9b713f68fdb2f607802f5118341393290b853717461b9566f1a5f74e9a2772b974a74cdf21 else 0x1117d12e7da72600c01c1a1c6841a086811a0067f19f868619ec68319f15624ebd26a4258cf844c8fd13c2cdf82f8d35d4864c43310869958e157d56a950f278883459bd676598165f57414ac00b45a85ad568d5b456905a3c036013543b5c1d7035c356dd5b716de4d81f137b0d21c)) else (if page < 19 then (if page < 18 then 0x6b3976e0a356ca5d04362773ceed52f9fd74b7164e86d9b894f9d78e7af57ef5fc083662759ac3d2413900ddfb363d205564c1d695b3cba20419144076daa464fdc225d6d7b75dc4bc15c020543c8cf337c1d02675e9012521527754cd9174078f1564acf4186d134e54d16b34009d11 else 0x61781c856e9c5b7971e550b6dce46139ce67959e59795dea86189eff7c01f0261c9d437db1d997669f687e61dfa65099417535755780186c77c194480257e373197236d9171386f539520c56cd21bcfe10db8cdd75411755d2cf246d95bed7441aeb01a5ae82db9ee879d92640d50f37) else (if page < 20 then 0x337c2cf0b381c307002d34601181461c2e34ac12b10ce435e0d7504d557105441403310d70369794c2c306706500665ca20a906670ab017b6a399476951ee27a69ede7899ce86491e278075eed5e759ff61d1879653594f76398806541ff27ac1ea95775efe7c15ef17bb9bce7da5bcd else 0x8e1bfc44a98697af9eae739da895ee5bf7616191d61e187b63b1ed3690ce370691ecd7ba9a1d76b5c4f7c91c33619de7b5ffd8c963357947afd7f97f68b772e0cb5768d8a0821ec64d3ff918549b50490988ce06d202ae06681d911f01da0b813b04ae02a60d84bd7556cbd50704cc9))) else (if page < 24 then (if page < 22 then 0x50f557e35bcd70581d47e51fd0215d316ea750572655e4a123f89ed775016191ac9be70ac8f9d3fb11105cc16330da01de5b2dafb4d319275ed97e644313ac22902723470856345124e199933f0354cc808e42350488d2d34b0e6233c4cf433c8ced33b0ceb1bb46ee1a5411f08cccf0 else (if page < 23 then 0x18cd1f19261be4a90bc2591557a5615d304b39cad7481d354a7d52437dd51c043072b54f90c743457320cb8db10675d315029d2e74d1bc474fdec7738c8aa69792497395384747966e560551f5481fd837f0f5c5984f0c3f4935e50f151052b54ae3c34dfa54455944d7d21b44d0fd3 else 0x5475d0972c4e35383468d76a9ab11ac488b09902745b403e741c08500131aef593436568314bf3359af0306c1e586dccc519286a6682cbdc69e49df262d91c353cd4e39f1abd58d858476595844c75b63503d41020c8816213e1bb3fcc05b01782a91f8d127593140519385d90170033)) else (if page < 26 then (if page < 25 then 0x6891d2f74e5a760da8376015858b0dc03196ad022f0d9ccde215089d0d80672283867706a0ba7387cd132dc8e773440cd9287122d48b81aa0cf8e4b0dc8b12071025f7bed16576496314451a9664b978a549563246d48906941c7b43e0f254481d323fed07741ad07941e192c40f003f else 0x6f8193206781a71b4015a5840cd33349234413c2653ffd252490866038d917b5885a4161e949769e12f21facdad6fd0f7455fcde441e912369dd19a69cce4934686b5381d1fa3d001cb5c75a5d5b25a4911e87453e40f791fe16c53e3d5767361aa56a8da395c256cc2781aa643c566c) else (if page < 27 then 0x6f93922f0c73c21fd2db5478bb935580eb38a83fe69853a12e51d454e4d7d874d9bf672392d16b41b256a89e9c765528d4e7d1fb3fe17c37651adf594565241041ce5c9ccca380cb9806d03630d6dade212d1466aec1bb042c05a6b98ccc214c89e3334dfe5fd0e9668eda0e4874874 else 0x870c07c2e38b8c57d4b542dd53bb59783fd2e451394f24b8f37bda5c2e29da34b00b6847fd3a24001ae2597036d425110e2e582da40e4bb3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x42e039b4b450610e0426488a487588a5a5764edf204e61aac41045737404bac0e699010d8902b0dddbb888a5af057e99007b8c68869f1c521d4530788a62290dda229661c33a02096ec4e65b6462648780dcca28392004e1ac13000d20bbc0da56a516993c3000087613fd3944e59395 else (if page < 2 then 0x88a622988a622988a40fd538936f88a622988a62295f66229599a22988a622988a6229478a22988a503f88a622988a62291a5a229748222936445ab88a6229415e22988a53f088a6229431e22962903680dfa22988a502388a622988a48c488a438d88a6229723e229604038b0dbe229 else 0x88a622974e8b6588a41dc6fb222988a622988a622988a622928b622988a622988a622988a468188a62296bfa22988a6229225df0088a432288a622988a622988a622988a622988a622988a436e88a5b2912b5df675b622988a622988a537588a622988a622988a622988a622988a6229)) else (if page < 5 then (if page < 4 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a41a988a622988a622988a4cf088a622988a622988a62296b1222988a622988a622988a6229769e2293d9e22988a622988a57dc88a622988a622988a622988a622988a622988a6229 else 0x6f096f088a622988a6229651a22988a5bba70d622988a57bf88a622988a622988a622988a622988a622988a622988a622988a405088a622988a58cc88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a427b739622988a438e5fd6229) else (if page < 6 then 0x88a622988a622988a56a488a622988a62297132229761c2b07b622295c1622988a622988a622988a62291acceab88a622988a622988a622974ce22988a622988a622988a622988a509888a524d88a622960be22988a622988a622988a5999013569488a6229168df5b812d7c65325efa else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a62290e3222988a622988a622988a62290e4222950de22988a5ac288a622988a622988a515988a622988a622988a6229))) else (if page < 10 then (if page < 8 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else (if page < 9 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229)) else (if page < 12 then (if page < 11 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229) else (if page < 13 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else (if page < 16 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229)) else (if page < 19 then (if page < 18 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229) else (if page < 20 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229))) else (if page < 24 then (if page < 22 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else (if page < 23 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229)) else (if page < 26 then (if page < 25 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229) else (if page < 27 then 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229 else 0x88a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a622988a6229)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0xe203101780478810406202fe203101780a6080c405e029e203101780b7101780b40230406202f016e202f01680a65e12d9784a65e11f9784765e119fe06f01f80be5a12996847e5a119d603b015802f580bc05600bd603b01780afb01780ac017d80b405600bd602f01680aef01680ac017d80bc05a02b948467101780a404f9c06e02f013ee02f013801f7014809c00f9c05e029013de029013801f701780a404f02061020808708104042019c204101080770808403a0198202100e80660808403e01d8f84663a119ba02100e8056100e805401b6c07601d00df601d00d802ec8084032009b201900a8026100c80540130806402e009dc03e017003d701b806402fb806402e007ae01f00c805fe011007802e680b403a00d9a01d006802ed00e8034017a4092029004d9024806401324052019004c900c804401324052009003c900c802400f48064012007,0xa640a360a0809da09ac097e0951092308f608e008ca08b4089e0888085a0844082e081807ea07bc078e07610734070606d906ac06960669063b060e05e105b305860559052a04fc04ce04a004720444042e041803ea03bd038f03620334030602d902ac027f0251022401f601ca019c016e0141011300e500b70089005b002d0000) else (if page < 2 then (0x4f024811c00f9c09e049023d7027812408f8a0650228017140ca055022e2813408a005c5032813408b8a05502681172815409a045c5024811400b8a0650248117140aa049022e5026812408b4109dd0426f41097d0425b41094d0423b4108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004182081020808704102041018e081040620218102080c40438204101e80870410204101fe0810407e021c102080fc063fc07e03700ffe03b01b80bff810407e02f8203f01b807e080fc06e02f8203f01d80be080fc0760379d84be740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f0076032015006aec07602b00ddd80fc07602bbb01e80ec05737097cdc2533603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d6e07701b805edc0ee037013db80dc04e017b701f80dc04fdc06e03300bdb80e406e017e2031014804788104062029e203101680478810406202de203101680a6080c405a029,0xcab0c7d0c4f0c210bf20bc30b940b650b360b080ad90aaa0a7b0a4d0a370a210a0b09f509df09c909b3099d093908d50871080d07de07af07800751072206f306c406950667063a060c05de05b005820554053e04da0476041203e303b40385036f035902f50291022d01fe01cf01a001710143011400e600b8008a005c002e0000) else (0x584233840ba059010df02b813c03f7c0b604f00fff030817c09f840be057027e102f816c09ff40ba04d00edd02a813403bf40c205d00ee102e813403bf40c205d026fd02e816c03b740b604d00ee102e816c03b020790308167c8164092019f206102c806708164092019f206102c8127c81640aa019f206102c8157c81640ae019f205902b8127c81840b2057c205902b8126a210de206102881270814409a011e20610288137881840a204fa204f02480478814409e049c205102781278814409e04dc205102781368813c09a049a784be9e129a784669c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9a12da68476e813408a00da204d02280376814409a045ba04d02581175813c09600bb604f025802f5816c09e04b9e04d025802f5813c09a04bb604f026812fc81a40b2049b2049022802748164092045a20490228027481440920459204702280274812408e045b204902381173813c08e007,0xb7b0b650b370b090adb0aad0a7f0a510a2309f509c70999096b093d090f08e108b208840856082807fa07cc079e07700742071406e606d006a206740646061805ea05bc058e05600532050404ee04d804c2045e03fa03960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x1fc0fa07b01dff03e81ec0d7790b8de42c3790a7de429b790a4de42837909bde425f79096de42537908ede4233020790348167f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee2149b88506e213bb884bee212db884a6e2119fe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bf881bc09e02fe206f035813f6819409a02dfa06d03280b7e81b40ca04dfa07103680b7881b40ca02dfa0710368197e81b40d602dfa06d0358137881b40d602de206d0358137c81a4092029e206902480a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903280a7c81c40d2065d206702480a7c81a40ce029f20690338127881a40ce029e20690338126c214fb08506c212f,0x941091308e508cf08b908a3088d08770861084b0835081f080907f307dd07ae07800752072406f606c8069a0684066e06580642062c0616060005ea05d405a60578054a051c04ee04c0049204640436040803da03ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000) else (0x70830414209da104e8264123be09f04b823f7c13e09b047df827c13608f9f04d825c11f7609f04d822eec13e09d04deb82dc13e097d705b826412f6e09904b821f5c13e09904bdb827c132097b10488234113a20b1048823f4412208f044d8824411e089d1048823c11b6209104782364411e08d044d0827c12208fcf04f824411f5e09f048823e7c12208f043cf824411e08bcd04e824411b5a09d04882373412208d042d6824411a0859d048823410b920910448216a4122089042cc8244112085c9048822410f020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40f20418103e81e40e30207f0308106040fe071020c081fc0f20418103f81e40e30207f03e8106fe17dbf85e6fe171bf8586fe14fbf8526fe141bf84bff81ec0ee05fbe85e6fa171be8586fa141be84befa12dfe07b02d80efe81ec0b603b,0xa5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be01a80192017c01660150013a0124010e00e000ca00b4009e00880072005c002e0000)) else (if page < 6 then (0x7883841a20c9f10688334123c20d106682474419a0c9048f0834419e0c9e1068833c19bda0cd0628237b41ba0cd062f2831410a045d5062821408bca0d506281175419a0c5022f2832418a045d5064831408b9a0c90628117341920c5042f283341920c580030417c0bc05c02c01410006082f81780b80500102020c10588106020c105c8107041720b1020c041820bd020e082f416204180830417e04180830417e0a1c105f82c4083820bf05c81070417e0bd020df82ec16e09fbf05d82dc15ffe0c105f827ffc1820bf057e082fc16e09fc105f82ec13ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec16409a01d7d82ec15603bbb055826c0777c0b805b82c814c09601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc12e037f705b829c06f6e0a704b80dfdc17e0b7053f88304162091f105882a4123820b10548247c41620ad048e082c415a091b105682a4123820b10578246c415a0a5046f582bc15608bbb05782ac117d60bb05682aeec15e0ad055d882a414a089e705b82bc14f6e0af053821f841820a1048f08304142099,0xcff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009890932090208d208a308730844081407e407b507860757072806f906ca069b066c063d05e70591053b050c04dd0487043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2240130a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1f60effd07d83d41dbfe0fb07582eff41f60eb05dff83f41f60bbff07e83ec1b7fe0f706b82dffc1ee0e705bff83dc1ce0d7ff07c83dc1affe0f907b839e020f10748346020f10768347c41da0e9068f883bc1d20d18083c41de0e9f107783b41d3fe0f107783afc41da0cd056fe83c41da0adfd07883b419be20ed07282b7c41da0e5066fe83c41da0e5fd07683ac19be20ed07582b7f41e20ed075fc83a41920a9f10748324153f20f107482a7e41e20e9064f883a41ca0a9f9074839c193fe0df06b827ffc1c20df04fff83841be0cffd06e833413bfa0e106e8337841ba0d504efe83841ba0dbf90708364133f20e106c8327841b20d504cfc83641ae099d906b8324133e20e10688247c41a20c9048f08344192091,0xb9e0b890b740b440b140ae40ab40a840a540a2409f409c4099409640934090408d408a408750846081707e807b9078a075b072c06fd06ce069e066e063f061005e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0xcc064024c098048f806001e0080013fc05d024c0f803af005d024c0e003af8057024c0f002ef805701e005c013f0057024c0e002efc056024c0f802cf8056024c0f002cf805601e0058013f005601c0058013c00560100058013f805401e0050013f005401c0050013ac05400b0050013fc04981f0047c00a3030004f3014604c009e4028c090013fc04f024c0f801ef004f024c0e001ecc0518240098010f004982400e0010e283138a044808207fc0fff607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3a2051cd026e5812efc07f7a03db3019d880c6bc05f5a02dab015d480a69c04f4a0259f00fcd806e640332e0179500ac880463c01f1a00d,0x8900854081807dc07a00764072806ec06b00674063805fc05c005840548050c04dd04ae047f0450041403d8039c0360034a0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x3e01e009803c01c0031e60f004c01c0031f00ce04c01e009c018f006602600e004c00c67033013004e0260063301900980260120031f00c004c01e0080018f30600260080018f006002600e004000c67030013004e0200063301800980260100031900c004c0120080018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b8031e60ae04c00b8031e00ae04c01c005c018e005702600c002e00c6702b813004e01700633015c09802600b8031900ae04c012005c018c0057026008002e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018f30560260058018f005602600e002c00c7002b013006001600633815809802700b0031980ac04c0130058018c8056026009002c00c6002b01300400160062b815809801700b0031fc0a804c01f8050018fc05402600f802800c7c02a01300780140063cc1500980140063c015009803800a0031c00a804c0180050018ce054026009c02800c6602a013004c01400630015009802000a00315c0a804c00b8050018ac054026005802800c66028c13004c00c64028c13004800c7c027013007800e0063c013809803800700319809c04c0130038018c004e026008001c00c57027013002e00e0062b013809801600700315009c04c00a0038018fe07c024c0fc078fc07c024c0f8078fc078024c0f8070f8078024c0f0070fc070024c0f8060f0070024c0e0060fc067024c0f804ef8067024c0f004ef0067024c0e004efc066024c0f804cf8066024c0f004c,0x1156110d10d11088103f0ff60fad0f640f280edf0e960e4d0e040dbb0d720d290ced0ca40c5b0c120bc90b800b370aee0aa50a5c0a2009d7098e094508fc08b3086a082107d8078f0746070a06c10678062f05e6059d0554050b04cf0493044a040103b8036f032602dd02940258021c01e001a40168012c00f000b40078003c0000) else (0x7e02e814607c01d7002e814606001d6702e814604e01d6602e814604c01d6402e814604801d6402b81460480176402b01460480167c03cc13807800e7e03c013807c0380073e01e009c03c01c0039e60f004e01c0039e00e004e01c00c001cf806702700f004e00e79833813804e00e78033013807002600738019809c03001300399c0cc04e013809801cfc06002700f804000e79830013804000e78030013807002000733818009c0270100039980c004e013008001cfe05702700fc02e00e7e02b813807c0170073e015c09c03c00b8039e60ae04e00b8039e00ae04e01c005c01ce005702700c002e00e6702b813804e01700733015c09c02600b8039900ae04e012005c01cc0057027008002e00e7f02b013807e0160073f015809c03e00b0039f00ac04e01e005801cf3056027005801cf005602700e002c00e7002b013806001600733815809c02700b0039980ac04e013005801cc8056027009002c00e6002b01380400160072b815809c01700b0039fc0a804e01f805001cfc05402700f802800e7c02a01380780140073cc15009c0140073c015009c03800a0039c00a804e018005001cce054027009c02800e6602a013804c01400732015009c02400a0039800a804e010005001cae054027005c02800e5602a013802c01400738014609c03000733014609c02600732014609c0240072b814609c0170072b014609c0160072a014609c0140073e01e609803c0063f81e009803f01c0031f80f004c01f00e0018,0x112f10f310b7107b103f10030fc70f8b0f4f0f060ebd0e810e380def0db30d6a0d210cd80c8f0c530c0a0bc10b780b2f0ae60a9d0a610a1809cf0986093d08f408ab0862081907d00794074b070206b90670062705de0595054c050304ba047e043503ec03a3035a031102c8027f023601fa01be01820146010a00ce009200490000))) else (if page < 12 then (if page < 11 then (0x1e60c00560100059e00c005601c008002ce006002b00c004001667030015804e02000b3301800ac0260100059900c0056012008002cfc05702b00f802e0167c02b815807801700b3c015c0ac03800b8059c00ae056018005c02cce05702b009c02e0166002b815804001700b3f81f80a803f01f0051fc0f005401f80e0028f807802a00f00700147983c01500700147e038015007c03000a3c01c00a80380180051f00ce05401e009c028f006702a00e004e0147e033015007c02600a33015007302600a3c01980a803801300519c0cc0540138098028cc06402a00980480147e030015007c02000a3cc1800a802000a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051f00ae05401e005c028f005702a00e002e0147002b815006001700a33815c0a802700b8051900ae054012005c028c005702a008002e0147f02b015007e01600a3e01580a803c00b0051e00ac05401c0058028e005602a00c002c0146702b015004e01600a3201580a802400b00515c0ac05400b8058028f005181cc0e1fc0e005181f80c1c00a30398183c01c00a30380183f019c0a303e013bc019c0a3038013b8019c0a3030013bf01980a303e0133e01980a303c01333014607302670033014606002667033014604e0267f032014607e02464028c0e6048f0064028c0e0048e0064028c0c0048ce064028c09c048cc064028c098048fe05d028c0fc03a,0x10e110a5105c10130fca0f810f380eef0ea60e5d0e140dcb0d820d390cf00ca70c6b0c220bd90b900b470afe0ac20a790a3009e7099e0962091908d00887083e07f507ac0763071a06d10688063f05f605ad0564051b04d204890440041103d503a6036a032e02f202b6027a023e020f01d30197015b012c00f000b40078003c0000) else (0xf006601cc0e004cce06601cc09c04ccc06401cc098048ce066032009c04c0247e03e018007c03c0103e01e60c003c0103cc1e00c00380103e01c00c003c0180081e60e00600180081e00e006001c00c0040f806703000f004e02079833818004e0207e033018007c0260103cc1980c00260103c01980c003801300819c0cc0600138098040f806403000f00480207803201800700240103301900c00260120081980c805d013009003ace06602d809c04c01b7e03e015c07c03c00bbf01e60ae03e00bbe01e60ae03c00bbe01e00ae03c01c005de60f005701c005df80e005701f00c002ef807002b80f006001778038015c07003000bbe019c0ae03c013805de60ce057013805dfc0cc05701f809802ef806602b80f004c01767033015c04e02600bb301900ae026012005dfc0c005701f808002efc06002b80f80400177c030015c07802000bbcc1800ae02000bb801800ae030010005d9c0c0057013808002ecc06002b809804001764030015c04802000bb301740ae02600e805dfc0f805601f80f002cfc07c02b00f80780167f03cc15807e0167f03c015807e03800b3e01e00ac03c01c0059e60f005601c0059fc0e005601f80c002cf307002b00c002cf007002b00e00600167f033815807e02700b3e019c0ac03c0138059e00ce05601c009c02cfe06602b00fc04c01678033015807002600b3381980ac0270130059fc0c805601f809002cf006402b00e004801666032015804c02400b3f01800ac03e0100059f00c005601e008002c,0x1170113410f810bc1073102a0fee0fb20f690f2d0ee40e9b0e5f0e160dda0d910d480cff0cb60c6d0c240bdb0b920b560b1a0ad10a950a4c0a0309ba0971093508ec08a3085a081107c8077f073606fa06b10668061f05d6058d054404fb04bf0476042d03f103a8036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 13 then (0x73033e5011f3032eb032e7032df02d806fd817c0b77c0b604bf605d02ddd02d812ef81740b7dc0ae017ee057023df02b805fb817c0afdc0b2057b2057023df02c815ee815408b640aa045e6013a201900a804c0240114009f408203d8203d00efd01e80efd01d8077d01d80b6080f4077e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea015ea0259402bd407be8097a80cf300ae6025ec06e033ca02d012e50148096d0148096b011ce023aa01d00af40320159602b005d600d005dc012007e8072de2c703f807983c00f0070f307803800e0060f807983380f004ef807803380f00700277f03e019807e03c0133e01980780398133f81e00cc03f01c0099f00f006601e00e004c,0x88f087b08670853083f082b080a07e907c807a70786076507440723070206e106c0069f067e065d063c062805d105b0058f056e054e052e050d04ec04cb04aa04890469044904280414040003ed03d903c603b2039f038c036c034b032a030a02f702e402c302a4028302630244022c021401d8019c0160011700ce009200490000) else (0x1ea0bdbd05cfa82cee4167760b7059d6829410b520a5042d682a414b660a3ab051d3828e9414732095042ce826412b660939b049cb824e541275608d045c782341172e089043e2829410b8a095042e2823410b4a08d042ca823410b8a089042d2822410b46093a3045c9822e4c10f4608593042fd03a8197c81d40abe40ea065fa07903af7039f5039eb02580afd81ac057ec0d604bde06b015fb03781af681ac097bc0da06bee067013f7033811f7819c04fdc0de067d2067013f7034819f781a40cf9408a025ea065022ed03280976819408bd40da065d2065012e90328117a81a40cbb40d2065e606b,0x751073c0727071206fd06db06b9069706750660064b0636062105ff05dd05c805b3059e0589056705450523050104df04bd049b0479045704350420040b03f603e103cc03b70396037503540333031f030b02ea02c902a80287026602450224020301e201c101a0017f015e013d011c00fb00da00b9009800770056003500140000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x1cc0d6067031c10dc50268127f41ea0e5fd07c83d7ec1e7f60ef075f683ac157f60ed075f783b41d7ee0e7063f7839c14fd20e7063f783a41cfca0c5052fa839418bda0e5062f4839418bda0e9072f903a81cc0e405179828fac147ce0a3eb073f2828fac1cbce0e5fb06d826fec1b60cbdd06d826fec1ba0dbd906b825fdc1b20d7f506a8317d41ba0d5dd06a8317d41b20d5d906a8317741b20d5f206d03581a8092db049eb824fcc1afb60d7d5049f983575c1abc80d4066032018a084fd05e8277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8267e41820b9c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095,0x84d081107ee07cc07aa079507730751072f070d06eb06c906a7068506630641061f05fd05db059f058a05750560054b05360521050c04ea04c804a6048404620440041e03fc03da03b80396037403380323030e02f902e402cf02ba02a5025c023a021801f601d401b20190016e014c012a010800e600c400a20080005e00150000) else (if page < 16 then (0x71016dc401b76b07f01fbb583f00f9c08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698affbb0d3fb483f81f807e03e6e030413a09a04cf98320091f00f307803a41912803281240700290130022000fc07083781b40d806a0340199f20f207083681b2092fd07903841ba0d60497f83c81be0d404f824bfc1e40f107783901453a03d00f807803b015006b9418a0bc05c024f8a0fc072824c0f9ca0bb054024c103c507283378a0fc066032012607ca804980a3fc19e0af04f824e800c004001040780380178083fc1c20c104f824f601820a004c824f0416e04101bdc0100071036018409e030017f1419a0c9f406082ec16e0a404a5c0100071034013c092030017dc0100071034018409e030017d8010006102f01700a0020b905b81e0050018b001840bc05c02c01400417803c81d80e807102c00e2e008003881b00d00500187c030011408604201e00814c036014009a04a0220033e01820a303c0107e01d20d906282a0147bc0be050027c134096f0077828c13e091047c001c20de06e035018a0a30500247f01f00f506a028ea414009904b0250123c20df06a028c13f440920450218109aa0c505e02e0147c20de06e03601a00c1,0xe6b0e550e3f0e1a0df50ddd0dc50dad0d950d7d0d650d4d0d350d1d0d050ced0cd50cbd0ca50c8e0c4f0c130bf10bb50b5e0aed0aa40a5b0a1209c90972093608f908bd089a0850082e07f2078e0752071606e706830660061705b3054f04f804bc0465040e03b70361030a02ce0285023c01f30182014600fd00c1008500490000) else (0x8601300580100068028009e60bc05c02a413a085a0030010007f02080f006e020cd06082b4146091e6067032018e086a2808802400a0030012f207401e00e006402400a5240e803c01c00c80480149d81d007803801900900293703a00f007003201200525e07401e00e006402400a4b40e803c01c00c80480149481d007803801900900297103a00f007003201200523207401e00e006402400a5040e803c01c00c80480148e81d00780380190090029fd83400a1fd0f3c18c0c40230113ce1d182f817803e01e74437705c02c8070032d3864a0a40126362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146482fb05000832f18d4180040cbc63505d00eae916a4144022ba05a7051008afa04a0053811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e8071507503980d4066e58717073019b961c0c1c8064e2c6ed0720193811b641b405ad606870660132c00248114086042004801400600257e2aa8248025da8e7e0f207801c80e1cb41e00ea03801abab1d041e0070eac72d07501aba01c5c1d406aafc08a04302100140060025540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c76a3a083c80e5da0e7e0f203975707901cb8a0ce02071419c0c0e202eb8803a,0xf580f010eb80e540e180ddc0d920d3b0ce40c8d0c360bdf0b880b310ada0a830a2c09d509b10966091b08d0089f086d083b080907d707a607740742071006de06ba0688063c060a05d805a60574052804f604c404920460042e03bb0389033d02fe02cc029a0268020f01d0019e015f012000fb00c900970072004f002c00160000))) else (if page < 19 then (if page < 18 then (0x3c81c20df06a027c1254409f049024411e0848801c40c204100f804401c00ce283c01980c804981c388093040cb807c03701800bc0540290074001e20ee0760340153c5056024c0ca02ce2819409bc08d5e0da06b03538804101ff4037681a80cc064e046b1e4066032018a095e2031408be40e406f034019e0ca06302bc1440920427f83d81dc0e706f036817c0baec05d82c015a0a2049023010d5a0a2049024411a086b4c09800c7203501980c50548244113dc0be05782a814c08ee203cc17a02d9700f806e03001780a801c007aa800a0030013f81c00df06d035819de60be05d82b413408bd620f3dc05e028013a09a0466782f81600af055029b8183cc1e0070a003000e204101f00f0070020aa8085005001bf81f40f204f02680ec06fb00c806082a013a0990480210011e60c1048de02c015a0aa0520233e41e60e10608267401900b0054028013009104602134018a0b0050024410be609f048823c1096004001840bc05c0248114041dac2020c103e01e3811abc1e77004001c40dc04f02680c005b9c03d016f101820bfa0030010004101f00ec070030f2075039016e0a9053f5638181c40de064017f003300d406603201800997c04001f40e806c02e00f3ab1c0c0e206f032013ef013a09a04c8244119d58e2e0e503881bc05f2c038819407602f016e0827413409904675638183900e206d03300b7761abfc41820be05e02e0140040eac70307201fc0de064027f4108083c818207e03901c3ab1c0c1c806f032013c05fe40f1077839019e0a2,0x11aa1161111810b4106a10470fe30f990f5c0f390efa0ed70e980e800e440e210d970d340cd10c880c630c0d0bc40b940b300afe0ab50a6c0a540a0b09c20990092c08fa08a50835081307ca078e071e06d50699063505f605d1056d054b052804c4047b042f03d90382033602ed02a10257021b01c201aa015400fb00a200490000) else (0x1700a004c82581280889401a00600290130022f008003c81d80d0058fc06e83681a80cc04e4001e20ee07603a0161e20ee07603a01a00b09601b006002d0150032000e106e03601a00a0d0058028012208c0444001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f40740360171b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fae01600a90530290111d00b805802a414c0a4f807803a41cc0e40647803a41cc0e406402a3e01d20e60720320151e00e006883381980c8fc07803b41d40e40667e03b41d40e406602b3b01780b00568290119d80bc05682a814808cec05e02c015a0aa05256027012008d0450213f01e00ed0750390159b00c104e8264111e40ef0748390157d80c105682a41190007e83e81d80dce2832410bfe0e106e036018209fe820fc04981f358824f8809303cf40381f10126041ba00980498063a083c0126070bc04601f00b704001e40b003801b8094040019f0056024c082031017d041fc0bb05b82b810007f03700f807603701800bc01d2c02680f006002d0150093c41d60bb05802b4149c505b80debf02481140860425c00e206b034014009e030016ec02e014009904b0252000c105f02c013a099ff07c03c81de0e90720320145fe0f2070837c1a8092aa802f00f803c009e40e106f835019e092a001fc0c204101e00e006002f0104001fa0fa07a033418a0bce202cf8a0bb01de0010407c03c01c00c005e02a013008001dd58e06071036819808a02d,0x11f111a8115e111410cb108110380fee0fa40f5b0f110ec70e7d0e330de90da00d560d0c0cc20c790c300be70b9e0b550b0c0ac30a7a0a3109e8099f0956090d08d108950859081c07f907b0077e07660743072b070806d606a4060c05c3051104ba0471044e040f03ab0362031802b5026c022d01e40173011c010600e300590000)) else (if page < 20 then (0x9601b007803001680a80492c03600f005a02a01200325803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f007903b01d00d005801c5e010007903a01a00b0038bc02000f207603a01a00714c03601700a004d0220032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d2e03700f805e02a013003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d005001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a000fd07883b819e0cd0584700b803c010007403400c8c016007002000c80500111802c00e004001900b005230038010006402c0140047083701ae0d0064828013f1c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c8801400600200088030011e20cd06082b4154091f1066830415a0aa0464001c20de06682741230007e83d01e20eb05dfc83d81ca0d806482e2000fd07d03d01b80bbf007783a81cc0ce0574001c20de06e0340141780a004e826812808cfe07783a81cc0ce0574041fc0fc07c03c01c10007e83d01d80dc05e62029012808c0440217c01620ae05602a0121d00b80548298148088e805c02c01520a404476034019a0ca0620233b01b80d00668310119e00c005882b81580a8d8068032418c0c40447603701a00cd0650232000f907b03d01d00d88003e41ec0f407402e2000f907b03a01b00b8be02000fa07a0360173fc1f40f6077037817d0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03641ac0d40640263e01c00d906b0350191c00d906b0350190098,0x140c13b5135e130712b01259120211ab115410fd10a6104f0ff80fa10f4a0ef30e9c0e450dee0d970d400ce90c920c3b0be40b8d0b360adf0a890a3209db0984092d08e4089b0851080707be0774072b06e10698064f060505bb0572052904e00497044e040503bc0373032a02e00296024c020201b9016f012500db009200490000) else (0x14102500a803400e006002e000e1068031414609f04cff03e017c0b805b828c06db00c1050026412c088fb07503841ba0cd05d7e83e41ec0f107402e3e41c20de06e03401410007883b81920a9048f8838418a0c104882176017a0b7050027c133700ad0548298122088ec05e02b41520910467382e01600a905202239c1920b70548290111760a004e825012208b8003fc1fa0f406682ef7019a0c104e82681237803e81e40c2049014c600b004100e8064011fe0fd07703781820bbff07e83d01c20db05e6082b413a093048f8839c16e0ad054fe03ec1d40ba04dfe83e41d00d8060fe835414009d04d6082741320960447f03dc1cc0d605b7302b81500a70437502b81580ab0457502e815c0ab0457202b01500a50427e03ec1d40da05d6b02d81300970437e03e01ea0e406a4001fc0f406e02f010407c03c01c00c00418008003081780b805002080f8060020c0036010407603801780b40480208003c41820be05e027c132091b002000e206102f013404001db002000c205e02781240400198c012407002000c80580297003881a00c204f02080bef008003c81d80e206501c5f010007d03d015408a03cb802000e206c034013c0611c02e00f004001d00a002e5807103600ec05e02d0127c83c41c20c905c02c01271c03e818404001d00a00323005801c006402c0140045200d00580280124088008a801800a204e02601200214803401600a004902300229805c02801340940440065300d805c0280134094044bf02000fe07a03b01b807d1c02e00f003a01a00a00325c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a16004001840b805802800825006801c00a404c0240044a00d003801800a404c024,0x13e5138e133712e11298124f120611bd1173112a10e11098104f10060fbd0f740f2a0ee10e970e4d0e040dbb0d7f0d430d070ccb0c8f0c530c170bdb0b9f0b630b270aeb0aaf0a7309e9096c08fc0898083407d00779072206cb0674061d05c6056f051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 24 then (if page < 22 then (0x3430320091ac41ac0d402b0152e882b015002c0145fa05602a0058028e2c0e407001900c1a1c19c0cc027013358033819804e02675638b828c0fe06f017d540450218109abc146073e060a3e820fc05181f3811abc0b405602a70028c1300410108077c01580a802080c405f0007e83d01c20db05df40376828ff01f00e005181d40c11802c00dc04001d00c805bd01820a304e82663803c01000740340190066b006702b809c02ebf02000fe07602f013c06e02fc680f605c0298126036e820fe04981fb5783801260609701fc0d603e01800bc05400eafc093022803c014009b4e0f004981c3241820a004c824e000c105f02c0140040e105e02741340940465d827c13a091042f1419a085be05c02c815c0a8053825810c036e203040837804001e40e807102480668203b01800b404001d005cb809e03e01800bc054026fa079030812408a01d00cca00d006501c00c0052026be02000fa07903601ac0771c02680f004001d00d00530417c0bb05482801220409600f006002d015004400b2802480e006002901300929a04a015006801c00c005cb409402a00d003801800b94811804c016007002000f2f03b01b80d0067023009a5207603701a00ce0460135c40f406e03601ac09402aa481d00d806803281100497903a01b00d006502200929a07403601a00ca0440124bc0e806c03401940880249681d00d806803281100492903a01b00d006502200929207602f01600ae04600b53c0ec05e02c015c08c016bc81d00b805802a811002919023009802c00e004001e3a04a015006801c00c005d040e806c0340194088024,0x12761251121211d311941155111610d7108b10591034101c0fea0fab0f620f190ecf0eaa0e610e0a0dce0d770d380cd40c880c560c240bc00b740b420b060abc0a730a370a1409a40981092a08d3087c082707d00779072206cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 23 then (0x155005e01100780125c04f01f00ec06002f016809b811abc027da8e07c0c2fc0fe07202000fe07d03301900bc04f01f70235799742c00d406402000fa06102f01500a004501076a35781c80d40660326b102d01580a9ac40fe06102f8153f81f80c105d82dc147740ae05181fc08203ffe07e03041760a304ffc83c41820a9051ff03f01820be05d828fab1c5cd5e17e07f028c10007f03e815009e03ee046af03f817c0a804fcc06402a0146028e046af030817c0a804fb000a3015804801a006be05c028c13e09c01b00700315c0a303881bc09ffe0c805f028c0f004801b7f833017c0a303c013006dd041fc0a303f756376960025c0ae05181c40dc03b01b80c005e01200754028c0980480146af08c028c0b40380100064028008ff07c82f816e0a3fc05181f0098048f605f02e016e0a3fe07e02f81780bb051fa02f01700a304e0263880a3ff07e83e41ec0de05f02effc1c20dc06c0340141c08d5e07902d0164033fe0f1070836013e091be02000fe07d0360170077fa0e106f03601a00a0fe0780380146081020fc03c01700b0054828f5707140cbac41ae05a02a6af04981fc0be054027eb106a01fc0be054027eec06d03581a97e01d00e705c02dc1600ad01463605b02b806c02ee280e40325d305600b2fd82b805d8dc180040cbe0c8024689067013b448330099ab819804cbf00ac0165f805400a357033809db081a8054cb80c002065c05d00eb1a02d806d8d015c02e,0x10bd107e101a0ff50fdd0f430e8f0e430e110dd20d890d400cf70cbb0c720bd80b8c0b500b040ab80a550a1909c3096d093b0887084b07d8079c0760072406db0692067c062605dd0591054804f104a8045f041603f103bf0373032702f5028f0250022b020601e101bc01970172014d0128010300de00b90094006f004a00250000) else (0xd6206102f815009ffa0f2076839815a0a2e203f41b60be055027ee00f004001c40dc0610248104053d58e0655409604a00e206a03300f007003001680a68206903280f007003200a7101fc0fd07c83c015e0ad054f101f2091e806102a811006e02000e806402db00d006502a813407803801900900331c01d80b404001d00c802e5803b01800b404801d005eb107801c2e807101e409200f00700217e81580a803881040635f838814102e013409204101000740335f812403700c805c014004e203f41f20f2070824b5881a80cc0649701c40dc03e01b80bc05200ef106682a41440a004f8248123ac40fa06d0330136000e206e03601a006e02f0148093880ff07c83c81c2092ba00a204e0260124061010d540148064014009eae6b1d62023d62013fe056027013007e01600574015a0a9051028013e092048f100fe07d0107883ac1760ad0520246e8028813801ccbc1c4060027008001cbc05682a815209104663405702a006e027c6c5d105702a006e027c680ae05600ec057c407903841bc09f04c824b5883800c1fc0fc07c83001440118003e41e80f007203601900b805470235781fc0c205f02a55507903c01800a204901c0081c08d5e093d6065d0e28130091ab838a04c0245d005102600315541e40f0051026012407000c4700fa05b01d808003a019e7c6edbf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070013ab1c0caa812e05701b80c803e01d80c005e00e0024700c204d01e008003a0140067002e01400930300120031ec0bb05c02dc14c09f01b76a35781a80cc064cc06401a80cc0640260122000c205e02c014007002000c80580293605b00f8070037013004fab1c0caa812e037019007c03001780b401c004d5e0f203901a80cc064011002800c004,0x14a01461141813ce135d12b6125f11fb11d8116910ed1096103f101a0fc10f750ef50e9c0e520e200dbc0d590d1a0caa0c600c070bc80bb00b980b800b2a0ac70a970a4e0a1c09d00987094808fc08bd0866084107f80787073b06d506b00671063f060d05a70550053804d4043a0393032f02d90283024401ee0171011a00800000))) else (if page < 26 then (if page < 25 then (0x1bc0be04f824c123b20d705c02dc147c20d4068833c147c20d4068828c1236e0ae05602000f2071036019407c03c01d80dc06002f016803bab1ac42c20d406702000fe06e032015009e04902280f801d2e05701c80dc06401f00dc06002f016804801c004bf03f810007f03e81b80c805e02a00f806e0220095d82000fa07403881b80d806801f00ec06002f0076002400b0050024810407c030010006402200ef207203581a80c806282f014009f04e8250125d009403c01c00c805402400d005001c00c005e002000dc04101f00f007003001780a801dc40dc06c034014007803001680a80494105d82000fa06c026810407601d00ce002000c205e02e014008203e01e0066000e206e036014007c030017809801dd00d003c01c00c806002901300900292f03a00ec07003201780b405202100ef403601a00ca04401e00e006402400a4a02300b703400dc06002901000640110007903a01a00c205e02c0140070020bc04a016e08003c819406e030014c001c40ca05002680e006002901379038813c09204101f00f005e0208003f81c40d605e02800f806002bfa07103700f807602f01680a404d0007d03c819c06e0300148092000fa07402d80f807602a00edf810007f03b01b80d603e01ddf810007f03e81d80dc03e01dd240d005801800a40400190044780ae04f01f008003e0190075fc10007d03d01b006002d0154b80e206b01f00ec06002f00750010007102080dc05a02000fca00f204901800a40480089600ec06002d0120044017fe0f907b03b81c20cf05f5e010007f03c81d00d00378003f81f20f407803981c80d606402e016c0a8f907903841a80d0066830413e09203063407f83e417c0b804980da000e106082f81700ad048ee030413a09904679039019e0c105f02bc1520a204902137601fc0be054027c001f20f2070833c19a0a00490183e81820aa049813009003a9401c409203801800b405201980030417c0b8058027412300070830417c0b805802771a03fc1f20f005f02e012607001b5c010007d03881a009e030016e3407b02f81700b204b00dbfc1f20c105b828f1a03fc1f20a302080fc05fe60f00540240082031f3078038015c06002080c7cc1e00ae0480104063e60f00560240082031dc05e028013a0990465c00e206e03601a009e04901855405701b80d003e01c00c005e02d0148038010004,0x1b091acd1a911a551a19194e188d17e81743169f1608157114db145113d5135712da125d11e1116310e710690fec0f7b0f0b0e9c0e2c0dbd0d5a0cf70c930c2f0bcb0b670b030a9f0a3b09e4098d093708e0084807cb0772071b06df0662062305b2055c04f804a1044a03d70373031a02de0285023c01e6019d0154010b00a70000) else (0x38810107983841700a004e8267880fd07603701780ad04d82330008203e01800740320160044bc0b003001480980400190044d816c04101d80dc04c0169400dc060029012006400f5541e40f007002480e00609401a006e03001780a40492802480dc06002f0148092fc07f03e81b80bc04101ddc00fa07103701a00a00308e013407602000e80640177003f81c40d806802080bef808003f81f40e806c01ddf010007d03601840b603b8c01600ae03701000640297003c81c40d804f02080a6f007d03c81c40b004901c55507e038012407c0307e833414009d04d0247e41e20b005482901115541e00cc05101c0099e20cd05d82b4148091aaa0c80600288090040aaa0c804c0248090018aaa0c00540288080028e203c81c20d404e8266aa830015c09202000bb5881a80cc06402d0152fd169c1e00a803800a2b81580a805181040637c0b7051827c132036e806483041520a4048da607c832412604101cfe03c01820ad05182465807d03280c005a02a9401e40ca030014809a3005802080740320169401a006e02f01680a7941740a204502180757c04001f40f4065016ca006e02f01680a4011cfc1fc0fc03f01f3880f1060827c123cfc1fc0f003f01c3880f204f82741239781800900200042e9027013001c00c5a706602b809802eb4e0c0057010005d74019809802600639f83f01e007c03855506602b809802ed5e09302d01580a9c406082e01600a0e203fc1fa0c1048f101fe0f10608246c01520a304c8247541820bc05181e35783c0126070ba00a204e0073881000608246d812606501b7c028c0f0065,0x125e11fa1196113310cf107810210fc80f710f1a0ec30e6c0e150dbe0d670d100cb90c620c0b0bbf0b760b2d0ae10a980a4c0a0009b4096a091e08d20886083d07f407ab075f071606cc0682063805ee05a5055b051104d204950456041903da039b035c031d02de029f0260022101e401a7016a012e00f200c0008e005e002f0000)) else (if page < 27 then (0x4001a008203e01e00c00520260100023e41d60d406082ec16e0ae056027c124041b002000c205502801140417401b80c10510230038018e046af0b002000fa061028013c040019c680b6057010407fbb00c205f02a013f811abc2c00d404001f40c2054028013c09204501063405b02b8150027940114070030014809800bd0426c0f207802d815c07001f00e006e029ba010006082f81700ad05100700210006082f81700ad05002476c1820be05e02ec1640aa020fe03e41e00e10608104060020e807302e016c0b005702a4149fe0f907803901c20d406603201820a90490107141700b605802b8152085d4066032018a0a3fe07c83841980c8062830413c0998003f81c20d806a831414009ec680ff07c82f817009e049810407f0007903841b00d40678324140092e282f81700b705702a01270007083781b00c90608246000ff07c839c1b00c905c4001f20f407803601900c505c02a3f01980a004f823010a04c02080f7fc1f20e106082f816e0ae05401078a0f9079035017c0bc05d82dc15c0ac04f824811403acc05d02d809804101f80bfe41c20c505c02801320858003e41e00e406a832018a0b80547f83e41e40ee07203841a80c105f0288125c0c1e00e607201c00cc064eac70307303900cc064eac7030b802000fa0710370140092030f004001f40e206e03400e005a0290044001fa0f207883901c20cd06082b40f980080034010407c03c01800a404c024fe06802780ec07003701800bc05a029a082000e206e030817809a0450180082000f206803081780a003801000640115c06801d80e006e03001780b405200eae03400f807603801780b40520260077f83e41dc0e406f03501820be051024be816c07c03c01d80a804001d00cc001fc0fa07403701b00bc03b01bf903841b00be05b828813e0990497102f011804001e40c202000c8022c0047014602d010007402400d00355409701b807c02f01680a401c0048003fc1f60f907583781a80be0494001e40ec07403400c00520260126001d008203e01900c004801d00ce001e40e8068030810407c03c00cca40d603e01e00c005e02d0130093701b007c03c01b80bc05a02a014f402ec1700ad05482901240910434001e60ae05401f00820310164001820be05b02b8152099048c001f20f2070833413e092048df010007f03e819408a03c01dc001e40e204901800a4040019,0x1b371aba1a3019d91980190018c1188217db179c174516b8164515ee158b152814c5142e13d8139c132c12c8125511e4118d113610df106e0ffe0f8e0edc0e860e300dbf0d350cdc0c900c100b930b150a980a1c099e092108a4082707aa073b06cb065b05ea057705040493042303b3034302d2026301f3018f012b00c700630000) else (0x1d00c6857e07f83f01f20e006b03501920c1057024c10007c03881900a004d02080e006002000257e097022810c08403700f806002f0130044009fe0fc07c838018209303e81c409a0410180083f01f20f006081300820300106c307f83c015e09303801840bfc08d86093030817c03fc509b03f016c09304001f00de04101f00ec06e03001067031412604e026012008babc1260730325d007e038018209300e0043f01f20f0060824808203001074037685f026c10007f837817c0b604001f40de06402e013407c03801bf903c01980c806282b80e006f027813008bf80f9078030412407102080c00415541f80a805102480f802880030417c0b8056827c123f80f9078030415c0a204901c40980410180083c81de0e406082e016c0ae05682ac1538d01fe0f9064030415c092024010407ff40e206e024811408203e01d80c005e02d0107f83e41ee0f207783901a80be05e02ec14409f04900ebe81820be05d82dc154041ce06601c40de06402600bf8a0ff07c83c81dc0d406082f816e092f2072033815c0a303881bc0c9d58e0612e03881b80c803e01d80dc06002f0074d816c06f03380f80700370197f83e41e40e406f03501820be05b8288124036fe07e03e41e00c102080c00412c03600f006002d0148032e008003881b80ca0450187142820ba04001fc0fa06e03201840bc04c024010407c020,0xfd10e9b0e010d6a0d070ca10c550ba30b4d0b1b0ac20a5f097708ed087d082407cd073606b9063905a304f2049c044603c8036502cb026701d0016d011600bf0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1760 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8643 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009200000100500202000040000008000110020010000120020101000100000010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8644 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8644 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8644 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8644 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8644 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8644 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8644 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8644 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8644 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8644 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8644 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8644 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8644 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8644 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8644 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8644 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8644 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8644 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8644 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8644 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8644 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8644 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8644 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8644 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8644 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8644 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8644 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 32, refAt (1728+i.val)<8644 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1760) : refAt i<8644 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8644, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1760) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8644, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1760
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e3838880b8e0e6e09808148c24bc052302e30148c207c052307530148c20240523067f069d40a1e0fde028783fa80a1e07a2028781e780a1e05ca0287817480a1e102a028783be820a2050b02850143c0a1c052307850148c0a440eb502e7837580b9e0dda08c48171c24bc05c7082f0171c207c05c708210171c1a04101102df847680b7e118607328166c1be4059b06fd0166c1fac059b0b050166c1f9c059b0b010166c0adc059b028b058740afe0e5602bf839280afe183202bf816e80afe0e3e097880bdc0f4402f703cf00bdc0da402f7093300bdc232402f702e500bdc0bfc02f7091104b6405e602f6017980bc82dc2015706a70055c1aa40155023d811e80afe048607848156c0ab4057f0073015fc02040a7102ad82b580ab600f2052a8151c0cec11b90295816f80a560666099e8141c1fd405070b130141c2324050708e70141c2f9c050708810141c2de4050709d303fc400ce0e2a08b68018c00cc006309e70018c00c419690017861f8005e002e02838018832d20503076d0140c1da41325027f818a809fe0e42027f84c3809fe1352027f83a5809fe05e60ac08003c001c14b5020b83908082e0ef20a5680a0c050418d901d18328807460c8a01d1852d8074601b200d280b1c2ffc02c7013d00b1c22b402c70a0900b1c058c03a3014d05b8406de06520cbe80d3c2564034f02a304c9402f6017a0c7080d1c06bc034701a500d1c1fe417150175850a805d603a209da80b9c247402e702ab00b9c0ab402e702cd00b9c1bec1325014780048051e18820a1480a2c0c34028b031f04c840496157a0125817a82382024703790091c0c640247095f0091c30cc0247034d0091c1ccc024707450091c1d2402470d170091c34f4024709430091c1afc024706c50091c0f5402470c7b0091c2514132d012181e880486079e012181728048605d60d3e808ac1c74022b027f016d403ce0fea00f38589803ce119200f383de803ce157a0c248078c0a0c01e3029505614038e06f200e381878038e116a00e381408038e01c600f186ab8354a01c703790071c0a0401c70c2106ac4035e0e2600d781bc8035e05ca00d781718035e061a00d7817b8035e121a00d783c08035e0f9e00d783a28035e0e8e02b48058c1fc401630b170058c0b8c16250015855c80056079e001581e8800561ac6001586c3800561b5600158394800561b72001581d38005601e20015858480056002a00b18205802c6158e00b18644802c6082200b1847c802c6046600b180b4802c6197a00b183f9802c60ca600b183f7802c60fd600b183f3802c60fc600b1806b802c607e600b186db802c6016200e3806a8038e030600e3808a81e8a0163070f0058c3224016307f30058c1fbc016307eb0058c0afc01630c170058c1ca401630ab90058c0f44016303cf0058c03c401630b090058c36dc016300f30058c1cbc016307310058c2c94016303a70058c23e4016302e70058c20b4016301690058c08cc016309290058c1b8c016306e10058c3554016300b10071c1edc01c703f90071c101401c707130071c0ad401c701390071c0f2401c7035b0071c1e8c01c7081b0071c082c01c701a704c74035e1b5600d786b18035e1b0e00d786dc8035e002a00d786448035e0fe600d783f78035e0fd600d783f38035e0fc600d7855c8035e079e00d781e88035e01e600d783948035e0e5e00d783988035e164a00d781d38035e11f200d781738035e105a00d782088035e0ca600d785638035e197a00d784948035e125e00d783098035e081600d780b48035e046600d780788035e161200d781b38035e0e1e00d7806b8038e01aa00e380708038e01c6012180c18048604120121808a804860f4601218502804860762012186da804860756012181eb804861a9a01218418804860582012183878048601ae01218644804860fe6012183f7804860fd6012181d38048615720121847c80486158e0121865e804860fba0121849480486079e012181e88048601e60121807a804860e5201218397804860e6201218592804860d8601218360804860d7a012181b380486182e012183d7804861b520121863f8048607a601218024836f2022b0209008ac036c022b0169008ac051c022b0123008ac0484022b0dad008ac2264022b063904e14035e191200d783f98035e0fde00d783f58035e074600d7805a8305a002b0729000ac2ae4002b03d1000ac0f3c002b00f1000ac2c24002b00f3000ac0e9c002b072f000ac1cc4002b0b25000ac1b1c002b070f000ac36ec002b07c1000ac1fe4002b040d000ac0f84002b07bb000ac20b4002b0b79000ac08ec002b0ba5000ac1fcc002b07ef000ac1fac002b07e7000ac1f8c002b0843000ac32f4002b0dbf000ac0afc002b0c2b000ac1ebc002b0015006bc0f6401af07b7006bc102401af00b7006bc192401af00b1006bc035401af00e3006bc36cc01af0d2d006bc05cc01af0175006bc20ac107500b7815f802de126a00b78371802de0dc200b781fd802de0e2600b7815a802de056e00b781ad802de079200b781cb802de051600b7840d802de07e200b780d1802de036e00b7808a802de153208a6800ac1b1c002b03e1000ac1fe4002b0b79000ac2e94002b07f3000ac1fbc002b07eb000ac1f9c002b07e3000ac210c002b07dd000ac1034002b023b000ac1ca4002b0ab9000ac0f44002b03cf000ac03c4002b0b09000ac1b8c002b06e1000ac02dc002b0db5000ac005401af00d5006bc30e401af03a1006bc192401af03f1006bc0fec01af028b015b40056028a0015811d800561572001581e78005601ae001580c1800560f460015851880056024a001586d68005611f6001584e080056002a0ac886dfc2ae41b7f03a706dfc36ec1b7f07bb06dfc1b1c1b7f03e106dfc1fe41b7f0b7906dfc2e941b7f07f306dfc1fbc1b7f07eb06dfc1f9c1b7f07e306dfc210c1b7f0cbd06dfc1f741b7f040d06dfc05141b7f023b06dfc24d41b7f03cf06dfc0f441b7f00f306dfc03d41b7f072906dfc1cbc1b7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x57f0144c2fcc0b65026d8183809b604da0916807ac0f3c01eb03d1007ac03d4051300ed05d0409960e1a0265855c809961006026583898099611460265816d809960fae0265813580996111e0265813280a260dca0289844480a2619260289848380a260ffe028983fe80a26149a0289839a80a260e7a028984a080a26122e028983d480a2606fe0289836b80a26054a0289815480a2605260289814480bd6117602f583c280bd6134a02f5852080bd60db602f5836c80bd611aa02f584db80bd6057202f581af826aa04d70cff0135c0c4c19950265838680996192602658401809960ffe026583728099604ca026b8531809ae1496026b813581e1205d70313066540b8e149202e384c980b8e132a) (ReplayFast.packedGroup 2 0x1ae120e006b8401801ae0ffe006b8161801ae051e02b88030c018400d7006b0043c2a9c010f0b7f04ea401fe17e2007f81e0801fe00fe008786038021e1812008785f98303200ff0bf1003fc0f0400ff08c9003fc1fd400ff07f1003fc212400ff0ca3003fc1f9c00ff008b003fc021c00ff007f0144c2c340513))))
def a0 : List (Nat × Nat) := [(3,0x4600b00490208074032011), (10,0x3f01f20f00608104060020), (11,0xb0057027810407c02000f807403200e), (24,0x5e02c010407c01f00e806402c00e), (25,0x1760b005682a814808c), (48,0xaa811f03700f807803001780b4054011), (53,0x3880fa05e02bc13408b), (63,0xe203f81fa0f907983000e2031), (85,0x9d02e80de06b01f00f0076032), (88,0x65f0628130090045), (91,0x71707f83f01820af04982000f80710278134074030), (94,0x17e07f02000fe07d03701900bc05401b808803e012), (107,0x1f80f9079038419e0c9062830417c0bb059024808a03a), (113,0x1fc0f9070833c18a0c104f0264124060), (120,0x4001c20c105f02bc122040), (121,0xd121c5067830417c0af054828812404c), (122,0x1ab838a005), (138,0x4001c20c105f02e013a040), (144,0x7142000f907803541700a8), (145,0x1fe0fc07c83c81e00ee07203841a80cf06082f815809c0490240098010), (146,0xe283c81c80e106f033c19a0ca06302bc144092), (160,0x6002400b004f024810407c030010006402200e), (162,0x4001f20f607383841920b8), (163,0x6802c014009204601800a4040019), (177,0xd6216004001840a804f024811404001d), (185,0x38a0f907b03a01820b805b8298142096), (186,0x10007103701a00b00500248118060008), (188,0x6b102f815009e01f), (189,0x35887141fe0f107083601920a0), (209,0x1abc1f807103681980c802d), (211,0x2000f907a03a017e0b805b82c01520a4), (219,0x1f20c906082a4148091), (232,0xc002c010407c0300100074032008), (261,0x1fe0fd07c83841b609d), (286,0x1920a20490244114089), (306,0x3880d5060828814009d04d0264124084), (309,0xe204041c20dd05c028013a099), (310,0x35c1920b805b8280132094), (319,0x10007e83d01c20db066831413a094), (320,0x2000f907a039c18e0b8), (321,0x689080039019e0b005101f00e004c), (322,0xf207202dc15e0ab0538288124084), (323,0x358197438a0d5), (328,0xe060f207803900e0064), (330,0x3c41ca0d0066832819208c), (337,0xf106682ec1600ad0510248118086), (342,0x33815c0ac0540138082031), (351,0x2000e106e835c1980c105f02e01600a0), (358,0x197017c0b904d00e805c02c), (367,0x1abc1e00da06b0350124070), (369,0x4001fc0f907a03a01cc0e006b032018a0b6), (371,0xcf05f02c015e0a3), (373,0x3880f2070837413a099)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33381e780cce01d6033385d180cce0fd6033383f380cce0d220333834380cce0dda033384df80cce05fa0333817480cce161e033384b480cce0f920333819b80cce12be033384b080cce168e033381e480cce078a0333811780cce195e03338107827ba065302550194c23f406530b3f0194c201406530b2d0194c222c06530adf0194c19ec065308af0194c2024065308ef0194c0f44065303cf0194c03ac065306870194c1a34065306930194c2bac06530b7b0194c2034065302710194c207c065302a10194c201c065302530194c239c06530ba30194c1fac06530b010194c02d40653063b0194c24740653031f0194c1f9c065307e30194c1f84065300f70194c1a44065307550194c1bb4065306eb0194c1ba40653024f0194c09440653091b0194c2bbc065302570194c0e0c065303230194c2d9c0653070b0194c35840653095b0194c32340653080f0194c0c9c065302590194c333c065303130194c1434065305030194c2214065302c10194c26f406530c1b0194c0b7406530b0f0194c20dc065303a10194c1c4c065300730194c186c06530b050194c18a406530bb30194c21ac13a90323857580c8e11ce0323859f80c8e11de032381e880c8e079e0323807580c8e1746032383f580c8e16020323805a80c8e0c760323848e80c8e0d0e032385a680c8e1ade0323803c80c8e155e032380368282a0633070b018cc235c12b5031380ed80c4e044e0313861880c4e16c20313810f82b4a061b03030186c0954061b0b3f0186c2014061b02a10186c2bac061b08e70186c2e8c061b08070186c0f44061b07570186c1d54061b02530186c0c64061b03770186c0c8c061b09ad04b3409c604aa0271818f809c615d602718473809c6167e027185d1809c60fd6027183f3809c60fc6027183f0809c60fbe02718129809c616020271856f809c6100e02718402809c604ae027181c1809c607820271803e809c616ae0271813880c36169e030d818980c360396030d858780c361456030d84ee80c3613c2030d867380c361976030d843c80c36107e030d811b80c360752030d85a880c360a06030d828a80c36061a0329818d82cca063f0b3f018fc143c063f07ab0282409c6078202718129809c615d602718473809c6167e027185d1809c60fd602718580809c60fce0271812a809c6100e02718402809c604e2031f840780c7e046e031f85e980c7e161a031f838580c7e053a0b2e8138c2bac04e308e70138c2cfc04e30ba30138c2c1404e302550138c201404e302bb0138c1bb404e306ef0138c1c4c04e302b70138c09c4063f091d018fc094c063f07eb018fc2c04063f07e7018fc201c063f03d1018fc1c3c063f0319018fc1fec063f0b65018fc08a4063f0779018fc0dbc063f0bd3018fc2d04063f0d07058640c660fd6031983f380c660fc6031983f080c660fbe0319812980c6616020319856f80c660dde0319837680c660e1e0319812b80c6607060319816080c66181e031981b380c661822031986d080c6616060319858780c660c760319803980c66061e0319840f80c660f1e0319818980c66160a0319838980c660f06031986b280c660f920319839980c66069a09608189c28840627006f05a740c3e0fd6030f858080c3e0e1e030f815080c3e16ce030f816e80c3e169a030f86b780c3e0e26030f869382c12060f08050183c1c3c060f07e70183c1f8c060f03cf0183c0f44060f00f90183c1a4c060f06910183c1a34060f06870183c201c060f0b2d0183c19f4060f06c70183c2e94060f08430183c24bc060f07dd0183c2b3c060f07b30183c0b04060f03670183c2b34060f0c2b0183c3684060f063b0183c02d4060f08f10183c2294060f00730183c0c1c061f0c890187c0a84061f02dd0187c306c061f071f0187c2ef4061f09350187c00e4061f02330187c05b4061f00d50187c082411310307803980c1e016a0307811d80c1e02860307863280c1e18be0307802880c1e008e0818817fc203c05ff0c81017fc2de405ff0ba5047e406ae04a201ab8127806ae04aa01ab8129806ae04ae01ab81c1806ae0ffa01ab83ff806ae100201ab8401806ae167e01ab85f8806ae058a01ab847e806ae07ee01ab8496806ae11ee01ab8203806ae082a01ab805d806ae0f3201ab8554806ae191e01ab8648806ae0f7201ab8207806ae082601ab803d806ae037201ab80c9806ae035602ff835d831ba05ef07eb017bc1f9c05ef00b5017bc18ec05ef067b017bc22e405ef0809017bc070c05ef01b9017bc0e6c05ef0795017bc2b7c05ef070f017bc2d4405ef081f017bc221405ef02c1017bc0a8405ef0b67017bc2c3405ef02dd017bc359c05ef0bb7017bc01e405ef0aaf017bc1c4c05ef0b0f017bc01b405ef0b7d058240bd6079e02f581e880bd611de02f5849c80bd6157a02f5807580bd610520afe816dc232405b708e7016dc24cc05b70bdb016dc2bac05b70b79016dc0ed405b708fd016dc203c05b707fb016dc2fc405b703cf016dc0f4405b70805016dc0bb405b702c1016dc1f241a49008d83fe802360ffe008d804680b6e012e02db80e080b6e038602db80dc80b6e037a02db840080b6e017602db831480b6e17e202db840180b6e01c202db80f880b6e13ae02db85be80b6e0c4202db805180b6e00ae02db814980b6e109e02db83f480b6e0fda02db83f880b6e0fea02db847380b6e17ce02db85ed80b6e16f202db865480b6e17ea02db858c80b6e101e02c3835b80b0e13de02c384f980b0e047202c381d580a3a052708430149c2e7c052707dd05ef40a3e11ce028f85f380a3e175e028f85bc80a3e166e07fa813ec24bc04fb08c3013ec2024103d0245838b8091604fa0245837280916112a0245853180916048a0816800ec233c003b090f000ec007413b1028b859f80a2e17ba028b85e882eb204e708030139c1ffc04e702c50139c09cc11950075803a830d2051308030144c1c54051308d305874022e120e008b84018022e0ffe008b81618022e051602b88043c1c1c10f9) (ReplayFast.packedGroup 3 0x8fd0138c2cfc04e308ef0138c0f4404e303cf0138c03ac04e3031f0138c094c04e30aeb0138c239c04e30ba30138c1fac04e30b010138c19ec04e308af0138c2cb404e3088b0138c2b7c04e3080d0138c2dec04e306930138c1a4404e3068d0138c1a1c04e308070138c201404e308090138c095c04e3091d0138c18ec04e30271017bc207c05ef02a1017bc0ca405ef03bf017bc070c05ef02f701afc2d4406bf088501afc0f1c06bf02c101afc0ccc06bf050301afc0c0c06bf02e501afc29c406bf096701afc1f2406bf0b4d01afc35bc06bf079301afc258406bf007901afc353c06bf03c501afc20fc06bf0239068a40cce05820333815080cce15d60333847380cce167e0333847780cce07a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6450186c1bbc061b06eb0186c1c14061b02af0186c0e24061b0b450186c0f14061b030d0194c203c06530a7b0194c054c0653036b0194c27cc06530c1b0194c079406530cb5041b40bde0cf602f7840480bde076a02f781df80bde037202f780e180bde103e02f7844280bde060602f786d080bde05ba02f784b480bde0e3e094c8138c095404e3) (ReplayFast.packedGroup 1 0x186c0954061b0b3f0186c201c061b0aeb0186c239c061b0ba30186c1fac061b07e70186c1f8c061b07e10186c2c0c061b08050186c0af4061b0cc10186c20d4061b))))
def a1 : List (Nat × Nat) := [(14,0xaa811e01f00dc05e02000f8068014004), (58,0x4b007602f016809002200b), (67,0x1e60bc05b82a413a085), (69,0x3880fa05e02bc15a09a), (70,0x1c40a082b014409f04c024812206f02780c005e02600b805001c004), (213,0xe2027c12208f04201f80f0065), (290,0x2aa02ec13a09a04c8244014004), (312,0x27c12409104782100ca037), (313,0x1c407982b413e08b), (318,0x38183c00e4070), (324,0x2fc07101e60bd), (325,0x7101f20f20708300124011), (327,0x1ac41b009f04881f80e0060), (329,0x5d00510260124037011005c014004), (353,0x35885e013e09103f01e40ec0700340194082038), (365,0xd620ee067027c12208f03f01e00d4066), (378,0x358071410a065), (379,0x3a083c81d40cc064830417c0b8058028013e091037819409e02f), (383,0x35783e013e09104782100f0065), (387,0x6340e283e419c0a004f824c12208a04302100fc06e032813c05e00e), (390,0x1daceac6ed2bf83c81e20c9058028c13e092048823c0e806e03601a00ae04c02400d8048012), (391,0xcb810007c83c41820be05b02b81460a004881a009804801f00e005a00e), (393,0x1c08d5e07f03c81d00d0054027810406e02f), (396,0x1c80d406603141820b00548298148091), (399,0xce0518138098048), (401,0x5702a014606e032810406e00e), (409,0x4001fe0f207883b819a0c1051827c12409103c8194082038)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb00b6c36c402db0ba500b6c2e8c02db0b7900b6c1fac02db0b0100b6c05b404e303a30138c0b0404e302cf0138c0aec04e302c90138c1fec04e30b050138c070c04e306490138c09c405cb00cb0172c089c05cb02230172c08ac05cb02050172c0bfc05cb07f90172c2b3405cb0a1f0172c34cc07fd02718129809c6041a02718499809c6195202718477809c607a2027181e7809c601d6027185d1809c60fd602718580809c604aa027186d8809c6165a027185d2809c616f20271812b809c602da02718160809c60ff6027180e1809c601ee02718594809c6057602718582809c6057a02718581809c6100e02718163809c6059202718167809c60746027183f3809c60d2202718346809c6115e027181da809c6070602718690809c60ff20271813880b9600f202e5803980b96161a02e5858780b960de202e5819c80b96128e02e584a580b961b3a02e5812e823ca04e30b2d0138c2e9404e30b790138c24cc04e308ef0138c0f4404e303cf0138c03ac04e30ba30138c1fac04e30b010138c070c04e306910138c03dc04e30b290138c1a3404e30d210138c1fe404e306490138c1f9c04e307e30138c1b1c04e303b50138c081404e30a550138c2ef404e302710172c00e405cb00350172c2e3c05cb0b9f0172c34cc05cb0ac501ff409c60c920271831d809c6038602718594809c614720271806a809c604060271810a809c6192a027180f082b4a040b09330102c23bc040b03d10102c0f3c040b00eb0102c2e8c040b07eb0102c2c04040b06930102c1a34040b08f10102c2ecc040b09ff0102c01bc13a9016d8499805b61952016d8477805b607a2016d81e7805b601d6016d85d1805b60fd6016d83f3805b60fc6016d8580805b6165a016d85d2805b616f2016d8497805b61b62016d8349805b60d22016d8346805b60d0e016d8403805b60d8e016d863f805b60762016d8172805b604e2016d8581805b605ee016d83fd805b60f66016d8566805b60666016d86d0805b605ba016d860d805b611e2016d81d0805b60e26016d838f805b6177a016d8039805b6160a016d849a805b602da020585d98081604660205844c80816040a0cb88199c18ec0667070f0199c1c2c0667070d0199c203c066707b90199c24ac066702390199c01e406670cf10199c0574066701e904f840bde0fd602f7858180bde160202f780e180bde05ee0333816e80cce0e1e0333838580cce101e033383dc80cce1ade033380ed80cce044e0333803c8345205ef0713017bc1c7c05ef0b05017bc24d405ef0223069040b960e6202e5839780b9606f602e581b58233204e306e30138c247404e306df0138c1c1404e302af0138c0e4c04e309330138c23bc04e303d10138c0f3c04e300eb0138c2e8c04e307eb0138c2c0404e30b2d0138c2e9404e3092f0138c368404e302dd0138c23c404e307130138c1c7c04e300730138c2c1404e309350138c02cc04e30bb30138c2df404e3006f065c408360cf6020d8457808361012020d812880836049e020d812a8083604a6020d812b808360706020d847e808361236020d8375808360dde020d857580836167e020d847380836079e020d81e880836165a020d847780836100a020d84038083601d6020d8346808360d26020d8445808361746020d856f808360fd6020d83f3808361602020d83f1808360fc2020d818f8083604e2020d858180836057a020d8382808361982020d815780836106a020d8137808360c8a020d810680b960f5602e5817480b9610f202e5839980b9605ca02f7817b80cce077e033380dc80cce03860333840f80cce16a20333844280cce06660b54817bc2bac05ef08e7017bc2cfc05ef08ef017bc0f4405ef03cf017bc03ac05ef0ba3017bc1fac05ef0b01017bc1f9c05ef0b0f017bc01cc05ef0b03017bc1c1405ef02bd017bc2cb405ef088b017bc2b7c05ef06ef017bc1bb405ef02f701afc207c06bf030d01afc0b7406bf071301afc1c7c06bf0b0501afc2d1c06bf00b301afc2ecc06bf09d501afc01bc1971030d838280c3606d6030d81bb829ea05ef07eb017bc2c0405ef0073017bc1a4c05ef068d017bc0ca405ef03cd017bc0b4c05ef0d83017bc359405ef01c9017bc2244160902e583f580b96160202e583f380b96161e02e5803980b960dde02e5837680b96054202e5816880b96103e02e586b280b9616ae02e5858280b96016602e5851080b96176602e5803782752041b0aeb0106c239c041b0b3f0106c23bc041b03d10106c0f3c041b00eb0106c2e8c041b07eb0106c2c0c041b06ef0106c1bac041b02550106c2014041b02bd0106c1c14041b02af0106c09bc041b031f0106c094c041b0b010106c1f9c041b0b2d0106c222c041b0adf0106c1a4c041b068d0106c201c041b06ed0106c19ec041b08090106c0e0c041b05030106c0b94041b07330106c083405ef039d017bc0a8405ef02d1017bc0a6405ef081f017bc359405ef0b0f017bc2d5c05ef0b05017bc013c05ef00b3017bc288405ef006f04ea4083615d6020d83fb80836167e020d81e78083607a2020d807b80836165a020d84738083611de020d8075808361746020d83f5808361606020d8377808360dd6020d812a80836100a020d815e808360e0a020d81578083604de020d82818083605ca020d841e808360e66020d8403808360fce020d83f1808360fc2020d866080836106a020d832280836168a020d81e280836063e020d8129808361602020d833d808361116020d856f80836101a020d85bd808360d26020d8348808360d1a020d8343808360eae020d8376808360dd2020d840480836076a020d812b808360706020d818c80836169a020d803c8083605ee020d818680836103e020d819480836079a020d8169808361b06020d86b28083603f6020d810680d7e160a035f84f780d7e0c92035f85a980d7e1156035f868181fea065307eb0194c2c04065307e70194c3684065302dd0194c2c3c065307130194c2c14065300b30194c2ecc06530a210194c01bc13a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xacd00ecc191c03b3023700ecc1e9403b301fb00ecc27c403b303ab00ecc057403b307b105cf407160cfa01c58363807160fce01c583f180716108601c583ee80716160201c580dc8071600fa01c5859480716017201c5867380716045201c580e280766043a01d980e58076613d601d984f480766141601d984ea80766078a01d981e480766072601d981cb80766183e01d981018076600ae01d985d980766192a01d9840c8076614aa01d980f0807660cd201d983308076603b202718020809c6177a02718641809c615a20271865a81e8202db020d00b6c24cc02db08af00b6c0ed402db025500b6c094c02db025700b6c0e0c02db0ca900b6c0f3c02db03d100b6c2cb402db08ef00b6c201c02db) (ReplayFast.packedGroup 2 0x7cc24cc01f306c7007cc0f3c01f303d1007cc2cb401f308ef007cc201c01f300eb007cc1a1c01f3068d007cc1a4401f300f900e2c03dc038b0db100e2c2e94038b0c8900e2c2e8c038b0b7900e2c1fac038b07e700e2c2c04038b07e300e2c01f4038b01b900e2c071403b307fb00ecc0c1c03b307b300ecc203c03b3))))
def a2 : List (Nat × Nat) := [(124,0x38a0f0067030415c0a004f824c12208a04302100ca00e), (182,0x78830416009f048823c108065), (258,0x71415c0ac04981b80ca03e01e00ec06000e), (262,0x13e092048823c108065), (390,0x4041e20c105f02dc146036), (404,0x65c080030417c0b805802b814009f04881c40dc06c02080c004800e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117053f406660cf6019985f880666101e019985bc806660c4a019983f18066602da019983f5806660fde019983f980666115201998445806661732019984058066610060199855f806660d7e019985de80666100201998324806660ffa0199831d8066611d601998473806660fea019983ff80666058a0199835e80666076a019980cc8080e03b20203810180836161e020d846d808360dea020d81518083611ba020d80d580836177e020d841480836077a020d819c808360566020d83ad808360baa020d835d8083602e2020d85e0808361026020d83e38083606a2020d84c580836079a020d806780836041208988101c1894040700810101c034c040700dd0101c037c04070aaf0101c0714040706830101c0e041b0901d983ff80766100601d98162807660d7a01d9835f80766007201d9801a807660b9201d985cf807661a3e01d985d880766061608fe80e2c27dc038b0aa500e2c0dfc038b081500e2c0c0c12dd01ab835e806ae0d7e01ab838a806ae11b601ab837a822da0333080300ccc2afc033306bf00ccc1f8c03330bbd00ccc2004033306bd00ccc04a40333039700ccc013c03330b0f00ccc1c54033308db00ccc1bd4116d016d8401805b6157e016d835f805b6177a016d81ca805b61002016d83fe805b60d7a016d8580805b6176e016d8094805b6072e016d85d9805b60e2a016d846d805b60dea08b68094c01e4025308010094c1924025307fd0094c18ec025308eb0094c1ffc025306bf0094c23d4025309030094c01b4025300350094c27dc02530b9f0094c0dfc025307090094c1b9c0253026704bf401c617e200718407801c616f200718473801c60fea007183f8801c610060071855f801c61002007183fe801c60cf6007185dd801c60bea007182f5801c6160e00718424801c60c9a007183f7801c60fce007183f9801c61116007185cc801c602da00718411801c600e20129809480666161a019985db8066603560199814d806620357062500d5c18f4035705b500d5c02ec0357080f00d5c2de4035708e700d5c1fd4035707f100d5c21240357058100d5c2ecc03570d2900d5c2df40357068300d5c01bc13fd012983fe804a61002012985f8804a60b6a0129805d804a6160e012983f7804a6101e012985bc804a611ce012983fa804a60fe201298424804a610060129855f804a61776012983ff804a60d7a0129835f804a60e0e01298120804a6053e012985eb804a60de6012984ad804a6033201298414804a60726012982c0804a6176601298009804a6036a012985be804a600de09728038c19ec00e30bf10038c17d400e30b070038c1fbc00e307f30038c222c00e30b990038c202c00e307fd0038c200400e305b50038c02ec00e3080f0038c2de400e308e70038c1fd400e307f10038c212400e307e70038c200c00e30abf0038c2eec00e3064d0038c1ffc00e306bd0038c1afc00e303b50038c0e7400e301990038c160400e30bb30038c189c00e300710094c2c34025307070094c090402530bd70094c1bcc025309a10094c299c0253095b0094c20a4025303b90094c0c9c0253075b0094c0e4c025300130094c06d4025305df0094c27f4025301370094c039c0253006f0094c04a403570a8f00d5c2794035709ed00d5c0f0c035706bb00d5c070c0357016b00d5c17dc0357081300d5c17c40357036304dc4066617e2019984078066616f201998473806660fea019983f8806661092019983f380666160e019983f780666100201998326806660bea019983fe806660c5201998401806660ffe0199835e806660d7e019981da8066611b60199837a8066605460199846e80666177e0199841480666077a0199819c806660eb6019982fb8066614a60199835d8066602e20199858680666176e0199831e806660c4a019980cc806ae12de01ab81bf806ae047e01ab8121806ae08e601ab82ef806ae0c3601ab843381f420333062500ccc1af4033303fd00ccc19f4033306bf00ccc203c03330b7900ccc239c033307f500ccc1fc40333084900ccc1f9c033307e300ccc210c033307dd00ccc2094033303a900ccc0c0c033305df00ccc0664035700e700d5c2a4c03570a8d00d5c284403570a0300d5c045c03570005045f405b617e2016d8407805b616f2016d8473805b60fea016d83f8805b61092016d83f3805b60b6a016d82fa805b61006016d83ff805b60d7a016d835f805b6076a016d80b6806ae00ee01ab803d806ae161e01ab8586806ae0e2a01ab846d806ae0e0e01ab8120806ae14d601ab85dc806ae051a089e80b6c2fc402db05b500b6c06e402db01ab00b6c1ff402db080100b6c02ec02db080f00b6c2de402db08e700b6c1fd402db07f100b6c212402db07e700b6c17d402db080300b6c1ffc02db06bd00b6c1afc02db03b500b6c05b4038b071500e2c236c038b06f500e2c2374038b08b700e2c0ef4038b039700e2c0a34038b09d500e2c1d6c038b01cb00e2c071403b303b900ecc064c03b30b0d00ecc1c1c164501c5835e807160d7e01c584f080716180601c581d4807160bbe01c5811e825ba035707fd00d5c200403570bf100d5c16d4035700bb00d5c203c03570b7900d5c239c035707f500d5c1fc40357084900d5c1f9c0357039d00d5c05b40357029700d5c2c340357062500d5c2f640357006d00d5c064c19e1016d82da805b6101e016d85bc805b611ce016d83fa805b60fe2016d8424805b60b02016d85d9805b61122016d80378275201f30251007cc093c01f30255007cc083401f300f900b6c201402db0bf100b6c24c402db092d03cc403e6041a00f98128803e6049e00f9812a803e604a600f9812b803e6070600f980b6803e6073a00f98150803e6053200f9814e803e601f201ab83dc806ae0ffa01ab8400806ae17e201ab8498806ae0c7a01ab8207806ae07ee01ab8203806ae035601c581f78071603260d2e80b6c083402db025100b6c093c02db025500b6c094c02db025700b6c0e0c02db016d00e2c03e4038b07ff00e2c1c141925) (ReplayFast.packedGroup 3 0x16d83ee805b61006016d855f805b6177a016d8312805b61002016d8324805b60ffa016d831d805b611d6016d85f8805b6101e016d85bc805b611ce016d81be805b60d7a016d80b6806660fd6019983f7806660fe6019984548066616f60199841280666033201d9801f80766008a01d980ec8080e119e020380138080e040602718069809c6010202718587809c611b602718151809c611ba027180d5809c610520271819c809c6072e02718008809c6022e027182ea809c61506027180b882742040708010101c009c040708030101c1af4040706bf0101c037c0407020d0101c2c3c040708db01014083601020be88101c1af4040706bf0101c0a8c040701ab0101c20a4040703970101c00440407))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16d833e805b60fc6016d8421805b6177a016d83ee805b602da01d981ce8076604be01d9814d80766161e01d980cc80766173e01d9868980766006a01d98345807660d0a01d9806980766146a01d9806c8076601ba01d9855a8076607ea01d9862b80766104a0bcc80ccc1c24033306e700ccc099c12fd016d833e805b60d7e016d83f1805b61086) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16d812a805b6049e016d8128805b601f2016d8038805b60c92016d83fe805b60c76016d8475805b61006016d855f805b60c52016d85f8805b60ffe016d835e805b60d7e) (ReplayFast.packedGroup 0 0x5b60c4a016d8400805b60706016d812b805b604a6))))))
def a3 : List (Nat × Nat) := [(56,0x3880ce06002b814009f048822810c08503c019408000e), (124,0x9f048823c108065), (148,0xba01c4060028013e08502080bc054029013009003a00e), (182,0x17e03880f1060027c12208f03c019409e029), (204,0x16e0a004f8264110085), (213,0x2ec1600ad055024410c085), (226,0x68832e84a01e20b0050024411803801800a404c024), (262,0x96010407602d014809003a00b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc63006740b260d7a02c985f880b26101e02c985bc80b2616f602c9841280b260c3602c9801a80b260cf602c9845480b26111602c985cc80b26101602c9840080b260c9202c983fe80b260c7602c9847580b2611ce02c983fa80b260c5202c9848380b26100602c983ff80b2606fa02c9835f80b26076a02c9838380b26048202c984d080b2614ce02c984ad80b26077202c9819380b2610ee02c983ad80b26054e02c9840a80b26123e02c9809b80b2601ce02c9816480b3e116202cf84b780b3e10ba02cf81c080b3e0d9a02cf842080b3e109602cf816780bde0d1e02f7817280bde075e02f780b580bde02e202f7841f80bde102202f781b880bde065602f781ac824ea05cb09c30172c049c13d902cf807380b3e0c3602cf842a80b3e0fb602cf842b80b3e059e02e5838c80b960b4a02e5835d80b9603620c588167c186c059f07030167c2164059f03c30167c216c059f085f0167c03fc059f0ce9046740b26006a02c9840080b260c9202c983fe80b260c7602c985f880b26101e02c985bc80b26100602c9818280b26068602c981a480b26107e02c980b580b2617c202c983da80b26046602c9811580b26102202c982d380b2606b2098a8138c19ec04e30bf10138c203c04e30b790138c1fcc04e308a90138c222c04e30b990138c202c04e308e70138c1fd404e307f10138c1fb404e308010138c1ff404e306290138c241c04e308030138c1ffc04e306bd0138c1afc04e303b50138c2c0404e308510138c14fc04e307eb0138c1c1c04e302410138c2f5c04e309a10138c299c04e308290138c0ee404e303270138c1d6c04e308150138c247c04e300e70138c2c3c04e306270138c06d404e30c590138c0f0c04e306bb0138c204404e307190138c26e404e307030138c0d2404e306cd04b7400f61002003d8324800f60ffa003d831d800f611d6003d85f8800f6101e003d85bc800f611ce003d83fa800f60fe2003d83f6800f60ffe003d8101800f61006003d855f800f606fa003d835e800f60d7e003d833e800f6007a02718580809c610a20271829f809c6099e02718231809c60fd6027183f1809c60e0e02718120809c6053e027185eb809c60de60271801a809c60c36027183f7809c6134202718414809c601a602718193809c601b60271806c809c6102a02718674809c605260a2c801ec2004007b0649001ec1ff4007b063b001ec23ac007b07ff001ec080c007b0803001ec2afc007b037d001ec1af4007b06bf001ec19f4007b003d0138c1fbc04e307eb0138c1f9c04e307e30138c2c3404e30bbd0138c2e7c04e307070138c090404e3029f0138c1bcc04e300350138c186c04e309a10138c256c04e300d30138c0c9c04e303930138c036404e300e10138c2bfc04e309d70138c28b404e300570149400f61002003d8324800f60ffa003d831d800f611d6003d85f8800f6101e003d85bc800f611ce003d83fa800f60fe2003d83f6800f60fd2003d83ff800f60406003d8401800f6157e003d835e800f60d7e003d833e800f60fe6003d85bd800f6007a027181c8809c60c4e0271811f809c61086027185de809c6173e027183ee809c6006a02718412809c601a60271806d809c604ce02718070809c602da08288133c2fc404cf08030133c1af404cf06bf0133c2f5c04cf0cd30298408fe1006023f83ff808fe0d7a023f835f808fe109a023f8427808fe0e0e023f8120808fe053e023f846d808fe11ba023f85e1808fe068a09a0801ec2fc4007b080f001ec2de4007b07f3001ec22a4007b08eb001ec239c007b07f5001ec1fc4007b07ed001ec1fa4007b0803001ec2004007b07ff001ec1afc007b03b5001ec00f4047f023f0133c213404cf07070133c090404cf029f0133c1bcc04cf0a670133c256c04cf075b0133c0e4c04cf091f0133c2df4109d023f85f8808fe101e023f85bc808fe007a023f83f9808fe16f6023f8400808fe0c92023f83fe808fe0c76023f8475808fe11ce023f83ff808fe0406023f8401808fe157e023f8314808fe0d7a023f835f808fe0cfa023f8421808fe177a023f85cf808fe0fba023f801a808fe1a26023f8412808fe01a6023f8345808fe01b6023f851a808fe02da023f8414808fe0492023f85eb808fe0a62023f814d80a8a02db061b00b6c00d402db080100b6c192402db08eb00b6c200c02db07fd00b6c2aac02db0ce900b6c029c02db08d1045f400f60fe6003d8445800f61002003d8324800f60ffa003d831d800f611d6003d8473800f60ffe003d8101800f61006003d855f800f60d7e003d8070800f600de003d8450800f601a6003d801e805b6107e016d8182805b602da023f85de808fe006a0b9e80b6c1fd402db07f100b6c1fb402db07e900b6c1af402db06bf00b6c213402db0bd700b6c2f0c02db082900b6c213c02db004f0490404a61002012981c1804a604ae01298129804a604aa01298127804a604a20129807c804a600e201298324804a60ffa0129831d804a611d6012985f8804a6101e012985bc804a611ce012983fa804a60fe2012983f6804a60fd2012983ff804a6040601298401804a6157e01298314804a60d7a0129835f804a60cfa01298312804a602da012983f3804a610a2012983f5804a600f20129801f804a60fde012983f9804a616f601298094808fe047e026780708099e00da026780698099e155e026784fb8099e0d0a026784358099e0042026782118099e18b6026784278099e11b60267814d80712047f07fd011fc00fc047f0803011fc2004047f08f5011fc2df4047f0397011fc213c047f029b00d54076600f201d9831280766100201d98324807660ffa01d9831d8076611d601d98314807661a2601d9801a807660d0a01d980698076601ba0cf08094c1ff40253003f0094c01e4025308eb0094c2004025306bd0094c1afc025308430094c2ef402530b9f0094c1f740253012900ecc209403b3005700ec4080e0e12020383738080e047e02038133825fa03b3037d00ecc1af403b30bcd00ecc2f7c19f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x267833d8099e17e2026784078099e16f2026783f98099e1152026784458099e1732026784058099e073a026784008099e0c92026783fe8099e0c76026784738099e0ffe026781018099e10060267855f8099e058a0267835f8099e0cfa026781da8099e1086026785de8099e173e026783ee8099e0c36026781388099e00e60267813380b26105202c9816780b26161e02c9829880b260fce02c9816481faa059f00350167c2004059f06490167c1ff4059f063b0167c23ac059f0bf10167c200c059f07ff0167c1af4059f06bf0167c236c059f08dd0167c06ac059f0bbf0167c0ef4059f03390167c0acc059f075b0167c2044059f0bc10167c204c059f07c70167c0d44059f098b0167c0f34059f) (ReplayFast.packedGroup 2 0x26781ce8099e17e2026784078099e16f2026784738099e0fea026783f88099e0fda026784018099e0ffe0267835e8099e0d7e026781388099e04ce02c983f780b260fd602c983f380b26160202c9858680b2600e602c9838380b26048202c9858780b26134202c9846d80b2611ba02c981a282f0a04e307e90138c1f8c04e3023f0138c01cc10a1))))
def a4 : List (Nat × Nat) := [(30,0xe203c41800ae050027c12208604281e00ca04f02080c005000e), (148,0x3880f1060027c12208f03c019409e029), (182,0x2aa071025c11c0428134082030017807403200e), (236,0xe203000ca04101780a403a019), (257,0x16e0a004f8264122085), (287,0x2fd17443880f1052028013e0910430214058028), (307,0x1c407883381800ae052028013e09104302140f00650278104062028), (312,0xc6c5d10e203c415c0a4050027c1220860428104062028), (359,0xed21c407903c41c80c005f02c015a0a4048821810a078026810403a019), (370,0xd805c028013408803c010007402800c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30b826480c2e09a2030b826980c2e0636030b81ab80c2e0f8e095e8183c1184060f04670183c1194060f045f0183c1174060f07c70183c0d5c060f031b04af40bde0ffe02f7840180bde058a02f7840080bde0ffa02f781da80bde1a5202f7816180bde04ce02f7821b80bde086a02f7821980bde087602f7821e80bde063602f781ab80bde0f8e095e8161c1284058704a90161c127c058704a70161c128c058707c70161c0c6c0587035704af4008e0ffa002383ff8008e1002002384758008e03b20023811c8008e044e002383248008e0d6e002383208008e0c520023806e8008e01c2002380f88008e10c20023801180b0e025202c3804a80b0e058602f783fa80bde0fe202f783f680bde176a02f785de80bde04ce0b9e8011c1adc004706410011c0aa400470cb70011c27e4004700950011c27cc004703ab0011c008c05ef0467017bc117c05ef0b37022e40aa6085602a986898125203b3064900ecc1adc03b3064100ecc18a403b300d100ecc037403b300e100ecc07c403b309ef00ecc314c03b3009500ecc04a403b3042b00ecc344c0929012980278275a00e306b70038c190400e303c10038c064400e302370038c266c00e3096f0038c0ea400e300710094c06b4025300850094c1e6c025301cf0068401c600e20129858d804a6087e01298255804a617c60d128038c0f0400e30ae30038c034400e300dd0038c073c00e30cf10038c276c00e301b90295400f604ae003d807c800f60ffe003d8101800f61006003d855f800f617e2003d833e800f604a2003d8127800f604aa003d8129800f60706003d8038800f6007a012980948076603b202a9837980aa60dea02a982b880aa60b3e02a9857180d7a03b30bf100ecc200c03b30abf00ecc1ffc03b3020300ecc04a403b3080100ecc192403b307fd00ecc18ec03b308eb00ecc1af403b306bf00ecc19f403b303b500ecc0aa403b302f700ecc0764060f030b0183c0c1c0737070701cdc09040737035f01cdc1c54073708db01cdc2ee407370a6b01cdc0bfc0737039701cdc0e4c073704f101cdc121407370035048140d7e1002035f832480d7e0ffa035f831d80d7e11d6035f840780d7e16f2035f847380d7e0fea035f83f880d7e0fda035f83f480d7e0d7a035f835f80d7e109e035f81f680d7e0b26035f842180d7e0372035f83ee80d7e104a035f819980d7e089e035f807080d7e1182035f801a812ea066708010199c1ff406670a0b0199c2754066700470199c015c117d02ff835e80bfe0d7e02ff846d80bfa0617063b0185c1894061701930185c33c4061700dd0185c01b4061708c10185c2f64061701b90185c139c06170035023d40c1e0c920307831d80c1e101e030785bc80c1e11ce030783fa80c1e0fe2030783f680c1e0fd20307835e80c1e0d7e0307825280c1e07ce030782ad80c1e08720307842680c1e006a030780dc80c1e10860307846080c1e0fba0307807080c1e104a030784ea80c1e14160307802b80c1e008e08be817fc200c05ff0715017fc1ffc05ff0707017fc090405ff0297017fc2ee405ff095b017fc0a34113d01d985f880766100601d983ff807660d7a01d9835f80766076a01d98276807660b3e01d9823f807660c1e01d9838a8076611b601d980ec80bfe0ac602ff838380bfe048202ff814b80bfe177202ff84ad80bfe051a089e817bc2fc405ef0803017bc1ffc05ef06bf017bc0e7405ef0079017bc01f405ef059f017bc183c05ef0563017bc06ac05ef0707017bc090405ef028d017bc299c0eb502a9840080aa60c9202a983fe80aa60c7602a9847580aa60ffe02a9810180aa6100602a9855f80aa60c5202a985f880aa60d7a02a9835f80aa60cf602a981da80aa60b9e02a982e880aa60b8a02a9858080aa6099e02a9823180aa60ae202a983f580aa6006a02a9830d80aa611b602a983f780aa6118202a983f980aa6039e02a985fa80aa6111602a985cc80aa6101602a9815480bde059e02f7851280bde073a02f7804480bde035602f7829f80bde051a02f7838380bde048202f7844f8256a059f068f0167c1a2c10c102a9840180aa60e2a02a982e880aa60ffe02a9816280aa60ffa02a9835e80aa60d7e02a981e680aa6047602a9811880aa6045202a982e480aa60baa02a9840980aa6063602a981ab80aa612ba02a9815480b3e06a202cf81a980b3e0f2202cf85fe80b3e0f960cfc8094c2004025306490094c1ff40253063b0094c23ac025306290094c200c0253067b0094c189c025301290167c0b3c05ef05cf017bc174405ef0b01017bc133c05ef0463017bc06b405ef0085017bc1fac05ef0d13017bc00d405ef07ef017bc0f0c05ef06bb017bc1a1405ef00d3017bc1fcc05ef05d5017bc037c05ef01cf017bc222c05ef09f5017bc289405ef0b99017bc004c05ef03cd017bc08a405ef080b017bc16fc05ef0a61040940b3e11d602cf840080b3e00e602cf816480b3e09da02cf8133811fa0593004f0164c06e4059308910164c01bc13a9026780398099e0c4e026783fe8099e0c76026784758099e1002026783148099e1a260267801a8099e0d160a348094c189c0253080f0094c2de4025308e70094c2b54025304e70094c11ec025306090094c00d4025301ad051a400f60ffa003d81c1800f604ae003d8129800f604aa003d8127800f604a2003d807c800f600e2003d831d800f617e2003d8407800f616f2003d8473800f60ffe003d8101800f61006003d855f800f6058a003d8400800f60d7a003d835f800f60cf6003d81da800f6007a01298585804a610720129856a804a60c1601298273804a608f601298445804a60fde012980ec804a6006a012985cc804a60fd6012982ad804a61016012983f3804a6053e012985eb804a60de601298579804a6059e01298587804a60c4e012980da828d2007b0383001ec095c007b0253001ec0954007b024f001ec0944007b00f9001ec01c4007b0bf1001ec04a4007b003d0133c099c059306f30164c1bd40593053f0164c01cc0a61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f81828017e0606005f829d8017e0a6e005f80ca83442004708010011c1924004708eb0011c1adc004707fd0011c1904004707ff0011c200c004702c50011c18a4004703b50011c008c00bf0683002fc065c00bf02a9002fc013c00bf09ff002fc037c00bf005f00ecc01bc03b308a100ecc04a403b309d500ecc0f3403b3022700ecc08e403b3022f00ecc078c03b3009300ecc0efc03b302c300ecc32d403b3043300ecc10ec03b3043d00ecc0c6c03b3035704af4008e1002002383248008e11d6002383fe8008e0c82002383ff8008e1006002381628008e076a002380ec8008e079a002381138008e0472002381178008e004602f7806980bde05ee030b818380c2e006a030b826680c2e0996) (ReplayFast.packedGroup 2 0x7660d6e01d981ce8076612de01d980ec8078e15c601e3803c8078e060a01e381818078e085201e382968078e0a5201e380ca8344203b306b700ecc10fc03b3056f00ecc149c03b3030500ecc065c03b30d1102b64017e1002005f83248017e11d6005f835b8017e0046005f81ce8017e0102005f80398017e12de005f82158017e0a7a))))
def a5 : List (Nat × Nat) := [(17,0x1c406002b81500a204f827013009103c81c00ca04101800b404800e), (30,0x71018009f048823c0f0065), (47,0x7101800ae054028814009f04e026012208c04401e40e006502080b404800e), (56,0x67030015c0ac05402801380980488230110079038819408203e01e00dc064024), (148,0x9700f807603001780b404c00e), (236,0xc005702b01500a004c024411808803c81c00ca04101f00f006202c), (307,0xe203000ca04101780b403a019), (356,0x71032813c07c03b01800bc05a00e), (359,0x5040da06501e00e0064014), (383,0x1c4079039015a0a9052024410c085), (387,0x2000e405f02ec15c0a204f82600fc07c038018005c018), (409,0x5540e204b810a06e01f00c005e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9181818024606020091817c8024617ce009185d78024616260091803d80246046a0c508022c1ff4008b003f0022c1af4008b06bf0022c236c008b08010022c18a4008b08030022c186c008b08670022c217c008b0c5d0022c280c008b039d0022c01ec008b037f0022c0024008b08dd0022c06ac008b096f0022c0ef4008b03970022c3164008b00450048c0244023f01d9008fc2f34023f0027008fc0044023f0a0d008fc047c18d101d9835e807660d7e01d9866880766060601d982f982e9a012305e30048c0c0c0bb5004586698011605f205dc8012c1af4004b06bf0012c236c004b06b70012c1ff4004b06410012c2004004b06290012c1ffc004b037d0012c1304004b0b010012c3324004b05350012c1154004b064d0012c186c004b08490012c065c004b08730012c21bc004b07f10012c1fd4004b00250022c0764008b02c30022c0244008b00950022c0114040309f30100c27bc040308cf0100c0eac040301570100c057c040301530100c0574040303cd0100c009c040300110100c16ac04030b710100c16c4040307c50100c16b4040303010100c25c404030201017bc0c540b6d02c3830d80b0e10ce02c3862e80b0e140602c381ce80b0e06fe02c3800480b0e179a02c384b780b0e0b5602c3800880b0e05f205ac80ecc2c0403b3084900ecc1fc403b307f500ecc200403b307fd00ecc18a403b3064100ecc193403b3061b00ecc21bc03b3085f00ecc21cc03b3086700ecc076405870c5d0161c280c0587039d0161c0dfc058700090161c2f340587096f0161c16ac058700270161c0c04058702f90161c2834058705b10161c05ac0b5901d9830d80766100201d98326807660ffa01d98320807660ffe01d9804880766012a01d980228076613e601d984678076602ae01d980a980766004e01d985b8807660f8a01d9833782832004b07fd0012c1904004b08010012c1934004b06290012c186c004b085f0012c21cc004b08670012c200c004b07ff0012c0e5c004b00a70012c06ac004b039d0012c0a6c004b0c5d0012c27e4004b0be70012c0254004b0bcd0012c1e74004b06170012c009415ad0083835b8020e0c82008383148020e0d7a0083835f8020e0552008380ec8020e010602c381c080b0e049202c3816180bde098202f7866480bde0a6a02f7822a80bde0ad202f782d680bde0c3602f780cb80bde036a02f7843380bde10d202f784fe80bde00aa02f7845f80bde179a02f780228280a058702a90161c2c64058707e90161c1adc058706410161c18a4058702c3017bc0bdc061704970185c2be4061705430185c186c0617004f0185c06d40617086904fe40bde017602f7815480bde163202f783f480bde0d6e02f7832080bde0c5202f7833e80bde007e02f780cb80bde05ee030b869380c2e07d2030b82bc80c2e095a030b842780c2e0aee030b830d80c2e1086030b83ee80c2e104a030b85e680c2e004e030b802b80c2e022e0c688161c02ec05870b190161c190405870b9f0161c11040587042d0161c2ed405870197069340766055201d9858c807660d6e01d98320807660c5201d9835f8076606fe01d981218076603b202c3816180c2e0616035f85cf80d7e0882035f821680d7e176a035f80cb8349a061702a90185c1adc061706410185c18a4061702f70185c125c061705410185c186c061701950185c057c061708630185c21cc061709f30185c025c143502f7815480bde0d6e02f7832080bde0c5202f7801f80bde032e02f7850180bde1a4e02f7843380bde0c3604ac8161c1adc058706410161c1304058705350161c1154058705ab0161c186c058701970161c057c058708630161c21cc058709f30161c025c143501d9831480766017601d9804880766098201d9829a8076608aa01d982d5807660c3601d9843381f42010706410041c18a4010706bd0041c020c03b300bb00ec4017e0ffa005f83208017e0ffe005f81018017e1006005f855f8017e1002005f83148017e0d7a005f835f8017e0722005f83798017e0dea005f83678017e0d92005f802f80b0e010602c3805d80766055201d9835e807660c5201d9832080766010601d9858c807660d7e01d980ec80b0e173e02c3822080b0e085a02c385da80b0e032e0d268154c19340553064b0256407660d7a01d98314807660c8201d98041807660d6e01d9815480766032e01d88154c2c64055307e90154c18a4055306bf0154c3334055304970154c2be40553061b0154c013c0553086b0154c21a40553085f0154c2244055305490154c0aa40587096f0161c0e7405870be90161c2344117d02a9858c80aa60fd202a9842680aa6092e02a9835e80aa60d7e02a9818280aa605fa02a982a380aa60a8602a985e780aa600260b9080ecc18a403b3003f00ecc349c03b304ad00ecc186c03b3086700ecc317403b30a0300ecc0e7403b3007b00ecc002403b3096f00ecc15f403b3030302ba4020e0d6e008382608020e1602008386648020e0a6a0083822a8020e0ad2008383268020e0c36008384248020e032e008384338020e10d2008384388020e0fe2008383fa8020e00e2008381ce8020e12de008380ec8020e01060be680ecc0ea403b3030500ecc0c0c03b302fd00ecc16c403b305ab00ecc16b403b3015b00ecc002403b300e7050c401c613f2007185f482f3200bf06b7002fc1ffc00bf0803002fc0b1400bf0801002fc1ff400bf0629002fc23ac00bf0649002fc01c400bf005f00ecc0764055301e30154c10fc05530d1302554078e0d6e01e383208078e076a01e380f180aa6085202a9822580aa6089a02a9801f80aa6032e02a9869880aa618ba02a981e680aa6044e02a9811c80aa6045e02a985e280aa6089202a9822880aa60f8e02a9818d80aa606ae095e80f1c1adc03c7064100f1c0ed403c70d1300f1c12dc03c704b900f1c124c03c7003f00f1c065c03c70d3100f1c317403c70d1100f1c0f3403c7022700f1c08bc03c70bc500f1c12d403c704bd00f1c1f1c03c7031b00f1c0d5c12bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x91826b8024609ba009183f8802460fea0091808f8024611ba0091819c8024617ce0091803d8024619e200918036823d2008b01970022c1ff4008b003f0022c2004008b00bb0022c1af4008b06bf0022c236c008b06b70022c1904008b06290022c200c008b00450048c2eec012304d70048c1fc4012307f50048c047c012308dd0048c06ac012303bd0048c0e5c012301d90048c25bc012300910100c2c5c040300090100c280c040308670100c2a34040303870100c238c134d01d981bf80766048601d9850180766162e01d9803680766151a01d985598076601ce01d9803d8076609aa01d9866981362023f039d008fc0a6c023f0cf1008fc2f9c023f006d008fc06e417b1009183fa802460752) (ReplayFast.packedGroup 2 0x1d9835e807660d7e01d980af8076602ba01d982a0807660a8e01d9811e807660602096e8048c1904012309d70048c2754012300950048c0efc012301c30048c27bc012307fb0048c0f340123035104c5401160ffa004584008011601760045835e801160d7e0045846d801161006004580cb80116008a00918326802460c9e00918051802461776))))
def a6 : List (Nat × Nat) := [(18,0xe2030015c0ad0540280138098048821810a079032810005c024), (34,0x3880ce06002b41480a004e024410c08503c819408002f014809003200e), (47,0xe203381800ae052828013e09104281e40ca00e), (56,0x2aa04b025006801d80e006002d014809003a019), (65,0x19c0c005b82b81580a8050027013009104281e40ca04001d80dc04800e), (72,0x76b0bc04b81f40e705f02dc0f2074034013c07c03701800bc05400e), (143,0x35882c415a091034013c07c03701780a404800e), (236,0xc005802a0140091046022810a07902c8100050019), (241,0xc005f02ec1580a8051027c13809803c81c00ca04101f00f006e03201800bc058024), (340,0x1800ac04e010007a03b)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12782bb8049e02760127808f8049e141a01278093827b2023f057f008fc1ffc023f0803008fc0b14023f0907008fc0ebc023f0171008fc2724023f0583008fc1dfc023f0719008fc2fec023f0999008fc1c0c023f07390399401ee0ffa007b8400801ee0176007b81ce801ee053e007b8199801ee03720be68014c186c005308010014c200c00530abf0014c0aa4005302410014c1ffc005307070014c1adc005307fd0014c1904005302c50014c18a4005306bf0014c0ed4005300690014c019c005301cb0014c07b40053086b0014c189c005306890014c1a3c00530b0f0014c15fc005307e70014c2124005307f10014c1fd4005308e70014c2de4005300470014c15ec00530029003dc27cc00f709f1003dc0f1400f701db003dc0f3400f707fb003dc0c6c00f7095d003dc258400f7035b003dc1f1c00f709b3003dc1d9c00f7076b04d1400a6161e002983f3800a61092002983f8800a60fea002982bf800a60c3600298120800a61002002983ff800a60d7e002981d5800a602ae002980af800a602a6002985b8800a60aea00298014801ee14ca007b8180801ee0eb6007b803d8047e141a011f81c08047e12de011f81ce8047e053e011f85f38047e0372011f85128047e13c2011f81e68047e045a011f809d8047e12e2011f82c18047e062a0576803dc0ebc00f70165003dc059c00f70577003dc160c00f70249003dc0b8400f7032f04ce4006e0176001b830d8006e0c82001b804b8006e0526001b800d801ee13e6007b8013801ee00ae007b8511801ee02ae007b83e2801ee0cde0b708023c1ff4008f06410023c1ffc008f00370023c0574008f0adb0023c025c13e500458120801160ffe004583838011604060045840180116157e004581628011617e200458400801160ffa0045835e801160d7e0045838a8011611b6004585e1801161772004586858011605fe004585358011614d2004581cb801160562004581a2801160b660045826d801160bd20045823880116072600458152801160be6004583e9801160176004583c8801160372004581808011605f2004581d88011613ca004582f7801160bca004580c080116046a0045801b828c2004b0b190012c1fa4004b003d0012c1adc004b02570012c03e4004b07ff0012c080c004b08030012c2afc004b02c50012c1afc004b03b50012c0944004b024f0012c0954004b02530012c0e0c004b00250022c18c4008b06350022c189c008b06890022c1a3c008b06930022c1894008b05450022c3334008b04970022c2c34008b042d0022c2be4008b05350022c1f9c008b08490022c1fc4008b07f50022c239c008b0b790022c0114008f0047003dc0e7400f70263003dc0a6c00f70083003dc2f9c00f701cb003dc06e400f70a25003dc08b400f709e1003dc0f3400f70225003dc08d400f7054d003dc04ec00f707fb003dc151c00f70543003dc0c6c00f7031504d84011e161a004783f38011e1092004783f88011e0fea004784738011e16f20047835e8011e0d7e0047846d8011e0ffe004781018011e085a004784018011e157e0047824b8011e0d6e004783fe8011e0c82004781628011e1002004780d58011e03b2004781218011e0566004784f98011e13e2004780338011e078a0047804b8011e03b6004781e68011e15b6004783fd8011e006e004784ae8011e063605468022c2c34008b07e70022c2124008b07f10022c1fd4008b07fd0022c2004008b00bb0022c1af4008b06bf0022c236c008b0ccd0022c200c008b07ff0022c07b4008b00830022c06ac008b02b30022c011c008b039700224011e0d7e004786668011e0ffe004783fe8011e06fa00478023801ee0126007b803d8233a010707fd0041c2004010700bb0041c0e740107029b0041c0ccc010701b905f3401ee03ea007b80f2801ee161a007b83f3801ee1092007b83f8801ee0c82007b80ec801ee1436007b856d801ee06fe007b801b801ee12de007b82a3801ee0752007b817d801ee1626007b8008801ee022e07968022c083c008b01ed0022c2c34008b07e70022c2124008b07f10022c1fd4008b08e70022c2de4008b06bd0022c1afc008b08db0022c152c008b09d70022c2794008b039d0022c0efc008b01b90022c070c008b08dd0022c06ac008b05490022c1fec008b028d0022c0a8c008b03390022c1d6c008b0b130022c1fe4008b03510022c05c4008b098b0022c0f3411310025858c8009600be0025835b800960ffa00258320800960ffe002581018009610060025855f80096058a00258400800960c520025835e800960d7e002580418009611b60025801280116017600458022801ee173e007b820e801ee08da007b8216801ee0fc6007b85da801ee0c9a007b80cb801ee0fce007b8424801ee0fe2007b83fa801ee023e007b846e801ee0356007b81de801ee072e007b8159801ee029e007b803d8055603d20155854a8055610e6015585018055611c6015581c38055606fe09a680a7c2004029f07fd00a7c18a4029f006d00a7c21ac029f0a9100a7c280c029f038700a7c238c029f037f04d3401ee11ce007b85bc801ee0176007b847a801ee13ca007b8100801ee00f6014f80e18053e0756014f82378053e051e014f819c8053e02c2014f80aa8053e029e02c383fc80b0e188e0b708022c1ff4008b08010022c02ec008b06b70022c1904008b06290022c200c008b07ff0022c1afc008b00450161c151405870ccd0161c125c05870b0d0161c19340587061b0161c1f9c058708730161c21ac058708490161c1fc4058707f50161c090c0587039d0161c0a6c058703330161c06e417cd024385868090e0fce024384248090e0fe2024383fa8090e11ce024385bc8090e01760243835e8090e0d7e0243846d8090e0d6e024380d58090e072e024381598090e03b2024381008090e0322024380ca8090e0a92024382a08090e06060243811e825ba040306410100c27cc040309f10100c0f14040300950100c076c040303cd0100c2794040307fb0100c0efc1315) (ReplayFast.packedGroup 4 0x1184008004610060011855f80046055200118120800460ffe00118383800461632001183f4800460d6e001185f8800460ffa0011835e800460d7e0011833e80046076a00118313800460d1e001183498004607d20011858780046109e001183f380046108600118424800460fba001183f880046104a001183fa8004600f6001184d08004614ce00118093800460af6001180ae800460022014f82bb8053e0492014f85eb8053e12de014f817c8255a002300370008c186c0023037d0008c1af40023016b0008c04e4002302e50008c0044029f0bdf00a7c2fbc029f0adb00a7c2ffc029f017f03cf4049e0ffe012783838049e04820127835e8049e07d2012784128049e161e012783f38049e1092012783f88049e0fea0127803d8049e12b6012781c98049e14ce012784d08049e0c36012783fe8049e0c82012784008049e0d7e012780938053e064e014f81828053e17ae014f82ba8053e12de014f82bb8053e02be014f809b8053e0702014f809d8053e004e014f802b8053e022e014f855181e5a0277037d009dc1af4027708bf009dc2f7c027700ff009dc000c02770a85050d4049e161e012783f38049e1092012783f88049e0fea012783fe8049e10020127805d8049e10060127855f8049e0552012785f88049e0d7a012785f38049e12ae012780dc8049e0602012784f28049e12de012784588049e072e012780538049e0702012783668049e0492))
def a7 : List (Nat × Nat) := [(8,0x1c409703381800ac054829014009f048821810a079032813c08002f012807403200e), (13,0xd625d00bc04e82380b7051026012407903a01a007803b01b80bc04402000e806402e004), (18,0xe2030015009f048823c0ca040), (20,0x71025e0ce06002b81580a9052028013e09104281e40ca04f02000bc03a019), (34,0xe2039019c0c005702b41520a4050027c12208604281e408000e), (35,0x1c40bc04600f2074034018403a019), (61,0x1ac4aa81c409702c4152091042813c05e00e), (65,0x1ac4aa81c409702c415a091042813c05e00e), (143,0x7101cc0e106803381920c406002e01580aa052028013e094049022010c05d026810005801d), (157,0x57e2aa02140b004f02480e006e02600c805001c00a), (256,0x1dac2f012e07d02f816e07903a01a00b003e01b80bc05400e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ff0012c080c004b08030012c2afc004b06bd0012c1afc004b00230012c2f9c004b07070012c0904004b029f0012c2f5c004b095b0012c2bd4004b03930012c2484004b006f00944004607060011812b8004604a60011812a8004601f20011801e8004600be0011835b800460ffa00118320800460ffe001181018004610060011855f80046100200118314800460cfa001181da8004604a20011801280046008a001181548004600220037826b800de0b5e003782bc800de08da00378313800de009e0037830d800de10c600378435800de10d20037842f800de1122003780b0800de0bc200378009800de036a09fc8008c0e0c002302570008c094c002302550008c0944002303b50008c03e40023003d0008c017c002300250008c0114002302410008c1ffc002307070008c2c64002307e90008c1f94002306b70008c080c002308030008c2afc002302c50008c2004002307fd0008c1af4002306bf0008c0044006f04db001bc2eec006f04ad001bc1304006f0ca1001bc1fc4006f0627001bc013c006f00bb001bc1fd4006f08e7001bc2de4006f00370052c2684014b095b0052c0ee4014b03930052c227c014b00770052c1364014b0bd70052c0c9c014b04d50052c2c5c014b01b50052c039c014b0a910052c2a54014b09e50052c070c014b07fb0052c057c014b035b0100401de00ee02c8801bc0e74006f029f001bc0b2417cd001184008004601f20011840180046157e001181c18004604ae001181298004604aa0011812880046076a0011801e8004600be0011801280046008a00118154800460ffe00118383800460d6e001183fe800460c8200118101800460d7e00118008800de173e00378220800de08aa003783f1800de009e0037805d800de0fce00378424800de0fe2003783fa800de006e00a580528045e073a0117814f8045e05920be68052c0904014b07ff0052c1c1c014b02030052c2fc4014b06bd0052c1afc014b03b50052c2684014b0a670052c25bc014b03b90052c0294022f046b008bc2f5c022f02f904ab402960c4e00a58400802960ffa00a5831480296002600a580da8029613fa00a585478029610d200a5847180296070e09a6801bc013c006f0627001bc0904006f0383001bc0e04006f025b001bc0924006f09a1001bc256c006f046b001bc0ee4006f0393001bc06d4006f09fd001bc01bc006f0a8f001bc04a4006f00e7001bc01dc006f0469001bc0c9c08dd001184008004601f20011840180046157e001181c18004604ae001181298004604aa0011812880046076a0011801e8004600be0011801280046008a00118154800460482001183ff800460e0e0011835b800460ffa00118320800460c52001181be800460d7a0011830d8004600220037864e800de1602003782b4800de0fba00378424800de0c4e003783f8800de10c600378436800de10d20037842f800de0fea0037801b802960b6200a5808b80296070200a5812d80296049200a584d08029612b600a582d680296077200a581c980296036a00a585f68029613fa00a580528047e014e011f802a8047e141a011f85ef8047e02ca011f804e8047e03be0b70808bc2c04022f0849008bc1fc4022f07f5008bc2004022f07fd008bc18a4022f0641008bc1adc022f0627008bc21a4022f0865008bc0904022f07ff008bc1c1c022f0bf1008bc200c022f03b5008bc00a4022f039d008bc0a7c022f0be7008bc0644022f01ad008bc2894022f0c59008bc27d4022f03cd008bc0894022f022d008bc238c022f0013008bc16e4022f05b7008bc269c022f05ad008bc0d5c022f0315008bc1c041369002984d0800a614ce002980a7825ba0023061b0008c2004002300f90008c200c00230abf0008c0e0c002302570008c094c002302550008c0944002303b50008c00f40023005f0008c0094002300450008c0aa4002302410008c1adc002307fd0008c1904002306290008c19f4002300290008c0044022f0863008bc21cc022f0869008bc217c022f0117008fc013c023f0891008fc047c02ab016100aac055402cf001300b3c06d413f90161840080586009e016183fe80586017601618120805860d7a0161835f8058617ae016185f3805860be6016185d3805860fea016183f8805861092016183f3805860fc601618421805860fba0161801b805860bda0161809380586073a016185f48058611a208be801bc2004006f07fd001bc0df4006f06bd001bc00dc02c3015d00b0c2fac02c30bdf056d405560ffe0155838380556160e015583f7805560bc60155841480556053e015584d08055612de015581dc80556060a0155802382eba023f0801008fc1ff4023f0629008fc1904023f061b008fc1adc023f0869008fc2244023f004f008fc21cc023f0863008fc02ec023f0241008fc1ffc023f0707008fc2c1c023f07ef008fc0e0c023f0381008fc096c023f025d008fc0924023f09fd008fc256c023f03bd008fc06d4023f01b3008fc1a0c023f0393008fc178c023f0829008fc179c023f0047008fc2794023f0baf008fc0efc023f037104b44045e0ffa011783208045e1002011784018045e157e011781548045e0c36011783148045e10be011784398045e10da011784318045e0176011781208045e0ffe011783838045e1632011783f48045e058a011785f88045e06fa0117835e8045e0d7e011781f48045e161e011782bf8045e109e011783f38045e1086011784248045e0fba011783f88045e104a011783fa8045e11ce0117803d8045e16f2011784d08045e12b6011785338045e0772011781c98045e054e011781528045e113e011780238045e0af6011780938045e0aee011780a78045e12de011784588045e0702011783668045e022e011f85ef8047e013a011f80ed8047e0ff6011f818d8047e06b6011f84c68047e0f22011f849f8047e1226011f81c68047e023e0a0c808bc2004022f07fd008bc18a4022f0027008bc015c022f011706344053e0602014f81828255a024f02490093c0bec12dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3830048c094c012300f90048c1afc012308030048c2afc012302570048c1ffc012302030048c00f4012306270048c0044012300730048c00dc012300230048c20040123004f0048c1924012308eb0048c09540123005f0048c1adc012307fd0048c1904012302c50048c18a401230bf10048c19ec012303b50048c099c01230b9f0048c1f8c012307e70048c1fac012307ef0048c0094012300450048c0ef4012301b50048c06cc012306830048c0244014b00e10052c01bc014b086b0052c034c014b002b04fd402460d7e009185cf802460fc6009183f3802460fd6009183f7802460fe60091844580246173200918120802460e0e009180278024606fa0091835e802460706009185be8024613aa00918468802460726009180e18024612b6009184d18024604c60091812d80246053e0091823e80246173a009182418024609020091823c802461046009184678024606ae009180138024617d200918007802461542009180f580246074a0091804880296133e00a581708255a008b02410022c1ffc008b07070022c2004008b004f0022c189c008b07fd0022c18a4008b09ff0022c01bc008b08690022c2df4008b03870022c0e4c008b095b0022c268c008b025b0022c0ee4008b09a70022c238c151d00378039800de073200378400800de0c9200378475800de0ffe003783fe800de046e003780d6831da004b08390012c2004004b004f0012c01cc004b06270012c1924004b08eb0012c017c004b) (ReplayFast.packedGroup 0 0x123))))
def a8 : List (Nat × Nat) := [(8,0x71018009f048823c0ca040), (18,0x6870e203381800ae050027c12208503c81c00ca04e02080bc05a00e), (20,0x3e01c80e105c02c01520a40500244118088), (27,0x1c405701e40e206502080bc05a00e), (34,0xe202a414809104782140e806c032813c07c03c01c00c005e02d), (59,0x38819409e03e01d80bc05a00e), (72,0x1c4060027c12208f03280bc05a01d), (147,0x38419a0b00500244110085), (167,0x3e01d20e607203841a2091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b83fa8006e0756001b800d832d202cf080100b3c192402cf08eb00b3c344402cf080300b3c1ffc02cf06bd00b3c1afc02cf08db00b3c0a6c02cf0cd300b3c2efc02cf08dd00b3c06ac02cf033900b3c0e5c02cf02b300b3c059c02db049d00b6c128c02db049f00b6c024402db075b00b6c12a402db07c700b6c0d4402db036904c54059e1002016783248059e11d6016783fe8059e0c82016783ff8059e0d7a0167835f8059e006a016780698059e12060167806d8059e01c2016780f88059e012a016784f78059e045e016786d18059e02da055680b2c1adc02cb064100b2c2afc02cb06bd00b2c1afc02cb016500b3c189402cf042900b3c105c02cf08db00b3c0a6c02cf0cd300b3c237402cf042f00b3c0ce402cf043b00b3c05c402cf022f00b3c034402cf0209044c405960d6e0165832080596157e0165835e805960d7e016580f18059611b60165814d8059619a60165846e8059603560165819c80596072e016580b080596082e01658217805960876016580b880596045e01658068805960412089880b0c065c0149011f81c18047e04ae011f81298047e04aa011f81288047e01f2011f801e8047e0022011f80128047e008a011f84008047e0c92011f84758047e00be011f835b8047e0ffa011f83208047e0ffe011f81018047e0c52011f84018047e0d7a011f835f8047e17ce011f83fa8047e0fe2011f83f68047e023e016185cf80586086a0161822580586176a0161831280586032e0161862e8058619e2016180528058611b6016181c380586151a016181cb8058611c6016180d58058604be09a6808fc2f9c023f07f5008fc1fc4023f07ed008fc1fa4023f067b008fc09f4023f0801008fc0044023f0649008fc23ac023f003d008fc1adc023f07fd008fc1904023f00f9008fc200c023f0abf008fc1ffc023f037d008fc1af4023f0255008fc094c023f0257008fc0e0c023f011f00b0c18d402c3068900b0c189402c30d1100b0c2c3402c304a100b0c156402c30cc500b0c0f9402c3055d00b0c1f9c02c3003500b0c024402c307dd00b0c1fac02c300d300b0c159402c3082500b0c1fbc02c300db00b0c036402c300e100b0c039402c301f100b0c1fcc02c3016d00b0c154c02c302fb00b0c055402c30ab300b0c234402c3009500b0c233c02c309f300b0c009c02c30a2300b0c2ce402c3066f03e240556006a01558400805560c9201558401805560ffa015581be805560d7a0155802b80556014e015585ef80556138a0155865a80556075e015581d582cea023f0be7008fc1fd4023f07f1008fc1fb4023f0383008fc095c023f0253008fc0954023f0251008fc03e4023f003d008fc0044023f0025008fc0114023f0801008fc1924023f08eb008fc017c023f06b7008fc1ff4023f0641008fc1ffc023f0203008fc200c023f0abf008fc0b14023f0629008fc1af4023f06bf008fc078c023f0d13008fc236c023f0c87008fc1284023f0bb5008fc065c023f0c5d008fc33c4023f00a5008fc0e1c023f0a8d008fc0e5c023f08e3008fc06ac023f025f04d3401161002004583248011611d60045802f801160d6e004583ff8011604060045840180116157e00458162801160ffa00458314801160d7a0045835f801160cfa0045833b80116076a004581de801160d1e0045834180116008a011f80f18047e0e2a011f846d8047e1292011f84a58047e072e011f814d8047e014a011f821a8047e1a2604a08052c33c4014b006d047a4011611d6004583ff80116040600458400801160ffa00458314801160d7a0045835f80116008a00a5868980296022e00a585eb80292022f044b008bc11f405fd00a5835f802960ffe00a5810180296173e00a58120802960e0e00a581ca80296100600a58162802960ffa00a5811f80296053e00a583f48029612b600a583f680296054e00a583f8802960fea00a5858a80296162600a584648029617aa00a5817f80296113e00a582288029606b200a580488029608a600a583e38029606c2098a8048c2004012306490048c23ac012307fd0048c1904012308030048c1ffc012303cb0048c070c012302270048c248c01a100458120801160ffe0045838380116072a004581de801161002004583248011611d6004581018011610060045855f801160ffa0045835e801160d7e0045864380116006e0045811f80116053e004585eb801160fd2004584ad801160fda004583f8801160fea004585898011611920045847380116178e004585ea8011605fe0045844f8011616f20045825e80116163a0045820c80116108a0045868880116106e0045825a80116104a004581828011606e20045847980116077e0045819e801160666004583fd8011603da00458113830c2006f04b7001bc13ac05fd00258400800960022002583248009611d6002581c18009604ae002581298009604aa0025807c80096007a0025802f800960d6e002583fe800960c82002583ff8009604060025840180096157e0025835f80096076a002583138009600e60025802780096006e00258011800960e0e0025812080096012200258643800960fc6002583f3800960fd6002583f7800960fe6002580128011611160045802280296173200a581de80296036a00a580d9802960d0600a580528045e023e011786888045e16fa011784ea8045e0726011780e18045e12b60117814f8045e194e011782778045e09c6011782748045e06c60116808fc0904023f07ff008fc1c1c023f0801008fc1924023f08eb008fc1ff4023f0641008fc200c023f0abf008fc2fc4023f00e1008fc01bc023f08a1008fc27ec023f03cd008fc089c023f0239008fc0e04023f0117008fc138c023f04e1008fc0a7c00510117835f8045e157e011786438045e0fc6011783f38045e0fd6011783f78045e0fe6011784458045e17320117835e8045e17ae011786538045e09de011782748045e06ae0117818a824ea014b07ff0052c080c014b08030052c2afc014b06bd0052c1afc014b04210052c2f5c083d) (ReplayFast.packedGroup 3 0x5f000dc1adc003707ff000dc080c00370803000dc2afc003702c5000dc1ff400370629000dc1af4003706bf000dc0ed40037024f000dc047c00370165000dc006c01cb01e30072c344c01cb08db0072c0a6c01cb01ab0072c0e5c01cb01610072c059c01cb01950072c126401cb023d0072c0c0c12dd001b84008006e0c92001b84758006e0d6e001b83fe8006e0c82001b84018006e157e001b83ff8006e058a001b81be8006e0d7a001b835f8006e0cfa001b81da8006e0d12001b83128006e1a22001b80b38006e15f2001b857d8006e0a56001b82498006e0a5a001b83f48006e0122001b801a8006e0fda001b82998006e01a6001b83f88006e166e001b806d8006e01b2001b80728006e03e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21835f800861a260021864380086047e002183f4800860fda002183f880086162e0021858a8008616260021807380086026e002180af8008618b20021854080086152e0021850c80086004200d2800dc0e0c00370257000dc094c00370255000dc0944003700f9000dc00f400370011000dc009400370045000dc200400370649000dc23ac0037) (ReplayFast.packedGroup 1 0x861002002183248008611d60021835b800860ffa002183208008610060021855f800860c52))))
def a9 : List (Nat × Nat) := [(13,0x3880c0054027c12208f038019406002f), (16,0x3880f106703301900c0052028013e09104302140f206c034019408203001600a0048019), (18,0xe2030013e091047819405e02d), (27,0xe203c01c80a9052027012208604281c005801c), (34,0x3880ce06002b814009f048821810a07903801b40ca04101800bc05800e), (72,0x3880c005701fc0f204f02080c005e00e), (82,0x6801f00dc06002f01500a404800e), (139,0xe203c01c80a9052026012208604281c0058018), (170,0x15f838811c08c03fc1c20d0050021408202f0158074032014), (176,0xf206501f00dc06002f01500a404800e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11381e68044e044e0113811c8044e045e011386848044e0ace011382af8044e0f8e0113818d8257a008f07ff0023c200c008f02c50023c1afc008f03b50023c1fd4008f0b150023c2324008f08e70023c2de4008f00470089c0f34022702270089c08e40227022f0089c1fec02270baf0089c1fe4022707c70089c0d5c0227031b04af4011e0fea004784008011e0c92004784758011e0d6e004783fe8011e0c82004784018011e157e004783148011e076a0047804b8011e09260047830d8011e006a004780678011e01b2004780f88011e17ea00478023800b2012f07f5004bc239c012f0b79004bc2324012f0801004bc1924012f08eb004bc1ffc012f0803004bc0b14012f07fd004bc1af4012f06bf004bc1c54012f08db004bc06ac012f0cd3004bc2efc012f094b004bc0acc012f0b13004bc1d6c012f0339004bc1fe4012f08bd004bc1fec012f07c7004bc0d44012f098d004bc0ec4012f031b004bc2ebc012f0139004bc05a418c1002b803c800ae073a002b8400800ae0c92002b835b800ae0ffa002b8320800ae0ffe002b8101800ae1006002b855f800ae058a002b835e800ae0d7e002b81da800ae00560097838a8025e11b6009780d58025e1296009781468025e0566009781de8025e0226009783f68025e0fe2009783fa8025e162a009784648025e17ce0097804b8045e05fe011783ad8045e0546011781178045e085e0117820b8045e02e20117845e8045e11320117821e8045e0412011783e38045e06a2011783da8045e131a0117801c8045e06360bae8089c1afc022707ff0089c080c02270b9f0089c1fa4022702710089c045c1099009784648025e17ce0097817f8025e0672043a8015c1afc005707ff0015c080c00570b9f0015c0e74005708010015c1924005708eb0015c1adc005707fd0015c1904005708030015c2afc005702c50015c18a400570bf10015c1af4005703b50015c2bec0057044b0015c10640057044d0015c111c005707070015c0904005709a10015c256c00570a670015c09c400570bd70015c1d6c005703b90015c0c9c005702a70015c1fb4005704450015c110c005707f10015c04dc005700e70015c1fd4005700970015c00ac022700210089c00b4022703cd0089c089c022704530089c1f1c0227035b04c5400b60c82002d8067800b603e201668015c1874005706350015c11340057044b0015c1adc005700c70015c00e40057002b0016c00b4022704490089c059c022701f50089c2a5402270a130089c0ef4022701b10089c044c023f0451008fc2cac023f0371008fc0d64023f07cb049d4025e0896009781ce8025e1342009781938025e0886009780738025e07720097835b8025e0c82009781da8025e023e009780638025e0072009782248025e00520097804b805ae0702016b80b3805ae03ea016b8439805ae0d1e09ec80b3c190402cf09f100b3c30c402cf03ab01474047e1342011f81938047e0886011f80738047e0772011f835b8047e076a011f80108047e0892011f80148047e0702011f804b8047e05ca011f84e18047e0d1e085e804bc0ebc012f0171004bc1144012f032b004bc0dc4012f0359049d400860472002180b58008602b2002185028008603f209f0800dc009400370011000dc23ac00370383000dc095c00370253000dc0954003700f9000dc00f40037005f000dc1adc003707ff000dc080c00370803000dc2afc003702c5000dc1ff4003706bd000dc1afc0037067d000dc0ed400370251000dc006c004307070010c090400430021004bc18d4012f0689004bc025c023f029f008fc2f5c023f09a1008fc256c023f0a67008fc0c9c023f0393008fc0a9c023f0165008fc2c74023f011f00b3c328402cf044500b3c113402cf044700b3c110c02cf013700b3c1d6c02cf009100b3c114c02cf07c700b3c0d6c02cf098d00b3c262c02cf03b100b3c0c6c02cf03cd00b3c112402cf003900b3c05ac146d0165835e805960d7e0165838a8059611b6016585e180596068a0a68808fc2004023f0649008fc23ac023f0d11008fc1ff4023f0641008fc1ffc023f0803008fc0b14023f011f00b2c055402cb003500b2c12cc02cb009100b2c12fc02cb04b500b2c0c6c02cb04b900b2c1f1c02cb036904b0405561002015583248055611d6015583fe805560c82015580698055601b2015580f880112023f0649008fc12bc023f0585008fc00d4023f00d3008fc240c023f00db008fc029c1555009781208025e1002009783248025e11d6009783fe8025e0c82009783ff8025e0406009784018025e157e009781628025e0d7a0097835f8025e17ce0097801b8025e022e009783fa8025e006a009786888025e0fe2009780698025e0fda0097806d8025e01b2009780708025e03e2009783f48025e008a0097804b8047e14ca011f80728047e109e011f82c88047e0b3a011f81f58047e0b2e011f84218047e0122011f83ad8047e0602011f83ee8047e0b42011f81ad8047e104a011f80aa8047e0636011f81998047e1206011f81df8047e012a011f84af8047e079a09ee8072c090401cb07ff0072c1c1c01cb0bf10072c1af401cb06bf0072c236c01cb02970072c0bfc01cb002903064025e0b0e009783ea80bfa008b07fd0022c1904008b07ff0022c057c008b0a2d0022c025c13e5002180228008611d60021802f800860d6e002183ff8008604060021840180086157e00218400800860ffa0021831480086076a0021801080396006e00e586898045a004302410010c1ffc004307070010c0e54004308eb0010c017c004306b70010c1ff4004306410010c080c004308030010c0b14004308010010c1af4004306bf0010c0ed40043029f0010c2f5c004309a10010c256c004303b90010c0c9c004302a70010c008401cb0b9f0072c08fc01cb07e90072c1fb401cb07f10072c2c5c01cb07f50072c2c5401cb0b130072c039c01cb08c90072c024401cb0a810072c0bfc01cb089f0072c114c01cb08a10072c0d6c01cb033d0072c0f341315) (ReplayFast.packedGroup 3 0xb79004ec0274027301db009cc1fec0273035b008fc1f1c023f036904c54045e1002011783248045e11d6011786888045e0ffa011783208045e0c360117801a8045e005a011780678045e0fea0117806c8045e03e20117802282052008f039d0023c2004008f06490023c23ac008f06b70023c1ff4008f06410023c200c008f0abf0023c1ffc008f02c50023c18a4008f06bd0023c1afc008f03b50023c2c34008f07e70023c1fac008f0047008bc1fc4022f07ed008bc1fa4022f0271008bc2be4022f0bbd008bc1c54022f08db008bc06ac022f061b008bc00d4022f094b008bc0acc022f0339008bc044c022f00cf008bc0364022f01f1008bc2fd4022f0045008bc2054022f023d008bc0c0c12dd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bf000fc1af4003f0bd7000fc01e4003f0641000fc2afc003f02c5000fc18a4003f03b5000fc045c003f0c87000fc12c4003f04af000fc12cc003f04b5000fc09c4003f00e7000fc057c003f0137000fc12e4003f07ed000fc27c4003f089f000fc1fc4003f01f1000fc07bc003f01f3000fc1fd4003f07b5000fc2864003f08e7000fc007c013b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x165000fc2c3c003f07e7000fc1fac003f06b7000fc2004003f0649000fc23ac003f002b000fc0ee4003f0d11000fc1ff4003f095b000fc0a9c003f0393000fc0c9c003f) (ReplayFast.packedGroup 0 0x3f0803000fc0e74003f07ff000fc1c1c003f0241000fc2684003f))))))
def a10 : List (Nat × Nat) := [(13,0x1c4060027c12208f038019406002f), (15,0xe203c419c0c005702a41480a004f824410c08504001e40e006502080c405e02c), (16,0x1e40e8068030814009a04902080e004001d), (21,0x3880ce06002b81480a004f824410c08503c81c00ca04101880bc058018), (22,0x1ac418009f04882000f207403801a00c004101f00f006e020), (34,0x38817808c01e40e80680248080032014), (35,0x1c407883381800ae054029014009f048822810c08503c81c00ca04101880b0050019), (75,0x6890e203c41c80c005802b414809f048821810a08003c813c082019), (114,0xe203c01c80ad054829014009104302140e0060), (137,0x3f01f40f107202f815c0a8051027c10207902080c4058028), (139,0xcba1c4064030013e09104001e40e8070034010403a019), (143,0xff07d03d81e40f1072038417c0a2), (170,0x71018007903a01a00920410180080032014), (178,0x1e20e905d82b41520a004f824410c085), (179,0x1ac42f009f04882000f207403801a00c0037)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8162800ae1002002b835e800ae0d7e002b846d800ae0356002b846e800ae0566002b819c800ae0ba6002b8655800ae0b96002b83e3800ae0636095e8012c200c004b07ff0012c1af4004b03b50012c189c004b06250012c2c3c004b0b0d0012c1c1c004b0d0b0012c059401c9002383ff8008e1006002381628008e1192002384738008e17ce002385d78008e16f2002383fd8008e0ff2002383e38008e0636002381ab8257a0027005f0009c1ffc002702030009c200c002702c50009c1afc002703b50009c116c002700130011c0f34004702370011c089c004702390011c08bc060d0013835f8004e0ffe001381018004e173e0013858d8004e1002001383248004e11d6001383fe8004e0c82001380128004e109e001380098008e0322002380d68008e010a002385128008e039e00d08009c189c002707ff0009c080c002708030009c2afc0027041b0009c2004002706490009c23ac002707fd0009c1904002706bd0009c1afc0027045f0009c00ac002700d10009c008c002700df0009c2f5c002704590009c004c006f01b504fa400ae0ffe002b8101800ae08be002b8313800ae0d7e002b85cf800ae0fc6002b8428800ae0fda002b83f8800ae0fea002b8401800ae157e002b820d800ae1002002b8324800ae11d6002b835b800ae0ffa002b8320800ae0d7a002b81ce800ae0102002b8215800ae0e0e002b8120800ae17ae002b84d0800ae08b2002b81dc800ae064e002b80da800ae08ae002b8073800ae1502002b854a800ae019e002b801c8059a004b06bf0012c2e7c004b07e30012c2144004b07ed0012c1fc4004b07f50012c1184004b08030012c2afc004b041b0012c2c6c004b08010012c1924004b08eb0012c1adc004b07fd0012c1904004b06bd0012c0ed4004b08db0012c0bfc004b084d0012c065c004b001f0012c0e74004b00890012c2374004b045f0012c0ef4004b03390012c0cec004b04650012c1164004b01710012c2264004b02090012c083c004b00cf0012c00e402cd001f84008007e0c92001f84758007e0ffa001f83208007e0ffe001f80688007e01ba001f80f88314a00370801000dc004400370649000dc23ac00370383000dc095c00370253000dc0954003700f9000dc00f40037005f000dc1adc003707fd000dc1904003707ff000dc080c00370803000dc2afc00370629000dc0df4003703b5000dc094400370385000dc00940037001b000fc0644003f0237000fc01f4003f00d1000fc036c003f00dd000fc0384003f01cf000fc07c4003f09ef000fc314c003f0095000fc275c003f0a0b000fc0e5c003f0057000fc029c003f01b9000fc00ac003f001f001bc111c006f0431001bc0a5c0355001f811b8007e0322001f835b8007e1a22001f855b8007a0057049d0015c12cc005704e5017f4007e1a26001f830d8007e006a001f85558007e0d1e001f84e38007e0f36001f843f8007e02960a16800dc009400370801000dc004400370649000dc23ac00370383000dc095c00370253000dc0954003700f9000dc00f40037005f000dc1adc003707fd000dc190400370803000dc2afc003707ff000dc0b1400370629000dc1af4003706bf000dc19ec003703b5000dc09440037024f000dc006c003f039d000fc01e4003f002b000fc007c006f027d001bc0274006f00370077c2b8c01df0b0d0077c128401df07150077c236c01df01ab0077c1f9c01df061b0077c00d401df094b0077c0a3401df02b30077c0ac401df07eb0077c1d6c01df07ef0077c1fcc01df088b0077c031c01df05650077c0d4401df00ef0093c20fc024f0d110093c08e4024f0bf50067403be063600ef84ae803be0f2200ef81e6803be06c600ef81c4803be019e00ef84a7803be01b200ef8093803be06fe09ca8063c2004018f06490063c1adc018f07fd0063c1904018f06290063c089c018f087b0063c07c4018f0bf50618400de0cf60037813e800de100200378324800de11d60037835b800de0ffa00378320800de10060037855f800de0ffe003781da800de0e0e00378120800de1342003784ad800de006e00c7817f8031e077200c781538031e054a00c7844f8031e0c3600c7801a8031e161e00c782c88031e1a2200c783f38031e0b2e00c783f58031e024e00c783f78031e0b1a00c783f98031e018e00ef82d0803be062600ef8113803be186200ef80b7803be02ae00ef807782a1a018f08010063c1924018f08eb0063c1ffc018f08030063c0b14018f035b0063c0c6c018f095d0063c1e44018f03cd0063c0e34018f00cf0063c036c1555009d8400802760c92009d8475802760ffe009d82b0802760b3a009d8383802760482009d84d08027601ca009d81dc83442003f002b000fc01e4003f039d000fc2004003f0649000fc23ac003f06b7000fc1ff4003f0641000fc1ffc003f0203000fc200c003f0abf000fc0b14003f0bf1000fc1af4003f06bf000fc0ed4003f0047000fc1c1c003f0241000fc2684003f095b000fc2f5c003f03b9000fc0c9c003f0165000fc0a9c003f0d11000fc007c013b03cd004ec031c013b0227004ec08bc013b009d009bc186c026f0137009cc1c9c0273072d009cc1664027305a3009cc2614166d013783ff804de0e0e013784ad804de161e013783f3804de0fd6013783f7804de0fe601378445804de17320137809c804de0ffa01378153804de076a0137809b805a60f8e098a809bc19ec026f0b0f009bc1f9c026f07eb009bc1fbc026f07f3009bc222c026f0b99009bc202c026f03b5009bc1ffc026f0707009bc256c026f089f009bc04e4026f09a1009bc0c9c026f0801009bc1ff4026f0629009bc2fc4026f0589009bc1f64026f0595009bc166c026f058f009bc039c026f013700b4c0cac02d3002900b4c24ec02d3038100b4c0ebc02d302e500b4c270c02d3068f042f404e61006013983ff804e60cf6013981da804e60eee0139844f804e61016013981ad804e606b207d8804ec12e4013b04b5004ec12fc013b089f004ec0d6c023d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b83f8800ae0fda002b8428800ae0fc6002b8421800ae177a002b83ee800ae0c36002b8012800ae10c6002b842f800ae1a26002b8015800de0b9a00378653800de1932003782e3800de0636003781ab800de12ba003784af800de06a2003781a9800de0eb6003783e5800de0ede093a8015c0e74005708030015c2afc005706bf0015c1fc4005707ed0015c2144005707e30015c2ef4005700350015c186c00570b010015c1fac005708010015c1ffc005707fd0015c0df4005706bd0015c00ac006f0b0f001bc2fac006f0081001bc2f7c006f0b0d001bc28b4006f0707001bc0904006f09a1001bc0c9c1029002b8580800ae0fd6002b83f7800ae0fe6002b8445800ae1732002b83ff800ae1006) (ReplayFast.packedGroup 2 0x2b8580800ae0fd6002b83f7800ae0fe6002b8445800ae1732002b8400800ae0c92002b8475800ae0d6e002b83fe800ae0c82002b8401800ae157e002b83ff800ae058a002b8314800ae0d7a002b835f800ae0cfa002b81da800ae079a002b811b800ae044e002b811c800ae045e002b8011800ae0fea))))
def a11 : List (Nat × Nat) := [(9,0x71019c0c0057028013e09104302140f206502080b803000e), (13,0x71018009f048823c0ca02f), (15,0xe203001000790328104060029), (17,0xd621c4080039014409f03f01f00e0060), (18,0x2fc07101480a004f824410c08503801940c0025), (21,0x7101800ae052028013e0910430214102079032810405c019), (99,0xe203000fe0790328104040014)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d82e7800f60b8a003d8267800f607ea003d8231800f60ae2003d829f800f610a2003d80c9800f6035a003d831f800f60c4e003d83f1800f6144a003d8421800f6038e003d80e4800f60fba003d8412801c2005700bb0015c00ac007b08a5001ec00dc007b0563001ec01dc0ab500378027800de0c4e0037805d800de0c7a00378694800de11ea00378341800de00de09fe8015c203c00570b790015c239c005707f50015c1fc4005707ed0015c1fa4005705930015c167c00570af90015c064c005701b90015c189400570cf10015c01b417b1001381e68004e1002001383fe8004e0c52001384018004e0ffe001383208004e0d6e00138009800ae0176002b8015800de006e003d8312800f6007e003d80cb800f619e2003d80b0800f61a4e003d868a800f603d2003d8051800f603b6003d84f8800f60036003d85e2800f602ba003d830d800f606da04b4801bc1ff4006f0801001bc02ec006f06b7001bc1904006f0629001bc1ffc006f0037001ec1564007b052f001ec1284007b08a5001ec189c007b004f001ec186c007b0873001ec21ac007b0869001ec2acc007b09ff001ec0254007b068304f7400de0ffa00378400800de01760037835b800de0c8200378314800de0ffe0037835e800de0d7e0037833e800de03220037801b800f60926003d857d800f60a56003d81f1800f60c9a003d830d800f61086003d80dc800f60fba003d8412800f60666003d80e5800f610d6003d834782892006f00bb001bc2294006f01ad063b400ae0176002b8015800de08520037821a800de00ee04308015c02ec005706410015c18940057003f0015c065c00570cf10015c349c0057006d0015c112c005704470015c06e4141500138009800ae0322002b8015800de004a0037822d800de08560037821f800de035a00378512800de038e003780fd8314a005701910015c131c005704950015c12ac005701ad0015c2894005701c70015c07ec18a5002580c88009616360025835b800960c8200258314800960c9a0025830d8009600360025857c800960a720025831380096035a0025843282892003706b7000dc190400370625000dc219c0037087306294004e0d6e001383208004e0c520013822f8004e0996001382b78004e0a7a001383268004e0c36001383138004e10ce001384398314a002300f90008c200c00230abf0008c2004002307fd0008c18a4002307ff0008c09440023024f0008c0954002302530008c095c002303830008c00f4002306410008c1adc0023005f0008c0044002708eb0009c19240027001b0009c004c004b002b0012c0094006f0d11001bc00ec006f03b9001bc1a24006f0191001bc065c006f00cf001bc2184006f00d9001bc07c4006f061b001bc3474006f04cb001bc1254006f037f001bc1c1c006f029f04d04009600560025858d800961002002583248009611d60025835b800960ffa002583208009610060025855f800960ffe0025835e800960d7e002581da80096006e002581e080096004a004781ce8011e008e009780678025e006a009786438025e098e0097804e8025e0fc6009784288025e0fda009783f88025e012e00a784278029e0c4e00a780408029e092a00a783838029e048200a785eb8029e134200a782628029e077200a781938029e036a00a782618029e01ce0a948023c00dc008f00250023c0e74008f03c10023c00ac008f0b010023c1fac008f08010023c1924008f06b70023c1ff4008f06410023c200c008f0abf0023c18a4008f07ff0023c1af4008f06bf0023c07c4008f009d0023c186c008f08610023c2fd4008f06270023c1894008f01170023c011c014f023d0053c0c9c014f070704d0402760d6e009d8643802760fc6009d8428802760fda009d83f8802760fea009d80b3802760772009d80ca80276032e009d826180276092a009d811e802760e0e09a08012c0f04004b002b0012c2c6c004b08010012c1924004b08eb0012c1ff4004b06410012c200c004b0abf0012c2fc4004b07ff0012c1af4004b06bf0012c0ed4004b00d10012c007c004b00df0012c0094013b0c87004ec1254013b04c9004ec08fc013b0707004ec0904013b029f004ec2f5c013b0627004ec00a4013b04c5004ec0e04013b01b504fa40096100200258324800960056002583fe800960c82002584758009601a2002580f8800960d6e00258314800960c36002586898009617ea002580128027602ce009d8428802760fea009d83f881fb2006f002b001bc2004006f0649001bc23ac006f06b7001bc1ff4006f0641001bc200c006f0abf001bc18a4006f03b5001bc00dc013b00d1004ec007c013b01cf004ec0274014f061b0053c344c014f02cf0053c2fd4014f06270053c029c01cb00ef0072c289401cb00e5029e403be0a7200ef82e180bfa014f056f0053c28940ad5009d858d802760d7e009d81da80276190e009d826680276092a009d826580276098e009d817f802760322009d851280276035a084e801bc00ac006f06b7001bc1ff4006f0641001bc200c006f0abf001bc0ed4006f039d001bc00dc013b0851004ec1fb4013b07f1004ec1fd4013b08c9004ec2f9c013b0baf004ec0644013b0085004ec0224013b009d0053c1254014f02ff0255402760fe2009d83fa8027611ce009d85bc802761002009d83248027611d6009d835b802760ffa009d8320802760c52009d85f8802760ffe009d835e802760d7e009d830d80276006a009d806380276019e009d83fd8027601b6009d806c8027603e2009d8430802760636009d802280276124e009d858b802760756009d80ab8027602a6009d811e802760602009d85b88027612de009d8599802761736009d8123815ca006f039d001bc2004006f0649001bc23ac006f07fd001bc18a4006f0bf1001bc1ffc006f06bd001bc1afc006f03b5001bc1f8c006f0bbd001bc186c006f0035001bc033c006f0861001bc189c006f0625001bc2c3c006f0b0d001bc236c006f0707001bc0904006f02ff001bc00a41815) (ReplayFast.packedGroup 3 0xbb68015c2bfc00570af50015c2f2c005708e70015c0e74005702a10015c0a640057029d0015c2f9c005705850015c153c005701b90015c2294005706430015c00ac007b0bf7001ec0724007b006f001ec2894007b00c3068c400ae0372002b80e3800ae00da002b8512800ae01860d188009c33c4002700b50009c01b417b10011807c800460d7a0011835f800460cfa0011812a8004604a60011812b800460706001183fe800460ffe00118400800461006001185f880046058a0011855f800460406001180088004e19520013855c8004e190a001383828004e1552001381e68004e1926001381ce8004e053200138009800ae101e002b85bc800ae11ce002b83fa800ae0fe2002b83f6800ae0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f855e8017e0b76005f812a8017e15fe005f857a8017e05ea005f833c8017e0cee005f81df8017e038602da8023c3464008f09d50023c2c3c008f03970023c1c6c116d003d8387800f61162003d81d4800f60fd6003d85f3800f612a2003d80dc800f606f2003d8194800f613c2003d81d1800f6057a003d80e5800f61416003d8581800f61aba) (ReplayFast.packedGroup 0 0x5f81298017e0022005f84778017e079e005f81e88017e01d6005f807c8017e1272))))
def a12 : List (Nat × Nat) := [(8,0x1c404f824411e065), (9,0xe206e034010406e03001780a404800e), (13,0x16e08003c819407803701900c0052014), (18,0x33816e0ae05602a0100079038819407603701800b803a019), (21,0xd6255406703301900c105882440d806a034019809804802080bc01c004), (27,0x15c06501e00ec06e03001780b405200e), (30,0x1ac4cb80f907803381980c806283041600ae050027c12208503601a009e04101800bc04800e), (35,0xbf055409703041600a404601b807c03001780a401c004), (47,0x13e09104781e00de065)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80978016e103a005b85218016e00b6005d83f38017610a2005d842380176013a005d803e830ea00b701cd002dc1b4400b706d5002dc0df400b707e3002dc210c00b707dd002dc209400b7005d002dc02a400b70a99002dc016c018700590061c233c018700ff02ec402a6077a00a980d2802a612920b0e802ec16ec00bb05a9002ec03fc00bb00a9002ec0174117d00bb8096802ee025600bb8333802ee0d3e00bb85b8802ee02320bda8015c276c005709df0015c01f4005700850015c0224005703bd0015c214400570b0f0015c24f4161900298323800a6078e002981e7800a607a200298176800a60da600298365800a605de00298402800a611ce002985bc800a615d6002985e5800a61792002985e3800a61266002981d9800a60472002985ff800a60052002b831c800ae0786002b835a800ae0ff2002b8015802ee0fc600bb8421802ee0fba00bb8412802ee009600bb8053802ee173e00bb801d802ee1a5600bb85c3802ee141200bb830a802ee030a00bb80fc802ee117e00bb84bd802ee078a00bb805d8030e0d3600c383348030e077e00c384438030e1a7200c385b88030e15fa00c383fd8030e075a00c3818e8030e058200c3852c8237a0177012d005dc04ac0177011b005dc04740177069f06634029e0e1a00a784bf8029e12c600a781348260a009703ab0025c057400970b9f0025c1c3412c5003d81d1800f61aea003d838280b72005708050015c1c7c00570bff0015c08e4005708e70015c0f44005703cf0015c0bbc0057082f0015c0bb4005706d30015c1b44005706d50015c2bac00570bcb0015c1fc4005707ed0015c1fa4005707e70015c2144005707eb0015c220c005708150015c05640057003d0015c0274005700a70015c00ac009709e50025c2754009703930025c012c0177039d005dc01f401770073005dc0c6401770be7005dc2be40177033904a5400ae07a2002b8368800ae0daa002b8402800ae0fda002b83f4800ae005600bb802c802ee0d5e00bb8423802ee025a00bb855f802ee030a00bb85de802ee00720a088053c1c7c014f0bcb0053c2f6c014f081d0053c03f4014f012b0053c074c014f01850053c28ac014f0a070053c2f9c014f03af0053c0dcc014f032b04d44028e13ca00a384ea8028e072600a380258028e073a00a3818c82132013b07e7004ec1fb4013b00b5004ec02cc013b0853004ec1ea4108d003d85ff800f60302003d809a800f6140e003d8096800f60256003d8336800f601f60b708015c0e5c005700530015c213c00570299045b400a617fe0029811c800a60c8e002985e5800a611ce002983f8800a60fda00298014800ae0fc6002b83f3800ae10a2002b83f5800ae1106002b840a800ae02b2002b84f8800ae18aa002b80fc800ae03da002b80fb800ae0182002b8064800ae140e002b84ea800ae025a002b8095800ae0cda002b8357800ae01fa0cc68014c2ffc005300950014c239c00530aeb0014c02740053070d05cf4004604aa001181298004604ae001181c180046076a0011833b800460cf20011833e8004601f20011835f800460d7a001181be800460022002981e7800a607a200298477800a6100a00298403800a605ea0029849c800a6157a00298343800a60d1a00298348800a60d260029836a800a601ee00298365800a60da200298075800a605da0029845c800a611ce002985e3800a615fe0029857a800a60b7600298589800a6125e0029840a800a60fd6002983f3800a60fc600298421800a60fba00298412800a6005600298458800a607520029801e800a60c8e0029802f800a6005200a382a78028e014600a783828029e0e1a00a785818029e1aea00a7823a8029e19e200a780e38029e013e00a7866f8029e1ad600a785378029e175e00a785ff80252014706d50051c1b2c014706d10051c1fac014707e70051c22c40147005f0051c191c014703a90051c1af401470bc70051c19f4014706bf0051c1f8c014708430051c1f74014708250051c1b4c0147037d0051c027401470baf0051c29bc01470be70051c08dc014701b90051c337c014700130051c071c014701cb0051c07ec01470b030051c32dc014700470051c28a4014703930051c02cc014703c50051c2e341609009d81e3802760766009d85ff80276012a009d85cf8027612c6009d84bf8027604d20982804ac08e4012b0647004ac00ec012b015d062a400a60c8e002981e3800a61162002981d4800a60da200298365800a60daa00298385800a60052009586ae80256175e00958101802560472009585ff8025608ea0095801d8025602ba0c54802fc01f400bf0073002fc01e400bf0be7002fc2c3c00bf0b0d002fc1c6c00bf094b002fc1c2c00bf034504d0400f60706003d812a800f60cee003d833c800f601f2003d81be800f60022003d8477800f6100a003d8403800f605ea003d849c800f6157a003d81e7800f60d0e003d8346800f607a2003d8075800f604a6003d82dd800f60d7a003d85e3800f60cfa003d835f800f61626003d840a800f60fd6003d83f3800f60fc6003d8421800f60fba003d8412800f60056003d8473800f616f2003d8365800f601ee003d836a800f60d26003d812b800f6101e003d802f800f6007a0095803e8025600f2009585f38025619ae0b0c801ec1af4007b05bb001ec239c007b0b79001ec2c4c007b0815001ec1fac007b0097001ec1c3c007b0677001ec19e4007b037d001ec2f1c007b067d001ec1afc007b07e7001ec1f8c007b0843001ec1f74007b0825001ec00ac007b08b1001ec0ea4007b0aff001ec2bd4007b06d1001ec1b2c007b06d5001ec00f4012b0a6f004ac0ddc012b0cd7004ac2ebc012b054f004ac2ffc012b0643004ac0254008d0097805c8025e1b3607fa804ac153c012b0b13004ac2054012b07eb004ac16ec012b0aff004ac2bd4012b006d004ac01bc012b0135004ac2abc012b012d004ac35bc012b0041004ac0af4012b08bf004ac3684012b02dd004ac1864012b0585004ac0e8413fd) (ReplayFast.packedGroup 4 0x5303cf0014c24cc005308e70014c2bac005308fd0014c0f44005302ed0014c1b44005302550014c20140053037d0014c2de400530bcb0014c2f2400530bc70014c232400530b130014c1fc4005307ed0014c00440053024f0014c094c005302570014c0e0c00530029002dc2ebc00b70a6f002dc23fc00b70be7002dc225c00b70237002dc00ac00b701cb002dc074c00b7005b002ec0eac00bb005d0054c2dc401530afd0054c02a401870b270061c19c4018707fb0061c04bc018702c10061c0db4018709370061c040c0187096d0061c16ec018708150061c098c0187007d0061c1fac018702bf0061c1bf4018707050061c1c2c0187003d0061c35bc141500a98096802a6025600a9808c802a6023600a98081802a6171200a9832a802a602020874802ec197c00bb065d00954016e1626005b83f88016e0fda005b84028016e07a2005b83688016e11ce005b85e58016e112e005b811b8016e0056005b80fd8016e03a6005b80e58016e079e005b81768016e1192005b84998016e11fe005b83238016e05de005b84178016e0da6005b836a8016e16f2005b85758016e1792005b85e38016e13e2005b84bd8016e0c66005b83178016e0786005b835a8016e078a005b83fc8016e0176005b838f8016e06ea005b85938016e0cc6005b83fd8016e16e2005b81608016e12c2005b84ae8016e0cea005b83398016e0ce2005b83ba8016e06ae))
def a13 : List (Nat × Nat) := [(8,0x4f824411e065), (20,0xd621c5066032013e09104781e40d0054028013c098041), (21,0x18d82e00c1057023010007103701a00a0041), (30,0x63408003041780b0057028008203f), (37,0x5d0060828814009404401e40c2059), (47,0x1ac4bf00d106082c014808c044010406202f), (74,0x3c81d00d006102f0140082019), (75,0x1dacc680f9064030415c092024010407e02f), (78,0x65e2fc83d01820a404a010407e02f), (81,0x17e8ba212e07203501980c5060829012206e01f00bc05400e), (83,0x1f00e006a03201820a004f8264128088), (93,0x1ac429c0ce03b81b80c805e02a014009e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b83ee8016e104a005b83688016e0d96005b836a8016e06fa005b85bc8016e00b600bb8150802ee14de00bb866b802ee116200bb85d7802ee161a00bb81d4802ee00be00bb85ff802ee008e00bb8109802ee026a00bb805d8033e018600cf83fd8033e045609ea8061c239c01870aeb0061c24cc018708c90061c0b04018707c70061c1f241a4900a98176802a60da200a98365802a60daa00a98177802a606fa00a98473802a616f200a98575802a6179600a985e4802a6178e00a98499802a6162600a9832d802a60cb200a98074802a60bf200a982dd802a6102a00a98441802a60fd600a983f3802a6012e00a983f1802a6108600a983ee802a6104a00a9802d802a6054200a98537802a606ee00a9866b802a6116200a985d7802a6161a00a981d4802a600be00a98023802a6030200a980548030e140a00c385038030e007600c3801c8030e02ee00c3823a8030e190e00c383fd8030e058209148054c239c01530b790054c2bac015309330054c2324015300cd0054c08ac0153079f0054c1fec015303b10054c0b04015307c706924016e1266005b85e38016e1792005b84738016e15d6005b83f18016e1086005b83ee8016e104a005b85e58016e1106005b83878016e0d96005b836a8016e06fa005b85bc8016e1192005b85f38016e00fa005b80328016e0396005b85158016e00b600a985d7802a6079a00a98114802a6019a00a983fd802a61b4a00a986af802a60e3e00a983bc802a61a9600a9852b81f3200cb0b950032c282c00cb0b0d0032c0e4c00cb029d04ad4016e11ce005b85bc8016e1266005b84648016e0f4a005b84ed8016e175e005b81d48016e06f2005b847f8016e12da005b84588016e14e6005b83e68016e0532005b81888016e161e005b860a81fe2005303d10014c24cc005308e70014c2bac005308fd0014c0f3c005302ef0014c0954005308050014c2f2c00530b130014c0044005302530014c095c005306470014c00a400b706b9002dc196400b700e9002dc17e400b705bb002dc205400b70883002dc1fac00b707e7002dc016c00cb039d0032c0a8400cb02990032c0a7400cb0be70032c2c3c00cb0b0d0032c08dc00cb06230032c27c400cb01fb0032c07a400cb09dd0032c280400cb004304464016e0fc6005b832c8016e0d72005b83238016e05da005b83698016e0da2005b83658016e0daa005b84588016e0752005b802f8016e00b6006585378019617ce0065811b8019613b6006580fd827c200b70659002dc1ae400b70647002dc0f1c00b708e7002dc2bac00b70baf002dc029c00b70239002dc2e7c00b709f1002dc00ec00b701f906bd400a60c8e002981e3800a6079e00298499800a611ce00298575800a611fa002981e8800a605da00298369800a60da200298365800a60daa0029812a800a6100a002985bc800a6125e002985e5800a6119200298008800a604a60029812b800a60706002980148016e15ea005b82de8016e0bf2005b82fe8016e0fde005b83f58016e0fce005b83f18016e00b6006581df80196113a006585f380196054200658537801961162006585d780196014e006581d48019600be0065811c8019602b2006585cf80196007600658032802a6015200c3804a8030e13e200c381d88030e16de00c380f88030e0ff600c384428030e01aa00c381608030e12be00c383248030e1a9200c381ab82c1200cb07eb0032c239c00cb092f0032c232400cb00650061c02cc018708850061c2c1401870713001e4016e1266005b85e38016e1792005b84738016e15d6005b857a8016e0fde005b83f58016e0fce005b83f18016e1086005b83ee8016e104a005b82fe8016e0bf2005b82de8016e078e005b81e78016e07a2005b81768016e0da6005b83688016e0d96005b836a8016e05de005b84028016e125e005b85e58016e1192005b802d8030e17ce00c381508030e14de00c384588030e175e00c380538030e075200c3802f8030e02b200c385cf8030e018600cf805c8033e016600cf84428033e160a00cf8389800f20187003b0061c08e4018709330061c2f1c01870bc90061c239c01870aeb0061c1fac018707e70061c1f8c018708430061c1f74018708250061c191c0187037d0061c2de401870bcb0061c2324018700a90061c0254018709f10061c0ec401870b6f0061c07c4018701ed0061c1fec018700d50061c2e4c018707c70061c352401870a590582402a6007600a98319802a60c7200a9806a802a601b200a980c1802a6139a00a98504802a6140a00a98332802a60cd60b70802ec191c00bb01cf002ec07ec00bb00d5002ec18cc13e1005b857a8016e0fde005b83f58016e0fce005b82de8016e07a2005b83698016e0d96005b836a8016e100a005b81be8016e15d6005b811b8016e00fa005b802d8017613b6005d80e58017603f6005d802e802a6141600a985ca802a6072600a98586802a60e1600a9814e8256a00bb0237002ec1fac00bb07e7002ec1f8c00bb00b3002ec35d400bb0b05002ec080c00bb07a9002ec2e7c00bb03c3055b4016e0b7a005b803e8016e046e005b857a8016e0fde005b83f58016e0fce005b83f18016e0c8e005b84028016e07a2005b81e78016e06fa005b81d48016e0216005b84588016e0532005b814e8016e0b16005b82a88016e0c46005b80098016e1802005b85818016e0182005b81018016e1a020b9e8014c191c005303c70014c0f3c005309330014c239c00530aeb0014c23f4005303d10014c0bb4005302550014c201400530bcb0014c232400530b130014c0044005302530014c095c005303830014c00a400b703a9002dc22c400b7039d002dc0a8400b70299002dc0a7400b702d5002dc0b6400b702cb002dc2f9c00b70897002dc050c00b7013f002dc2ebc00b705bb002dc205400b70585002dc153c00b708ff002dc25b400b707eb002dc188c00b70013002dc2c0c00b70203002dc261400b70741002dc1d0c00b70c13002dc0aac00b706f7002dc0e4c00b705d9002dc02cc1a4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf81148033e13b600cf81d48033e021600cf84588033e053200cf814e8033e0b1600cf82a88033e0c860c00805fc2014017f070f005fc0f3c017f03d1005fc0bb4017f02ef005fc24cc017f08c9005fc0b04017f0367005fc1f24017f0da1005fc162c017f00bf0067c2474019f0cb30067c2c34019f029d06ae402fe11ce00bf8575802fe126600bf8464802fe1b1205d6805dc239c01770b79005dc2bac01770933005dc2324017703a3005dc02d4017700b9005dc02cc017700bf005dc0304017707fb005dc1f2401770d25005dc030c01770d89005dc005401770d43005dc1c7c01770d97059e4016e11ce005b85e58016e1106005b84998016e178e005b85e48016e15d6005b83f18016e1086) (ReplayFast.packedGroup 2 0xbf8402802fe07a200bf81e7802fe05de00bf8176802fe017600bf8499802fe178e00bf85e4802fe11ce00bf8575802fe0fc600bf8421802fe0fba00bf8412802fe0e1e00bf8365802fe0daa00bf81be802fe16f200bf85e5802fe1b2600bf803e802fe00ca00bf80e5802fe00da00bf805f8033e0ff6))))
def a14 : List (Nat × Nat) := [(20,0x1ac438a0cc064027c12208f03c81a0098041), (45,0xd625f807c83901a80ce066032018a0c1050027c12208503401900a804f02080f805e00e), (46,0x17104001e40d005802080f8060020), (50,0x75638197e0aa812e06082e014809104401b80c803e01800bc01c004), (84,0x1ac41f20ce066032018a0c1057028013e09104281a00c8055026011408200e), (93,0x1ac41f20e406a033018209f026010407e02f), (95,0x35897e038a0f9067033015c0a004f824410a071034019009c04c024810405e00e), (97,0x35883fc1f20f1072035018209f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8430041c00d4010707dd0041c034c01070c4f0041c00b4010708250041c038401070be70041c1fe40107008300674039e11b600e784018039e0ffe00e783838039e05fe00e7814b8039e11ba00e783ae8342a011b08010046c1924011b07fd0046c18ec011b08eb0046c2ae4011b07ff0046c0df4011b0b130046c1fc4011b07ed0046c1fa4011b04450046c213c011b04b10046c057c011b08430046c186c011b00350046c1f74011b00d30046c2094011b00d90046c0384011b0adb0046c0ccc011b009300464039611ce00e585bc8039617e200e5840780396100200e58324803960ffa00e5831d80396119200e586528039611d600e5855c80396100600e583ff8039615d600e585e580396179200e585e380396126600e58589803960fe200e583f6803960fd200e581ce8039600fa00e580398039600f200e585f380396009200e580af80396015200e5830d80396006a00e58016803960ff200e5838c80396017e00e5813880396108600e583ee80396104a00e580678039615f200e5838380396048200e584d08039612b600e5853380396064200e581c9803961a7200e5844180396027600e5807e8039603ba00e5802b80396153a09e48067c239c019f0aeb0067c24cc019f08db0067c0ce4129500bf8379802fe0dea0af88054c2c4c015307f10054c1fb4015307e90054c321c0153049b0054c1bcc047d004983ff8012604060049840180126085e00498222801260e0e00498120801260de6004980b282682005b06b50016c08bc005b0d1100164011e11ce004785758011e1192004784af8011e12c2004781ad8011e06a2075a8014c24cc005308e70014c2bac005308fd0014c2de400530bcb0014c2c4c005307f10014c1fb4005307e90014c00440053024f0014c0954005302530014c095c005303830014c0f3c005303d10014c2014005302ef0014c1b54005306cb0014c1b44005302ed0014c00a4008f080f0023c02a4008f00470024c1f9c009308510024c1fac009300bb0024c1fbc009308150024c2bd4009308830024c02fc009300490067c0a84019f0a6f0067c335c019f00c30067c2ebc019f07fb0067c2ffc019f022b0067c016c019f0c750067c0864019f01350067c27a4019f09eb0067c0214019f00c90067c01e4019f0a2f0067c058c019f07a30067c2134019f03af06bc4021613aa00858505802160d5a0085835082f6a009307ed0024c2144009308e70024c2f2c009308830024c1c3c0093082f0024c2de4009309330024c1fa400930be70024c01f4009300490042c017c010b00850067c072c019f01d30067c016c019f0bff0067c2c9c019f0baf0067c1fec019f03790067c30a4019f0d5f0067c351c019f0af90067c2f6410a5008585f38021600fa008583878021611ce008585bc80216126600858464802160f4e00858675802161456008581e6802160452008583fc80216175e008583fd802160e3e008583bc802161abe0085852b802160f9a0d4a802fc1f9c00bf08e7002fc2de400bf0bcb002fc1fb400bf02c1002fc0af400bf02bb002fc1fec00bf0853002fc211c00bf0b27002fc363400bf0135002d401260fda004984288012600fa004984738012616f2004980248017e0396005f802f802160f4e0085816080216045207fa8024c0e64009307ed0024c2144009307e70024c2f2c009309330024c275400930a0b0024c014c0093004f0024c2f6c0093081d0024c211c009300490042c35f410a5005f803e8017e11ce005f85bc8017e0396005f809a8017e0f4e005f802d8017e0452005f81d88017e019e07fa8023c0f3c008f03d10023c2014008f00a90023c1c3c008f06cb0023c1b54008f08e70023c2bac008f09330023c011c00bf05bb002fc017c010b0b0d0042c0a74010b0cd70042c22c4010b0d5d0042c2f9c010b09510042c080c010b02bd0042c0de4010b0c290042c1164010b0c1b0042c0b74010b0b0f0042c1314010b071f0042c021401cb003506cf4017e0e1e005f83688017e0daa005f83218017e00be00e581ce80396011200e580408039617ce00e585878039606ee00e5838d80396116e00e584a5803961ace00e583b98039605760a42802fc16f400bf00bf002fc1c3c00bf08e7002fc0bbc00bf082f002fc0bb400bf06d3002fc1b4400bf06cb002fc1b5400bf0b79002fc2bac00bf0933002fc232400bf005f0072c1fec01cb02c10072c0d9c01cb07c90072c349401cb00c30072c359c01cb03bf0072c2f9c01cb0b0f0072c033c01cb01c70072c074c01cb0c1d0072c016c01cb04590072c2ffc01cb0d4105d74033e06ce00cf84738033e16f200cf85e58033e126600cf86018033e19d600cf848c8033e077a00cf83fc8033e103a00cf838f8033e0ef200cf868b8262200bf05bd002fc1c3c00bf0bcb002fc239c00bf0887002fc2c9c00bf005b002fc074c00bf005f0067c188c019f0b0f0067c0a64019f071b0067c22dc019f094b0067c0ef4019f07730067c2784019f0a430067c2f9c019f02bb0067c0ddc1b4100bf81d4802fe027e00bf8458802fe05420be6802fc2c4c00bf07f1002fc1fb400bf0133002fc27e400bf010f002fc041c00bf0009002fc116400bf097f002fc066400bf0963002fc0c2400bf0389002fc2c8400bf0afd002fc07841511005b80968016e0256005b807e8016e01f6005b85ed8016e02320b708023c24cc008f0bc70023c2f24008f08e70023c2bac008f07e30023c210c008f07dd0023c2094008f03cf0023c0f44008f08050023c02a4008f070f0023c0bb4008f06d10023c1b2c008f06d50023c0bbc008f037d0023c2de4008f00bb0023c016c008f05f90023c02fc008f0be70023c0a84008f03770023c335c008f00c30023c22c4008f05510023c1fec008f005f0023c190c008f00d10023c011c019f006d0067c033c01cb0b0f0072c1c6c01cb08b70072c252c01cb0d670072c1dcc01cb02bb052140346037e00d180dd82f6a019f06230067c32cc019f09f90067c175c019f00090067c080c08ed) (ReplayFast.packedGroup 3 0x39304ad403de048200f783ff803de0e0e00f78400803de0c9200f783fe803de0c7600f78475803de157200f78069803de120600f78070803de072600f7803d8256a01df08010077c192401df07fd0077c18ec01df08eb0077c2ae401df07ff0077c00d401df00d30077c240c01df00d90077c024c15b500eb831d803ae093600eb8217803ae006a00eb80af803ae01a600eb8481803ae01b200eb804982b6a010708e70041c2de401070bf10041c203c010708010041c1924010707fd0041c18ec010708c90041c3294010708eb0041c2ae4010708030041c2bac01070bc90041c2f1c010709330041c2c4c010707f10041c1fb4010707e90041c1c54010700e70041c21340107049b0041c10bc0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf98475803e6157200f98575803e6178e00f98499803e602be00f98077803e6106e00f98412803e601ee00f9801d803e6175e00f9803d803e601c200f98450803e6079a00f9811b803e6045e00f98011803e617ce00f983fc803e6064200f98198803e6053e00f98182825aa00f70241003dc1ffc00f70707003dc200400f70b7d003dc01ec01f3) (ReplayFast.packedGroup 1 0xf98400803e6009e00f98473803e616f200f985f8803e6101e00f983fe803e60c7600f98464803e6194a))))
def a15 : List (Nat × Nat) := [(20,0xd621c5066032013e09104781a0098041), (22,0xd620c004f82440fa07903801a008203e01e00dc040019), (35,0x6b108003fc1dc0e406f02f81760b7), (36,0x1c407883301600a004f824410c08502600b0050018), (45,0x1ac429c0ce03701900bc054028013c09200e), (47,0x1ac4cbc5f906a03381820bf04f81c40dc06402a014009e04901f00c005e00e), (61,0xd625540e204b81520a4048821409e03e01800bc05a00e), (65,0x1ac43880cc056829013e098048821810a068027813009204101800bc05000e), (66,0xd6212e03d81dc0dc06401f00c005e00e), (70,0x1c406602b014409f04e026012409104281e409e04c024810406002f016008802400e), (84,0x3880f1066028814009f04e024410c08502600b005001c), (95,0x5fa0528214058028), (103,0x6b107e83c41780b00568290122086), (104,0x6b103f81bc0c802f), (114,0xd621c406602b814009f048821810a068032013c09804902080c405e00e), (115,0x3880f205682a41480a2049024410c085), (117,0x1980c005b82a013809803c813009204101f00f006e03001780a805000e), (119,0x1c402c010406002f015007403200e), (123,0xd625540e202a4148091042813c08203001780a804000e), (124,0x6b12d407101520a404f824410a07e027812408203001780b403200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ef0014c0bb4005306cb0014c1b54005308050014c0ee40053037d0014c2de400530bcb0014c2c4c0053070f0014c02ec005300290016c17e4005b08150016c220c005b00650016c084c005b01cb0016c01bc005b01350016c081c005b002d002ac2f9c00ab0189002ac2f6c00ab00550040c1fec010302c10040c0d9c01030d670040c2c3c010308a50040c188c010309010040c014c13fd005585ed80156079e005581e88015605de005584738015617960055844180156100a00558176801560176005583878015616f200558499801561192005581148015600aa008185d78020606f20081803d80206164e0081804080226141e008986228022603fa00898582802260ff2008983bc80226149e0089857081f32010303d10040c1b44010303cf0040c0f14010302110040c264c010307790040c352401030a2703fc401ee0796007b85bc801ee16ee007b84f5801ee0ff2007b81e2801ee0ef20992802ac050c00ab07ad002ac05dc00ab06a50096400b60bf2002d81e7800b607a2002d8177800b605da002d8402800b611ce002d85bc800b60542002d8537800b60186002d8458800b6175e002d83fd800b60752002d8115800b602ee002d84f4800b6025a002d84f5800b60d56002d834b82e220053070f0014c24cc00530bc70014c2f24005308e70014c2bac005307e30014c210c005307dd0014c2094005302ef0014c0bb4005306cb0014c1b54005303b90014c0df400530b790014c2f2c005300e90014c063c0053019f0014c2f6c00530be70014c29bc005300c30014c2ebc005307fb0014c08ac005300d10014c2dbc005300650014c084c005309e90014c27ac005301fd0014c0f1400530a7503fc4003e0772000f84738003e16f2000f85758003e1796000f85898003e0fe2000f83f68003e10a2000f82dd8003e0b7a000f83f18003e001e002981e7800a607a200298402800a6021200298086800a60daa00298365800a60da200298176800a601d200298177800a6004e00298586800a60342002980cf800a6101e002985f3800a614de00298061800a6175e002982e0800a60456002985ff800a6110e0029802d800a6030a00298504800a6140e0029801d800a60072002981d7835e2004f070b0013c0a741341000f81dc8003e11ce000f85bc8003e0ffe000f85f88003e101e000f80d08003e0336000f85868003e17ce000f83838003e0482000f83798003e053e09a08001c24cc000708e70001c2bac000708fd0001c2de4000708c90001c2c4c000707f10001c1fb4000702510001c0954000702530001c095c000703830001c00a4000707fd0001c1ffc000708010001c2fc400070ab90001c23ac00070ca50001c18ec000702030001c19240007080f0001c01ec000708510001c325c000705bb0001c16f400070c9f0001c1314000704590001c057c000707dd0001c186c000700350001c003c000700d30001c0744000701550001c037c000700090001c000c004f06370013c2c34004f08bf0013c2fa4004f06f30013c039c161d000f801a8003e11ce000f85bc8003e17e2000f84078003e1002000f83248003e0ffa000f831d8003e11d6000f855c8003e1006000f85758003e1266000f81ce8003e001e002785868009e0112002780408009e17ce002780168009e161e002783fc8009e11b60027837a8009e0e2a0027819c8252a001f061b0007c239c001f0b790007c2fc4001f080f0007c057c001f08010007c1ffc001f07fd0007c2bac001f09330007c2324001f07070007c0904001f06f30007c039c001f095b0007c2c3c001f03930007c04ec001f00270007c003c00ab0beb002ac0154011b002f0046c079c011b0a830046c3384011b00450046c046c011b06b905b8401ee04ae007b8499801ee11ce007b8575801ee11fa007b8014801ee0ffe007b8101801ee1792007b85e3801ee1192007b8589801ee0fe2007b83f6801ee0fd2007b8008801ee04a2007b812a801ee04a6007b81c7801ee0706007b81c2801ee00f6008d83f5802360fce008d83f1802361086008d85f280236173e008d83ee80236104a008d80468039600e600e5803c80396161e00e5805f8039601ce0b0c8046c00d4011b08e70046c2de4011b0bf10046c203c011b08010046c1924011b08030046c1ffc011b02c50046c1ff4011b063b0046c23ac011b0ab90046c241c011b09330046c2bac011b08fd0046c2f2c011b00110046c0e0c011b00d30046c0384011b03330046c0efc011b089d0046c0344011b0be70046c00b4011b07fb0046c1fe4011b07190046c0d5c011b03610046c257c011b02790046c0c6c011b02b90046c2ebc011b03970046c057401dd007b8473801ee16f2007b85f8801ee101e007b8400801ee0c92007b83ff801ee0406007b83fe801ee0c76007b8464801ee194a007b8475801ee1572007b8401801ee15d6007b85e4801ee178e007b8499801ee1626007b83f7801ee102a007b857a801ee01ca007b8048801ee00f6008d801f802361a52008d8046803ae0dea00eb838a803ae010600eb85ed803ae037a00eb802c803ae18ce00eb811b803ae045e00eb85f3803ae0ff200eb814d8033a010701c10041c03f4010701dd0041c2a741415007b8473801ee16f2007b85f8801ee101e007b8400801ee0c92007b8464801ee194a007b8475801ee1572007b83ff801ee0ffa007b8589801ee0fe2007b83f6801ee0fd2007b803d8020e0de60083805f8020e009e00ea803dc239c00f70b79003dc2fc400f7080f003dc200400f70649003dc1ff400f7063b003dc232400f70ca5003dc23ac00f70ab9003dc1ffc00f70bc9003dc2c4c00f707f1003dc1fb400f707e9003dc1f9400f70aeb003dc211400f70bc7003dc24cc00f70083003dc023400f7004f003dc03ac00f700f9003dc20d400f70ca1003dc209400f700f7003dc01ec01ff0039007fc038401ff0baf007fc228401ff03cd007fc08dc01ff022f007fc008c01ff0be7007fc1fe401ff0321007fc0cc401ff029f007fc0c1412d5) (ReplayFast.packedGroup 3 0xbcb0014c2f2400530bc70014c24cc005307e30014c210c005307dd0014c209400530029002ac203c00ab01a1002ac063400ab019d002ac17ec00ab05f9002ac34e400ab0be7002ac220c00ab02a1002ac29bc00ab08b1002ac2ebc00ab00a7002ac0ea400ab0239002ac012c00ab08d9002ac00ec00ab002d002ac02e400ab0177002ac2e5400ab01810504400b617ce002d8473800b616f2002d8575800b6125e002d8499800b61192002d83fd800b6110a002d8160800b60f8e002d83e4800b612be002d84b0800b606a2002d81a7800b6147a002d8399800b60e9607908014c24cc00530bc70014c2f24005308e70014c2bac005307e30014c210c005307dd0014c2094005303cf0014c0f440053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55857a8015602120055807480156031e005580d080156033e0055844180156101e005585f3801560e1e0055805d8015614de005581bb801560186005585d7801560ff6005581158015617fe0055802d801560432007a8014c0f3c005303d10014c0bbc005302ed0014c1b4c005306cb0014c20140053037d0014c239c00530b790014c2bac0053) (ReplayFast.packedGroup 1 0xa6079e002981e8800a605de00298176800a6100a002981dc800a611ce002985bc800a6179600298589800a60052005583f3801560fd6005583f780156102a))))
def a16 : List (Nat × Nat) := [(1,0x6b1066032013e09104781a0098041), (7,0xd620ce066032015c09f04882140d2064026010405c00e), (19,0x1d00c10548290122088), (20,0xd621c506703301900a004f824410c085034819009804101800bc05200e), (22,0x358839c1c80d4060828013e09804301f80e4070), (61,0x1c0c2fc10007c83a01c80b804001fc0dc066032017809e03e), (65,0x1e40d0067027812407c03701800bc04c00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59835f80166157e005985de801660ca20059815d801661572005981e8801660d960059845c8016604a60059858080166161a0059803c801660c86005980088016604ae0059802b8016601c2005980338016600da0059806a8016614b6005981e680166173e00598386801660332005986b38016616060059865682c3a00af02bb002bc0f3c00af03d1002bc0bbc00af02ed002bc1f9c00af0b0d002bc1af400af06bf002bc2c0400af0383002bc015c00b30b03002cc35bc00b308f5002cc282c00b306a9002cc0efc00b301c3002cc2e2c00b307fb002cc203c00b307c906924015e0e260057815d8015e07060057848e8015e0e0a0057837b8015e00fa005785058015e13aa005781c98015e072e005781578015e04ea02b68024c2ae4009303cf0024c0f44009302ed0024c1b4c009306d10024c1b2c009306d50024c22e400930b010024c1f9c00930b0d0024c01e4009306430024c0df4009306bd0024c1afc009307e30024c2c44009303850024c02cc00930049002bc2c0c00af0203002bc0af400af0705002bc2e7c00af005f002bc187c00af0041002bc210c00af07dd002bc019400af007d002bc275400af0059002bc015c01030b810040c22fc010306570412401f6077e007d80e1801f6037a007d85c5801f6101e007d86c881fea00cb06490032c2c0400cb00b30032c2ae400cb09050032c1f9c00cb07e30032c038400cb00670032c02bc00cb00d50032c296c00cb09cf0032c0f3400cb0c870032c35a400cb062d0032c1c7400cb09af0032c2ecc00cb038d00564017e19f200288024c0f44009303cf0024c1f9c00930b0d0024c1f8c0093091d0024c2edc009306290024c00a4009300a10024c33e40093009b0024c2e7c009303890024c1c3412fd0029845c800a6160200298505800a613ae002986d3800a6072e002985d9800a605420029838d822da00470b010011c1f9c00470b0d0011c01e4004706430011c1afc004707e30011c2c44004708050011c1ff4004707ff0011c2004004708030011c2fc4004708eb0011c2edc004702030011c192400470abf0011c203c004706050011c2e7c00470bbd0011c2dcc004700350011c01641205000f835e8003e0d7e000f83f38003e0fc6000f85808003e0482000f83798003e004e000f84028003e0ffa000f83ff8003e1002000f84018003e11d6000f831d8003e0406000f83838003e0c92000f855f8003e173e000f84d08003e1346000f86858003e177a000f801a8003e073a000f81c98003e176609028001c2c4c000707f10001c1fb4000707e90001c0044000702510001c0954000702530001c095c000703830001c2324000708e70001c24cc00070aeb0001c2de4000708fd0001c000c001f03b90007c003c004700230014c0e740053007d0014c01cc005300790014c2f9c005300bf0014c00a4009300550024c017c00930bdb0024c0194009308050024c1ff4009307ff0024c2004009308030024c2fc400930ca50024c01240103063b0040c0b140103080f0040c02a4010300350040c0204011302410044c1c1c1341008183248020600fa008185f38020600f20081803980206073a008184738020616f2008185758020612660081857c8020611b60081838a8020600660081846e80206019e0081815980206077a0081819a802060ff20081808980206155a0081810481ed200cb039d0032c0ee400cb0ca90032c032c00cb00c90032c0f3c00cb03d10032c1b2c00cb08b10032c29bc00cb00270032c0ea400cb0baf0032c153c00cb010d0032c03a400cb0bff0032c016c00cb018505044017e1626005f83f88017e0fda005f83f48017e017e005f81dc8017e076e005f802f80196079e006581e880196100a00658365801960da20065817780196004e006583ad8019615f200658196801960e36094a802fc2c4c00bf07f1002fc1fb400bf07e9002fc02fc00bf0bf1002fc203c00bf018b002fc153c00bf00e702c2401560d2a005580de82f6a00530b130014c1fc4005307ed0014c1fa4005300bf0014c162c005305510014c0904005300e70014c009c1009002380078008e11ce002385bc8008e1192002380148008e0ffa002383ff8008e1002002384018008e17e20023855c8008e11d6002386528008e0c76002381018008e101e0023802a8008e0046005f84508017e00be0065806c8019601c20065834a8019617b60065802c80196037a006584eb801960bf20065826f8019608ee006580498019602220cb48011c239c00470b790011c1fec004708030011c2bac004703cd0011c08dc004702390011c08bc00470be70011c008c00cb07f90032c1dec00cb03310032c1c6400cb035704c44017e0c92005f84508017e18ce005f80708017e00b2005f85058017e0d320bda802ac18ec00ab03cb002ac034400ab0227002ac248c114100298007800a60772002981be800a611ce002985bc800a615d6002985e5800a61792002985e3800a6126600298589800a60fe2002983f6800a60fd2002981e7800a607a200298402800a60daa00298365800a605da00298177800a6004e0029801480156161a005582a7801560aa200558426801560aaa005580848015601d200558441801561086005583ee80156104a0055802a8017e030e005f80cd8017e17b6005f869c8017e101e005f805d8017e00be00658032802060ff60081811480206164e008186268020600b60081809a82b2a00cb070f0032c0f0400cb0b790032c2bac00cb03670032c0d2c00cb0d670032c264c00cb0af90032c1de400cb0b830032c367c00cb07f90032c072c00cb00cd069b4015611ce005585e580156110600558369801560d96005585bc8015615d600558497801561266005584648015617ce005581508015614de005585d78015617fe0055802d8015604320055809a8015600aa006583fd80196110a00658160801960186006583e3801960f92006584af80196014e006584bb801960ee20065801681d6a00ab00b9002ac08ac00ab09e9002ac021413d5) (ReplayFast.packedGroup 3 0x498001801261052004983f7801260fd600498128801260772004980078012615fe004983f380126161a004980d080126031e00498011801261572004981e78012607a2004981778012605da00498369801260daa0049808280126021a00498084801261172004980cf80126001a0049835e801260d7e004983f180126160200498579801261622004981278012600920059858280166157e0059815d801660e26005985de8016600b2005f805a8017e0172005f86ba8017e0406005f83828017e0f52005f803e8017e173e005f852d8017e0262005f80958017e0762005f802f801961b12006586a2801960c06006581bb8368200bf0601002fc181c00bf0a3b002fc1f1c14b1005983f3801660fc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f803e8017e173e005f801a8017e190e005f855f8017e0e3a005f86358017e135e005f85828017e04de005f81c68017e00b2005f85878017e1766005f83118017e13aa005f80368017e015e005f85528017e015a005f81c98017e073e02ae802cc0a6400b3094b002cc22dc00b3077305214012607060049812b8012604a60049812a801260022) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f83698017e0da2005f836a8017e1172005f83f58017e1602005f803c8017e0c86005f835e8017e0d7e005f83f38017e0fc6005f848e8017e0406005f815e8017e0e0a) (ReplayFast.packedGroup 0 0x17e018a005f80608017e1572005f81e78017e07a2005f81778017e05da))))))
def a17 : List (Nat × Nat) := [(1,0x358833019009f048823c098041), (7,0x31a03a019c0ae054828013e091043021408200e), (17,0x31a03381980c005702a014009f04882140f0066032013008200e), (20,0x18d025c0cc06403141820ae0520244118070027813008a03e01d80c004c00e), (36,0x1980c804f824411e0850348130082020), (42,0xd6206f034819009e02f), (43,0x1abcc681c509703c81820bb05702a013e08f04281e00cc06402780f8074030), (44,0xc105e02e815c0ad052024411808a), (47,0x35799701900c105b82b814009f048822810a078033019009e04902080a404200e), (62,0xd5e1c507903501820be05b82480f006f033019009e02f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1290031c038400c701cb0031c018c00cb0c1b0032c0b7400cb0bbd0032c1c7c00cb00350032c1fe400cb00d50032c08cc00cb02230032c08bc00cb089b0032c1fec00cb080f0032c29bc1abd006381e68018e0692006383d38018e0bfe006384048207a00bf02bd002fc241400bf0713002fc1ea400bf0d45002fc0b7400bf0a3b002fc0dcc12ad0049838d8012600b200498146822da008707eb0021c2c04008701c10021c0af400870ab90021c010c00930a0b0024c278c009300b30024c0e5c00930b050024c3654009300330024c1c4c009307a90024c0d6400930d45051d4010e01fa004380e08010e0752004383858010e14ce0043855c8010e079e004381e88010e01d2004380e58010e026a0043854e8010e0256004380978010e078a004381d88010e0ce2004383318010e15ce004385bc8010e0086004984078012612ae004980eb801260692004981a18012612c207fa8021c2de400870ab90021c247400870cd70021c3624008702910021c1fec0087022903d3400a61572002981e8800a60da600298368800a60d960029836a800a6001a0029835f800a6000600298414800a60fde002983f5800a60fce002983f1800a604a600298580800a615fe0029812a800a615e600298128800a6049e0029812b800a6070600298586800a60c860029803c800a60052004381db8010e03820043807e8010e0086004985238012600460049810180126173e00498004801260092005f85828017e00b2005f80598017e1a4e0b0e8024c1c140093091d0024c0f3c009303d10024c0bbc009309050024c2e34009303c50024c2a6c0091002385808008e0fce002385868008e00f2002383218008e1aea002385058008e00da002380508008a005302530014c000c005308290014c1fbc005307eb0014c2c04005307e70014c2c34005300790014c190c00530ab90014c0f44005306d30014c1b44005306cb0014c1b54005303cf0014c0034005306bf0014c1f8c00530aff0014c095400530af30014c2c44005300110014c093c005302570014c0e0c00530029002fc017c00c70abf0031c1c4c00c70bbd0031c194400c700630032c2c0c00cb0d750032c35bc00cb0065003ec2c3c00fb0299003ec22dc00fb0397003ec23d400fb006d003ec02840045006581768019611720065835e80196162200658311801961966006580368019603d200658687801961416006585c580196077e006586c9801960386006586d3801960ff600658537801960f920065844d8019614b20065852e81fe200c707e30031c1afc00c70abf0031c2ef400c70ab90031c241400c706430031c0f3c00c703d10031c0bbc00c702570031c247400c702030031c2e7c00c700090031c057c00c700490031c013414b5005f83f58017e1602005f803c8017e0c86005f855c8017e07a2005f83688017e0daa005f81e78017e1172005f835f8017e0fce005f83f18017e1622005f85828017e00b2005f80598017e0c92005f85878017e1766005f86948017e0c46005f85818017e0406005f815e8017e0e0a005f85cf8017e0012005f80af8017e13f2005f80268017e00c6005f80368017e14b6005f84ff8017e13aa005f86438017e0d46005f86c98017e0386005f86d38017e1716005f81508017e0ff6005f81b58306a005302530014c1fac00530b010014c1f9c00530b0d0014c01e4005306430014c2ae4005303cf0014c0f44005302ed0014c1b44005306d50014c22e4005306bd0014c1afc005307e30014c00440053024f0014c095c005303830014c00a400bf0b05002fc016400bf0b0f002fc34a400bf0623002fc2c0c00bf0203002fc0af400bf0705002fc01f400bf005f0032c2e7c00cb00570032c002413f10059838d8016200af0649002bc2c0400af00b3002bc01e400af0643002bc037400af006d002bc035400af09d5002bc0f3400af0d6705d9400a604a6002983f5800a61602002983f3800a6161a0029803c800a60c860029855c800a6079e002981e8800a605de0029835f800a60fc600298128800a604ae00298482800a6157e0029815d800a6177a002980148015e016a005780608015e1aea005781018015e0e0a0057837b8015e173e0057830d8015e0012005780248015e009a005784e58015e07120057855d80aba009306d30024c1b54009307a90024c1bdc009307050024c1c4c009302bb0024c1b44009306bd0024c1afc009302510024c095c0093097d0024c27e4009303930024c188c009302af0024c2c3c009302750024c0a64009308dd0024c3684009302b70024c0ad4009308b10024c1dcc0093035d0024c0d1c129d002983f5800a60fce002983f1800a60d7e0029855f800a6177a00298328800a605760029855c800a6120a00298129800a6160200298586800a600f200298321800a607a200298369800a60d960029845c800a6002200298127800a604ae002981c1800a600ae00298070800a600da00298050800a6004600298101800a60e0a0029802f800a6173e0029806a800a60012002981e6800a613f2002986b3800a60c460b0e8011c1f9c00470b0d0011c1f8c00470b010011c2c0c00470d6f0011c33c40047097d0011c18ac004700090011c026c00470b9f0011c0e240047070d04bf400360d7e000d8001800361052000d83f7800360fd6000d83f3800360fc6000d8129800361602000d857f8003604aa000d8579800361622000d80088003604a2000d81278003604ae000d81c1800360772000d800780036161a000d83218003600f2000d80d080036031e000d80068008e033e00238011800a611720029855c800a6079e002981e8800a60daa00298365800a60da200298369800a6009200298060800a600be00298581800a61ade0029801480196120a0065855f8019600ae006585de8019600da0065805080196006a0065855280196173e00658315801960e1a006584bf801960712009a8014c1fac00530b010014c1f9c00530b050014c00a400cb006d0032c32b400cb0b0f0032c1c6c00b1) (ReplayFast.packedGroup 4 0xb80018002e1052000b83f78002e0fd6000b83f38002e0fc6000b81298002e1602000b857f8002e04a2000b812a8002e04ae000b81c18002e0d7e000b80068002e0052000b84028002e0ffa000b83ff8002e1002000b84018002e11d6000b831d8002e0406000b83248002e157e000b85cf8002e177a000b801a8002e0016000f80078010e161a004385db8010e00f2004380048010e01a60043806e825f2001f0bf10007c200c001f06bd0007c1afc001f06f30007c003c008700e70021c05940fa5000b801a8002e0c36000b84008002e0c92000b83fe8002e0c76000b84758002e0ffe000b85808002e0fce000b85878002e1766000b80398002e01de000b84818002e01a6000b80058010e01260043806c8272a0053000d0014c1af4005306bf0014c000c005308290014c1fbc005307eb0014c1f9c005307e30014c094c00530b010014c2bfc005302550014c2bcc00530b110014c222c005300110014c09440053024f0014c095c005303830014c22e400530ab90014c0f3c005303d10014c1b54005306cb0014c1b44005306d30014c0bb4005302ef0014c00a40087000f0021c0a740087070b0021c0c64008708b10021c299c00870d5d0021c0e4c0087089f0021c080c008702bd0021c0eec00870b9f0021c1914008700490021c2c3c008708a50021c01cc00870043002fc23a400bf0b8b002fc017c00c70b050031c02cc00c7))
def a18 : List (Nat × Nat) := [(5,0x66032013e0910478214098041), (17,0x18d01820b605702a01440a004a02200dc068024810404c00e), (36,0xeb06082c015c0ad052024411808a), (43,0xc6812906082f81700ae05002440dc04101d80a404000e), (44,0x6082e815c0ad052024411808a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8504134017e0706005f83118017e0342005f80528017e00a2005f81298017e1a52005f812a8017e167e005f84028017e0082005f81e78017e07a2005f80768017e114a005f83638017e0d7e005f81288017e049e005f861b8017e00da005f804f8017e170a005f86878017e1416005f84138017e00be006381608018e05760063827d8018e03860500802fc1d6400bf0255002fc094c00bf0011002fc1d4400bf0d8f002fc07a400bf009f002fc2cfc00bf0805002fc010400bf01a1002fc0f3c00bf0b1f002fc1d5c00bf0755002fc095c00bf0383002fc018c00bf005f0032c0eac00cb01030032c2a7c00cb03890032c245c00cb0a790032c0e1c00cb025f0032c219c00cb02dd0032c023c00cb03cd04f74018e0d62006383178018e0132006386c58018e03b6006384198018e110a00638519835aa00bf09f1002fc27cc00bf03cd002fc1acc00bf069b002fc28cc00bf0809002fc207c10650043859f8010e079e004381e88010e05d2004381268010e180a0043856c8010e062e078a8020c2cfc0083091d0020c0af41981001985808006607460019805a8006619820d748007c1f9c001f0b0d0007c0684001f000b0007c2cfc001f03cf0007c0f44001f00ed0007c188c001f06430007c1f8c001f07e10007c2c04001f06bf0007c1b1c001f091b0007c1d64001f07510007c1bbc001f06eb0007c0024001f015f0007c30dc001f004d0007c027c001f0a5b0007c20dc001f00190007c35bc001f0d750007c2c0c001f06230007c003c0083005100524006607a20019848e80066057a0019815780066071200198137800661436001981c3831aa001f07e70007c1f8c001f07e10007c1f7c001f06c70007c1afc001f0b030007c2e14001f08270007c0064001f009b0007c18b41435000b859f8002e079e000b81e88002e01da000b83f38002e0fc6000b83f08002e0fbe000b85868002e0c46000b83218002e1602000b835f8002e0d8e000b848d8002e0e1e000b83828002e0e1a000b83ca8002e1606000b86ba8002e1ade000b841a8002e0342000b86778002e0012000b80af8002e014a000b80268002e013e000b80288002e170a000b84138002e0032000b804d8002e0c5a0a1a8001c0954000702570001c2c44000700030005c2bcc001708290005c1fbc00170aff0005c1fac001707e70005c1f8c0017000b0007c0034001f03cf0007c0f44001f08050007c03a4001f000f0020c1ba4008306ed0020c1bbc008307510020c2bac00830d5b0020c2394008307370020c1cfc0083073b0020c0104008702990021c1c6c008708b70021c322c008707030021c09740087024b0021c191c0087070b0021c0b5c0087070d0021c25c40087048f0021c2d7c00870c9b0021c144400870ae50021c0684008700090021c04f400870b5d0021c08e41a550041800580106001a004181e880106001e004186ad801060e7e00418457801060a2600418404801060ea2004184728010600220041858880106111600418416801060eae004183aa801060dde004183748010604aa004184028010604a600418001801061052004183f7801060fd600418580801060fce0041857f8010615e6004181c180106161e004184528010600e6004180208010e1916004383818010e0e0a004383858010e1606004386ba8010e1ade004385af8010e0c46004380d08010e19de004380418010e1a1e0043840e820c2008302530020c000c008308290020c1fbc008307eb0020c2c04008307e70020c2c3c008300730020c0954008308a50020c002c0083000d0020c0f440083000f0020c356c0083073b0020c1cdc008307510020c2394008303dd0020c0f3c00830aff0020c03b4008308050020c1f8c008307e10020c1f7c00830af30020c2c44008302510020c093c008302570020c0e0c008306fd0020c1c4c008302d10020c1c7c008302d30020c1c74008304f90020c145c0083048f0020c02cc00830bb30020c010c00830b5f0020c00bc008304270020c245c00830a6d0020c0e2400830b030020c35bc00830cf70020c028411e9002f8311800be0c86002f8059800be00e6002f8363800be0012002f830d800be006a002f8691800be1696002f801780106009a004185f580106154a004180208209a00870aeb0021c1bac008706e90021c2c4400870c8d0021c256c00870c9b0021c0dfc008702610021c19140087061b0021c00d4008709710021c348c008705110021c2d2c0087013d0021c08cc0087017f06bb4003e04aa000f80058003e001a000f84028003e07a2000f81e78003e04a2000f81278003e15de000f84578003e0006000f84148003e0fde000f83f58003e0fce000f83f18003e04a6000f85808003e15fe000f85888003e0022000f812b8003e0706000f847e8003e0e52000f836e8003e0dbe000f83718003e1b5e000f85d28003e0e46000f84048003e0c22000f83a68003e0eca000f83b08003e0ebe000f83b18003e001e0043814e8010e0e16004380138010e0f12004386b08010e0e06004381308010e1256004383d48010e0e360043838f8010e05a60043838e8010e12d6004386588010e124a004385878010e0806004385de8010e19aa004380598010e006a0043844983662001f03d10007c1d8c001f07650007c1d3c001f06e30007c1b74001f0b010007c1f9c001f07b90007c01e4001f000f0021c2c3c00870a450021c188c008700290021c32c4008700b30021c2ecc00870043002fc1c0c00bf02c7002fc354400bf0b03002fc33bc00bf006d047a4010e0e1e004383828010e0802004385818010e034200a48014c1b8c005306e10014c2414005302bb0014c1c4c056d000f85808003e0f72000f803c8003e0ec2000f83b28003e0e9e000f83f38003e0fc6000f852a8003e0532000f838d8003e128e000f85de8003e0f86000f85218003e0ca2000f83878003e0e0a000f83868003e0f7e000f82008003e1aea000f86b78003e1256000f80d08003e0012000f801a835fa001b0b3f0006c24b411f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f83ac8017e0eae005f83aa8017e0032005f80208017e1606005f86b78017e19de005f86878017e00da005f804f8017e1416005f80948017e1b1e005f80078017e00be006386b58018e0a36006380e0820ca00bf037705194003e167e000f84028003e0582000f815d8003e09f6000f80e181402000b03830002c094c000b024f0002c0944000b02550002c2cfc000b08050002c002c000b03cf0002c0f44000b00ed0002c1f9c000b07e30002c1f84000b07df0002c2c34000b06230002c190c000b0b010002c1afc000b06c70002c246c000b02570002c0684000b000f0002c20d4000b00190002c0104000b0b030002c35bc000b00a50002c0144000b005f0002c33bc000b00050031c027c00c7) (ReplayFast.packedGroup 2 0xc707510031c2c7c00c707590031c363c00c5006581508019606ee02dc8031c1d6400c707570031c1d5400c7051b0031c149400c701c10031c06f400c708090031c207c1065005f83f38017e161a005f83118017e0c86005f84528017e1602005f859f8017e100a005f83a88017e163e))))
def a19 : List (Nat × Nat) := [(1,0x33019009f048823c098041), (2,0xc680d406402f01500a304f824411e079024810406002d), (5,0x63406082e415c0a8051822810c04902080c005a00e), (6,0x38809f048823c108041), (7,0x33817e0a304f81bc07402f), (12,0x18d015c0a304f826408203f), (20,0x38a0c105d82a813e093), (23,0x1abcb000a3045021810807d024810407803b01780b405402900e8064024004), (32,0xc105b828c13e099), (33,0xf806683041780a30500274132091), (47,0x31a03e419c0bc05702a014609f04c82440c804902080c005a00e), (49,0x3c019c0ae05181bc0c802f), (50,0x7c83c41820be05e02e0140091)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83a88002e105a000b84048002e10f2000b83f38002e161e000b84528002e161a000b86618002e168e000b80058017e0a12005f80318017e035e005f81188017e00a6005f85818017e057a005f85a48017e168a005f85b68017e0a1a005f81e28017e09ee005f80ff8017e1886005f85d9830f200a706230029c1d5c00a707550029c004c00a70d0d0029c062400a70053002fc20741061000b83638002e167e000b84028002e1602000b82858002e0eb2000b85d08002e1116000b856f8002e101a000b804b8002e0fce000b85868002e0c86000b843c8002e161e000b84528002e1986000b81e88002e0542000b81bb8002e05fa000b86828002e0a0e000b81198002e0016005f80208017e1606005f80288017e05e6005f81788017e12de005f86138017e06fe005f82468017e195a005f801c8017e01ba00d48028c2cfc00a308050028c0ddc00a302a10028c2bac00a308e70028c2e8c00a307570028c1d5400a3096b0028c25a400a303b90028c26b400a302c101874002e0466000b835f8002e084a000b84598002e0076000b81c08002e049a000b806a8002e091a000b806d8002e0c360a1c8000c0014000307e70000c1f8c000307e10000c1f7c00030b0d0000c190c000300030000c095400030b3f0000c2014000308790000c2c3c000302530000c2c0400030cc30000c0f44000307570000c1d54000307510000c1afc000300110000c095c000303830000c1e54000309530000c002c000304250000c014400030b470000c08bc00030001002fc0a8400bf02fd002fc22cc00bf02f3002fc25ac00bf0975002fc0dac1359000182828000607b60001831180006114a000182848000600c6000180ce80006182a000180d7800061a6a000180e48000613fe000186c28000600020b5a8028c095400a30b3f0028c201400a307950028c21e400a307e70028c2c3c00a306230028c094c00a30b010028c0f3c00a303d10028c0ba400a307590028c1bbc00a306eb0028c1b1c00a300110028c0e0c00a3004d0028c1e3c00a305090028c018c00a3019d0028c004c00a30b030028c0af400a307050028c0abc00a30a7b0028c09bc00a3027b0028c0d9400a3095f0028c0d540e65004d81508013606e6004d817e80136066e096a8007c188c001f0b3f0007c0f3c001f06c70007c1afc001f00690007c01b4001f006f0007c33d4001f0d6d0007c209c001f0d1b0007c014413f5000b83aa8002e0ea2000b84a98002e167e000b84028002e0f2a000b85d08002e1116000b84168002e0eb2000b82858002e1012000b82828002e10f2000b83f38002e161e000b84528002e161a000b85808002e1986000b800c8002e0082000b85818002e1ade000b80268002e168e000b80058003e0e3e000f802181232001708a50005c1414001707590005c142c001708090005c1d4400170b3f0005c2e840017088b0005c20b40017004d0005c2d1c001708050005c010400170adf0005c188c001706430005c002c001f000f002fc028400bf005f003cc0f3400f30237003cc35ac00f302a1003cc0bf400f3033704b54003e167e000f84028003e1416000f80948003e00c6000f8007801e606e60a32802fc190c00bf0b3f002fc0f3c00bf03d1002fc0ba400bf0759002fc038400bf006d002fc028400bf00d5002fc33c400bf0039002fc067400bf0507002fc35ac00bf0787002fc0dc400bf031503c6401360c46004d83ab801360eaa004d8117801361892004d841880136103a004d802980136037a004d80d483432001706430005c1c4c0017071f0005c13dc00170b470005c18a4001701290005c1ad40017022f0005c038400170c5b006a4001600060005812a80016167e000584028001610f2000583f380016161e00058586800160c4600058452800160fc6000583f08001604a60005866180016079e000581e88001605d200058127800160d7e00058128800160d8e0005848d8001604ae000581c180016000a000b83898002e05a2000b838f8002e05a6000b838e8002e106e000b802f8002e0f2a000b80048002e106a000b80058013618f20a7c8004c0024009b015f0026c30dc009b004d052d4017e167e005f84028017e10f2005f83f38017e161e005f85868017e0c46005f83218017e114a005f83f18017e0fc2005f85808017e1986005f81e88017e0eb2005f83ab8017e0eaa005f83638017e0d7e005f86828017e0016005f841a8017e15ca005f80048017e1b72005f817e8017e1166005f81798017e12d6005f84b48017e0772005f81df8017e135a005f84fc8017e1822005f86078017e00da005f86b78282a001707e70005c2c34001706230005c190c00170b010005c0064001700410005c2c0c00170d6f0005c33bc001700dd0005c01b4001701290005c13fc001704fd0005c08cc00170039006a400160706000581298001604aa0005800180016167e000584028001610f200058661800160fce000585878001600fa000581278001604a200058005800160fc6000583f080016079e000581e88001605d20005835f800160d8e0005848d8001615de000580088001604ae000580028017e0f2a005f802f801e600f20834803ec1f9c00fb0b0d003ec188c00fb0b01003ec2cfc00fb0805003ec0e8c00fb02bd003ec2c0c00fb0d6f003ec33bc00fb006d003ec282c00fb01290007401e60fce00798586801e600120079859f801e6100a0079843c801e6198600798587801e600be00798311801e60c8600798580801e6079e007981e8801e605d2007983ac801e60eaa007983a8801e60d8e00798032801e612aa00798031801e600f2007d80cf801f6183a007d8009801f6038e007d8581801f61692007d803e802061a0a00818598802060f4e008185fc8146200fb019f003ec2cfc00fb0805003ec0f3400fb036f003ec1e9c00fb0d35028e401e600f2007d81b3801f606de007d81bc801f61b0e007d801d833ca00f30d05003cc33cc00f3003b003cc36e400f30779003cc293c00f30993003cc1d041301) (ReplayFast.packedGroup 3 0x184028000610f2000181e78000607a200018174800060eb200018363800060022000181298000604ae000181c1800060fce0001858080006161e00018586800060c8600018002800060a16000185d08000611160001856f80006101a000180008002e0e1e000b804b8002e00160051838f8014606de005183bc801461212005186828014600be0051817e80146066e0051803280146057a0050802fc1de400bf036f002fc1c3c00bf0759002fc1d5400bf0751002fc1b1c00bf0955002fc2eac00bf0993002fc1d0400bf0733002fc260400bf0355002fc0104185d000b83638002e167e000b84028002e1602000b82858002e0eb2000b85d08002e1116000b856f8002e101a000b804b8002e0e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2330002c04f4000b07590002c2bb4000b08090002c222c000b0adf0002c2cfc000b03cf0002c0f44000b00e90002c2bac000b07570002c1d54000b09ad0002c2d44000b09670002c2dac000b0b630002c0ee4000b02170002c086c000b02210002c35c4000b0ce30002c2cd4000b0ae70002c05f4000b00fb050a4000600060001812a80006167e) (ReplayFast.packedGroup 0 0xb))))
def a20 : List (Nat × Nat) := [(0,0x63406402a014609f048823c098041), (2,0x38b9abc2000fe07883501a00ce05d02c015c0a303e81b00c204f0248104076008), (4,0x3c8124082030014809003a019), (7,0x580097828c11408601e00e006e03001780b40520260100074032012), (38,0x1fa0f10740334182091), (41,0x1d58e2e0a303881b80d804101f00f006e03001780b405200e), (47,0x3f41f60f907803801a80c806082a014609f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39801c801be1942006f860d801be04ee0a5e8005c0f04001706470005c222c00170adf0005c2bb4001707590005c2214001703730005c0dac00170ae90005c2da4001706b50005c2dac001709f10005c087c16c5000585758001611ce000583fa800160fe2000580018001604aa0005859f80016100a0005843c80016079e000581e88001605d2000583ac800160eae000583aa800160ea2000580088001604a60005812b80016070600058661800160002000583f5800160fde0005840a800160fe60005841c8001601d2000584458001615da0005856f80016105a0005840480016000a000b83ca8002e12a6000b83238002e0016006f83c5801be15d2006f835a801be045e006f8037801e6103e00798150801e600f20081817e80206107e0081804080226110a008981b580226135a008985b48022612ea008984238022616d6008981de8022616c6008981108339201030b3f0040c0f3c010303d10040c2bac010308e70040c1fd4010308150040c03a4010307ef0040c20e4010307f30040c2d740103013d0040c0bf4010308050040c0a840103022f0040c0ba4010306bf0040c259c0103096b0040c0efc010302f30040c22cc01030ad90040c01f4010301850040c07dc01030b750040c2974010300390243401f60eb2007d8576801f61012007d859f801f6079e007d81e8801f601d2007d8575801f60eae007d83aa801f60256007d8096801f601fa007d807d801f61062007d8573801f60232081c803cc0a8400f30b3f003cc0f3c00f303d1003cc0ba400f30c79003cc1e1c00f3037b003cc25ac00f302f103c6401be167e006f81e7801be07a2006f8074801be15d6006f83ac801be0ea2006f86c7801be0336006f809f801be13b6006f80e9801be03f6006f866e801be0206006f80a8801be0256006f8097801be0ce20ae68005c1d6400170aed0005c20240017088b0005c2b7c00170b3f0005c0f3c001703d10005c03a4001702e90005c201400170aeb0005c1d440017004d0005c207c00170d8f0005c08dc0017019b0005c04fc001709db0005c074c001701d50005c07ec0017000b0037c20fc00df07870037c0c5400df037503c64002e02b2000b85ae8002e12f6000b85038002e0256000b80968002e0cce000b833682b9a000b0aeb0002c239c000b07f50002c1fac000b08150002c2cfc000b03cf0002c0f44000b02e90002c0954000b08050002c1d64000b06c70002c0044000b02530002c095c000b03830002c00140017006d0005c002c00df005f0037c1c7c00df036f0037c1de41211000b83ac8002e0fd6000b83f78002e0fe6000b85768002e1012000b84458002e15be000b840f8002e0f1e000b81298002e04aa000b859f8002e100a000b843c8002e1986000b81e78002e07a2000b81748002e0eae000b83a88002e0dde000b83768002e0d8e000b86d58002e1286000b8005801be120a006f815d801be0e26006f815b801be1aca006f85a1801be04f2006f8399801be06ce006f81a68258200170aeb0005c1fac001707ef0005c1fcc0017088b0005c1b1c001707590005c095400170b3f0005c20140017006d0005c20fc001708e70005c20e4001707f50005c1fc40017000b0423401b606f20d048005c095400170b3f0005c2014001700c10005c222c00170adf0005c2ba4001707590005c094c001700110005c1d4400170d8f0005c1c3c00170aed0005c2034001703cf0005c0f44001700e90005c21e400170cc30005c0ba400170aeb0005c1d5c001706c70005c0e0c00170b5d0005c00ec001700390005c002c00db0ced0036c1fec00db02c10036c1f2400db003f0036c0d9c00db095f0036c306c00db024d0036c28fc00db07490036c1d1400db026304cb400fe16b2003f8245800fe0912003f8243800fe007e0c4a8005c04fc001702190005c08740017012b0005c041419d5000583a8800160fd6000583f7800160fe60005844580016105a0005856f8001615d600058473800161072000583fa80016102a000583f880016167e000581e78001607a20005817480016100a000583ac800160eae000583aa800160d8e000581508001606ee0005817e800161a0a0005841f80016001600058160800160576000584d680016108e000584b480016077a0005817980016066e000584b78001615d2000581bf8001200170b3f0005c0f3c001703d10005c2bac001708e70005c1fd4001707eb0005c2054001700e90005c1fbc001708390005c1fcc0017088b0005c1d64001706c70005c2014001703770005c34140017083f0005c2d740017013d0005c0bf4001702a10005c1c3c00170adf0005c2dec00170aed0005c03b4001708790005c330c001707f10005c0ba4001707f70005c1d5c001707550005c019400170c1b0005c1c4c0017071f0005c211c00170ae90005c08cc0017000b0036c25a400db03bf0036c26b400db07c90036c01a400db083d0036c03ec00db012b0036c061400db01350036c35c400db00c10036c00ec00db00390036c122c00db04890036c31cc16b100698395801a6069a0069851f8257200a303090028c09a4122d000b85758002e1116000b83ac8002e0d8e000b859f8002e100a000b81bb8002e1a0a000b841f8002e15be000b83878002e00ca000b838f8002e15d2000b81198002e0e26000b837f8002e0542000b860d8002e079e000b81e88002e01d2000b85ae8002e027a000b817e8002e0ea2000b84168002e16f6000b85768002e01da000b843c8002e1986000b81748002e0fee000b83ab8002e0d7e000b81de8002e05e6000b84598002e12de000b81c58002e06fe000b80028002e0f92000b800580146077e0051819f801461326005184b2801460e820051841e8014601f60051809580146030a0051809a801461ae200518060801460072005182458014609120051863982d620017013d0005c259c0017095f0005c2584001703b90005c2944001703c50005c0d34001707910005c20f4001703890005c03ec0017014d0005c2a2c1429) (ReplayFast.packedGroup 3 0xe90037c2bac00df08e70037c20e400df07f30037c2d7400df013d0037c1d4400df088b0037c20b400df07f50037c1fc400df07ed0037c201400df07590037c363c00df023b0037c01f400df01d30015400e6167e003981e7800e607a200398074800e615d600398473800e604aa0039841c800e60fe6003985ae800e6027a00398008800e60ea200398445800e6105a0039856f800e6100a00398385800e60dd600398374800e6053a003984ad800e604c2003984ac800e6077200398646800e60fea003983f8800e60fda003983f4800e60fca00398129800e60f2a00398597800e60c8e003980ac800e6047200398005800e611e600398178800e6066e00398574800e60d6a0039862a800e6012a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39812c800e612b2003981dc800e60eae003983aa800e604a60039812b800e607060039809e800e616ba00398037800e6103e00398192800e60f2a0039801c801e60c8e007980ac801e60472007981df801e60682007984d6801e600fa00798160801e603ee0079816e801e613e20079838f801e60d6a0ae88037c2cfc00df03cf0037c0f4400df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x398416800e615be00398575800e611ce0039812a800e610720039859f800e6079e003981e8800e601d200398402800e60e1600398375800e60dd20039814e800e612b6) (ReplayFast.packedGroup 0 0x398008800e60ea2003983f9800e61116))))))
def a21 : List (Nat × Nat) := [(2,0x6402a014609f048823c098041), (5,0x3ab1c5cd5e101078830415c0a304f82000f206802c015009e041), (28,0x1d58d0e0cd054828c13e0910478184092041), (31,0x2f81700ae05602a014609f04e01f40e206e01f00ec038018), (40,0x3e41ae0b8050027c132094), (52,0x10007f83f01f20ea06f035c17c0ba), (54,0x7c83c81c20cd060827c124091), (62,0x1c5cd5e14e067028c0dc05e028013c09200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35827a800d60a0a00358279800d6084a00358452800d600e60035801a800e6165e0039801c800ee0a0e003b83c3800ee06f6003b84b6800ee07560066801cc095400730b3f001cc20140073070b001cc0a7400730b2f001cc0f0400730795001cc004400730751001cc2e840073088b001cc20b400730adf001cc191400730aeb001cc239c00730ba3001cc1d640073003b001cc057400730239001cc019c00730373001cc0dac00730885001cc2d1c00730b69001cc05dc00730af1001cc02e400730d810485400d604a60035827a800d600060035812a800d6167e00358402800d610f200358279800d600e600358002800d6053a00358646800d6084a003583ac800d60d8e00358036800d600de0035801d8141a001702550005c2cfc001708050005c00140017070b0005c1bac001706e90005c0a740017095b0005c0984001702590005c2564001703b90005c3234001700030005c21e4001703cf0005c0f44001702e90005c093c001706bf0005c0944001706c70005c246c001707590005c0044001702530005c095c001703830005c03b4001700390005c1fbc001707eb0005c1f9c00170b010005c1f8c00170b0f0005c1f84001700730005c20d40017000b001ac2c2c006b0079001ac0204006b0b67001ac01b4006b006f001ac147c006b0063001ac0f7c006b0521001ac0304006b00cd001ac00d4009f07a70027c1244009f01cb0027c1c74009f09d50027c31cc009f004f0044c2c0c01130b050044c0af41a8900818127802060d7e00818128802060d8e0081848d8020604aa0081859f80206100a0081814e80206191a008183f5802060fce008183f1802060fc20081841a802060c8a00818129802061602008181e78020607a200818074802060e1600818375802060dd2008184ac802060772008185778020615d6008183a8802060022008183ca80206165e008180af8020600ce008181e68020606e6008181bd8020606d60081841f8020619b60081856e8020615ee008182918020616d2008184f88020618460081857880206160a0081810f82e5a00cf02550033c2cfc00cf08050033c1c2c00cf029d0033c2cbc00cf07950033c093c00cf06bf0033c094400cf06c70033c246c00cf0c8d0033c1fac00cf07e70033c1f8c00cf07e10033c20d400cf08790033c2c3c00cf08a50033c1bac00cf06e90033c256c00cf02610033c096400cf037f0033c004400cf07510033c2c7c00cf02530033c095c00cf03830033c020400cf0c1b0033c019c01130035041b40206167e00818402802060e16008181e78020607a200818174802060eae008183aa8020605820081813b80206058e008184d68020611e60081817880206066e00818463802060f160b408033c191400cf07eb0033c2c0400cf07e70033c2c3c00cf00730033c1f8c00cf07e10033c1d5c00cf07550033c0b7400cf0c1b0033c1c4c00cf071f0033c20dc00cf0b050033c296c00cf0bb30033c02cc00cf00d90033c019c010309d70040c0354010309d50040c1a740103022f0040c06f401030ae90419401e6049e0079835f801e604a200798363801e612360079812a801e6167e00798402801e6053a00798646801e6106a00798322801e6079e007981e8801e601d200798385801e60dd600798374801e612b6007981bf801e612b2007981dc801e604ae0079801d801e6027a00798037801e60f2a00798597801e6047200798695801e61ae6007980bb801e615be007985a8801e60582007981b5801e200df02550037c2cfc00df08050037c0a7400df0c8d0037c1c2c00df02570037c2d9c00df0db90037c1c7c00df036f0037c1de400df02dd0037c2d0400df0277066c4002e167e000b84028002e053a000b86468002e0fce000b83f18002e0fc2000b841a8002e0c8a000b85808002e10f2000b85878002e00e6000b84528002e0e16000b83758002e0dd2000b84ac8002e0772000b85758002e11ce000b83fa8002e0fe2000b83f68002e0eaa000b83a88002e1116000b856f8002e105a000b80378002e0076000b80058020612ae0081840f8020600c6008186dc802060476008180a4802060e3e008181b78020600560081801e80206039e00d48005c2cfc001708050005c0a7400170c8d0005c1f9c001707e30005c1f84001708350005c00ec0017015b0005c222c00170adf0005c2bb4001706450005c2c04001703cf0005c0f44001700e90005c1c2c001706eb0005c1ba4001709590005c0ee400170aeb0005c1d64001703c10005c0c94001707950005c08e4001700810005c01e4001708850005c0dcc0017036b0005c002c01130ba90044c2bc40113090b0044c2ba401130b690044c13ec0113021505cb402060472008184458020615be008185758020607460081816080206057a0081806a8020616a20081858180206042a008185d48020615e2008180ed827aa00f30b3f003cc0f3c00f302dd003cc306c00f3071f003cc20dc00f30ab10574401be15d6006f85bd801be15da006f8445801be053a006f8646801be0fce006f83f1801be0fc2006f841a801be1602006f843c801be161e006f8039801be167e006f81e7801be07a2006f8076801be0e16006f8375801be0dd2006f84ad801be06fe006f8174801be0eb2006f8363801be107e006f83c3801be185a006f83ca801be165e006f80af801be06f6006f84b6801be1376006f83c6801be130a006f841b801be05e2006f863e801be14b6006f84b4801be1606006f86ba801be00ce006f81df831ca00730255001cc2cfc00730805001cc1c2c007306eb001cc1ba40073029d001cc256c00730261001cc3234007303cf001cc0f44007302e9001cc2bac00730759001cc1d5c00730755001cc1b1c00730253001cc095c007307f3001cc222c007300390037c20fc00df07870037c30b400df0b2f0037c0dec00df096d0037c26ec00df078d0037c261400df07410037c0c5400df02f10037c1e2c00df09690037c2d0400df09ad0037c1c4c00df02c70037c29dc12b9) (ReplayFast.packedGroup 0 0xb812b8002e0016003585d1800d60a16))
def a22 : List (Nat × Nat) := [(5,0x75635807141a80d006703341900c105c02c015c0ac054828c13e098048823c098041), (51,0x32e04001f00cd054828c13e091047816009e041), (60,0x5a806682a414609f048823c0c204f0260124082030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1760 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1760 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1760 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1760 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1760 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1760 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1760 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1760 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1760 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1760 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1760 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1760 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1760 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1760 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1760 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1760 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1760 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1760 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1760 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1760 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1760 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1760 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1760 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1760 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1760 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1760 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1760 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1760 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1760 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1760 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1760 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1760 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1760 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1760 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1760 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1760 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1760 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1760 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1760 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1760 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1760 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1760 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1760 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1760 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1760 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1760 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1760 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1760 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1760 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1760 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1760 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1760 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1760 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1760 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1760 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1760 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1760 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1760 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1760 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1760 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1760 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1760 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1760 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1760 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1760 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1760 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1760 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1760 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1760 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1760 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1760 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1760 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1760 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1760 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1760 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1760 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1760 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1760 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1760 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1760 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1760 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1760 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1760 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1760 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1760 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1760 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1760 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1760 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1760 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1760 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1760 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1760 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1760 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1760 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1760 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1760 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1760 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1760 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1760 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1760 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1760 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1760 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1760 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1760 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1760 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1760 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1760 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1760 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1760 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1760 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1760 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1760 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1760 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1760 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1760 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1760 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1760 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1760 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1760 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1760 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1760 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1760 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1760 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1760 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1760 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1760 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1760 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1760 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1760 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1760 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1760 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1760 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1760 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1760 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1760 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1760 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 41, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1760 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8745) : outRef i%2≠0 → outRef i/2<1760 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8745 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8745 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8745 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8745 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8745 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8745 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8745 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8745 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8745 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8745 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8745 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8745 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8745 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8745 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8745 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8745 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8745 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8745 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8745 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8745 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8745 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8745 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8745 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8745 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8745 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8745 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8745 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 32, newAt (1728+i.val)<8745 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1760) : newAt i<8745 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_24 : i<1536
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
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
