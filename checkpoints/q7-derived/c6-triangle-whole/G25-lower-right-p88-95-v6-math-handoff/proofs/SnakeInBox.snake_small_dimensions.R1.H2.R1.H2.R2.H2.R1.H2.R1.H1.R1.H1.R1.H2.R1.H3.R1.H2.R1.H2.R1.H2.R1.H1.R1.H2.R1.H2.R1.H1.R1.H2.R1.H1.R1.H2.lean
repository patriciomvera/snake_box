import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3c6c2983c6a29c05dc17637941753778ddc05c8ddb1638903153ca9715ac8c4230c5382eb4575235c53e29d056022ca29b89ac76e1dce28589a89710a2896d25a828789a4222087877605a07681d9c1670f5c3ee056827209c03e00f643d8054426c0cac3170c5820f08381470510143 else (if page < 2 then 0x3271144322928f4e3cc9044c13cc32491334e20bc04288bbd4270bc842c4bba4924bbf42853292f090a848d62d78a8228b89c0f042550f2b25f097a8b5a29f89bc73a370074f37a85cd3b3c5ad3f705ba3ac85bf3aea2d58b1a29e8a2626e379a2c58a7628889b429c3c8c29b3c78299 else 0x3fb8fed3fe95db3fe55da3fe15d93ba8ee93bc956b5e44eef3bb97a98a90bd82fa8bec2f5cab12ac15d12abd5cf248092a247d563249c5dd178155817795c757183d50ce43385390337538033608c817f540c106538c10353694d88bd62ed8b8e2d88b262ae8a8628c89c4c1130490ed)) else (if page < 5 then (if page < 4 then 0x5daa3548d4e3518cc23068bd22ea8b822d08ada2a889e53e65c923528d423058bee2f38ba62df8b3e2a789e134d4d0534c4d457035f2634f8c122f28ba22de8b3a2a65bca2c44971254496d6d849797af8c0e2f18b9e2dd8b362a58a422768cd50c343010c1430965f59697ac59717c6 else 0x4825220484120a706dc007dfdbfe7f29f6c6fe5c127fcdf737dc9fc26cd9b2f6cb9b336cc9b2c6cb5b317cf1ac17ea1fa06939f9f67c9f1767c5f137cd5bdc76c5e1d6ef5d906e91e527695ba76ca9dec7551aa368d1b1a6c55aae6aad9e2677194d51fd4805d9548452057665215488) else (if page < 6 then 0x70a217570a9c248519c2785ba1945891615586d61859e611c6b2611a846611885699fd67f2115844e11267ea10e843612953e14f67a1d45952ed4af52f54b052e14bf52c54b953014b252e94bc52f9e628135e717ff5e638139e687fda09779adffa81320984c0130e4c193017ebe04f else 0x3584cba2fc0abc261092e1ac45e9103433d08ea0fc83f60fe840e0ff840a1f784120db83721ed83761e2878e1e588820b382ca0b588760548842008803600e887dfdb7f8e1867f8a1857f862187e3df8e855df9485561a07aca1e079ee19378ca17b78dddd4853e14d70b1c267096149))) else (if page < 10 then (if page < 8 then 0x27889d126b0898224c88f2220870213082920508051f787cb140050f141c42e10b45191458512143850613c44de12b447b11a044e10d946c84294cb61ed86d6191850613583260b58125f957d75f297bd5ec176d5c9d7125bcd696577156d4fb539c4a81176439cffd3cc8ef337d4da9 else (if page < 9 then 0x56ed54c551953e54b143c50dd42b505940047b51e947951e147711c346bd1a341fd07b41c906b418104e40dd0294030fb73ec8fae3e90f8e3de8f6e3d50f433574d5b35606a534b0d1a3438b852dfcb7b2dd4b672d68b462c60b072b3ca5a2954a512930a4628e4a2f2898a1828289ef else 0x48c071e36a07154e6871a368cda24a2118b36851884614d9f3664d11339470b0a3016c055c149050a39a8e48fad3ee4fa93e8cf6d38258535fed7f75fcd7ee5ce95ae4ba92dd47b91ea477508041b0fa53d54e83291c883214488a20a983c60d981a5fe97f65fc97ed581560157f95f4)) else (if page < 12 then (if page < 11 then 0x8121d197c8e0c87c7e08674c1f1e81f5f167b95edb7b41ecf63d9d2473a9c8971d5c7472a5a4b68ed978658d90c63d182a606d8173cc17c73cb8df337c94eb53a97ab5e4c98326096ff56109815bf47885b587875b4d6d11c716ba2ab0aa54e38aaa3f8d31c4c6890f4a389173b71232 else 0x8515ebf31c13b6445542250bd48374fdef37bb60f3555e2327ec1fb4859e21b7eca16588662177d31f4b84e220d882a2087c82124848decc7bddef67bd620b7bd220087f212184821b071add077409d018715d0063354c878960c378adfd178a1fce824ddcb7e19dbe8201dca7e15f81) else (if page < 13 then 0x8e123838e0a3818e0237f8dfa37d8dea3788dde3758dce36e8da235c8d5431161bd3231609dc27021ecb7b35dc173c5b0673f999a480585a07c0ca6733d49481a14a972220cc740dcfc61c21838551493619985973399275254e963079b877230c0c73fdca672b9c1372d5d0872d1f27 else 0x686c011003c6ed5a0d4fe4da117a460d1244484d9648990853ef894231f17cd51a0ce23384b9b1af58275b4162b29a08a55e817a75e3578c5be16f7570c02c00257e8601d7c25f057c000d555060fd846605181360560e5588e0914c5604648ad86b618a38c8e2e38a8e223878e1a385)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x8050c9e600184b506987169bd87373edb1d7e41cf66761cf5575857a5de5aa68e418d23a88a6a229d9e175c9f77621dc847295ff76c2d88d00d98885db9f2848e02db624601060e20d941e0f07338d0cf171d10c4dd4cbd3440bc74ee57b46ff638e595cbdb431d0f749c10bf7b29a19 else (if page < 16 then 0x61f60d1834a0d46bb5aee66ca13e7d6987c7eeda946a45a907c2188f7f05fbc7ee9c997ec5b9083e9a93877dd486f5d85b2e55b1174281fc61302dc8e5d25a24b14aa417577573f50644dd98045dc58415dcc04935e926d7a3588243384b27661c6c71a5ec082e13604a09ec17128ec7 else 0x6d41b20b5019170612906705fd76bc5d1264a1fe77a7619d6d3da727fa21f482f59296499b5d66d19bd66e99b37cc1a8f7e6db5f6a821c881f207781d570583421e8835e0c182f9d7866741e15b81e076c0df29867a01979203067a81e9967259906625a616631e9b806a01d806e074)) else (if page < 19 then (if page < 18 then 0x4d19280665d9b906fd1c804b9b846a2e044810d93c64f9a12684da1764fe042823608c86b967d3041cb922b0aa71b3c6b77050aa20a5c28035f5ce37a45add411951749f93ba4dfc3ac31bd67e359cd7c0be01dc07642fd49e92814ec93b30dc4381446d11744603690edc1a106242b1 else 0x14898836f99efa5a75edd7c1d9b04de5ef976482da4145c984a4d065428d1f7619c9562ced2066851ce92e5017901d554e6009c82721dc7f7fc1c440d00ea053060cb2489d4436e01c14d28fce0b746d30b381df22b9276372cf121b5d3373fa933176a121d8049f8b5dc98747cc60eb) else (if page < 20 then 0x5491525228c5ca16585c817c8e16359239517e923a0b402ef48697775965d1336ed8238e605315dbdb5b796c2b07b79eef0cd5b5a805430978441907ba1ef852720584d11be54d141857a6a07045d5ed75e7d69f57aa1ac404578e5714fc03a6d62d5ae16f951a931448a108755497a1 else 0x491cea60d883870b7c3c20e54b9f4ce01dd705c9154974ea758685835d64bc9298809d703d0fc23b088923457a22f28056789db0015c8f9162b08f56e71e6058f5ebe62f9c2d491599244fcdbc7ed4a9f1b9c1944dcca653a8c6d637b8ded3cb05242a28f485d813a37c197867424dfb))) else (if page < 24 then (if page < 22 then 0x1b3037b296caf63ed8b8a205453c2274b3680588e36fa14768104ef81c8cea822d81e4701c8aa61557fd114846b10e47cf26707b376e90825fe50435a68e9566b5bac71f1f2438e218014858032e5ca663595ef26fac364016874d63243aa36b43c40aa931f17bc2813000d764c99327 else (if page < 23 then 0x819d8cb6d5992a527d48d0e3177c0d20ef430541ab07802b6617c3460db926e0bec6b90668db21cf01af06b42680cf923b0648db735a834415848a935ac2b80dd1ebc3f49d8172e8eff0b9cbc4799873e05c0b745ce056e15505a209f0d71710c2ee4cc07500a0d0bc48b92581b608b7 else 0x7d84c0e0ef517830ad77e53b57800c11ade1b7531d35e17db0c142f743f8ec830294a64f8563e4f3d77f37d8ea16c3dfc45aa93d14f2d4b60bb4c2843e88d3303cc293021f784335e866f4cc1780f0bfd6c3565357adc1551ca1400d1dcb6432c5452fdcbf82ff9c1d2c654ad3b0c1e8)) else (if page < 26 then (if page < 25 then 0x4e50be26d083450d25cd701d82eb2f49b4547f56ca0e19bd66ea5c0c0b00aa6059a17e06942f60add4ae329dcb77a25c9f43550c43ccc39b51bdb6d4359bd54f39ca251d1ec70ea1bec5fa410c5e24f3545f8367818dbee17ccc2a43c178a4844c26019839c0ec4c030d61f6343a1ed3 else 0x3704ed05df5b7a6b61cd9237d8017bf0ca87c2d14f6bb0ed44519ce04568ed1454873426fd127206dce17235b967d9148f32751457c3d392454430a451c0a32ebd2af73cdc764be400047d563a0d3d3ac72fccc801454a36e51b8172800680b0c0716decba472e1ce849c54773ac5473) else (if page < 27 then 0x1f92460ee42020d8073f5ca90a7068c5a972b1cc873b520701e43783fed2f66e49b825e74ecb4bf92f26fbd0e4881d5f32700ba82f44abe442c5c949652fc73b967f1b2010b22d13933b693034f712e74f58bcc4da50ef4f6527b3b4d8402285f0e7de91566b58fbc7c11b4b3b49162 else 0x8e745bd17650d0176006a17085c157c961157c109d0c8c2ba0aedb916ba03c3427de8f427a03d3709cf472150b848e56cb59412f7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8fb63ed07b0bb90b0e3ed42fdab70724093025073f53850e58834d9553888d91810ab28fb54af456c0838fb47dd077e0646a4834b219c8c223313532288c1533154c42f451fc2f288f245c4cac51c005b74c14b10000073730d3bf51b989e622406d52c0bb8538c2c8441ca3902014a3 else (if page < 2 then 0x70c4cc3408085d857db491108cb131fd11063ba04e1db4dd56534c2e8fb48dc7185be04fc53544c823ed2f95fbf750921d5275c48446d7b95ef532333585f8531618b3781f57514055f73d0c262d305da6f7c8db73d63ed3c54a2474b56b04c98ecf45c1ab14aec9258fb63ed2c85cf9 else 0x8fb510e8fb63ed8fb4f0b8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed29aa3ed8fb63ed8fb63ed8fb5bde8fb63ed01fc5618fb521416b14be6e917b3142d4e96d55cf15931052723d9008fb49928fb5671497dedd23e97a866311d38fb63ed8fb63ed8fb63ed61d4ff380423ed)) else (if page < 5 then (if page < 4 then 0x8fb63ed8fb63ed0b063ed8fb63ed8fb63ed8fb63ed2f823ed53823ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed32e63ed8fb63ed8fb63ed8fb63ed8fb63ed2f263ed8fb44618fb63ed8fb63ed8fb63ed30500a68fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed13fe3ed596e3ed8fb63ed6d6e3ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed53763ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed0bfe3ed) else (if page < 6 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb5b248fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed47263ed8fb63ed62c63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb48ee8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed))) else (if page < 10 then (if page < 8 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed53723ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else (if page < 9 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb535a8fb63ed0eee3ed8fb63ed8fb63ed8fb43878fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed)) else (if page < 12 then (if page < 11 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed) else (if page < 13 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else (if page < 16 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed)) else (if page < 19 then (if page < 18 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed) else (if page < 20 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb406a8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed))) else (if page < 24 then (if page < 22 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb50348fb63ed8fb63ed8fb63ed8fb63ed else (if page < 23 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed0f223ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed)) else (if page < 26 then (if page < 25 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed) else (if page < 27 then 0x8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed else 0x23ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed8fb63ed)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1ac05e02d015de02d015802fb01780b40572908ee701b809c00f9c05e027003e701b80bc04fb80bc04e007ce037014809f380bc052027bc052027003ee02f014809f08104042011c2041010806608084032011c204101080760808403a011c202100e80660808403a0198403a019008e1020808403f0404201f008c1010807c0330807c0320118202100f8076100f80740230807c03a0198f84763e111fc03e01b00bdf010807c02f1d08cc742236c07601f00df601f00d802ed80ec03a01bec03e01d00dfc03a01b005c6422364042019004c201900b8026b80dc03e017dc032017003d700f806402fb807c032017f806402e0078403e011007cf017807c01f3c05e00f003cf017803c0173c03e00f005cf017804401f3c03e011007de01f008803e7804401e0079e011007802e680b403a00d9a01d0088036d00e804401b24032011004d20190088026900c802400f48044012007c8044012007,0xad50aa70a7a0a4d0a370a0909db09ad09800952092408f708ca089c086e0840081207e407b60788075b072d06ff06d106a406760649061c060605f005c30595057f0569053b050e04e004b3048704710443041603e803bb038d03600334030702d902ab027d024f022101f301c60198016a013c010e00e100b300860059002c0000) else (if page < 2 then (0x182081020808704102041018e08104062021c104081040738208102080f70408203d010e0810407a031c1040810407f8204101f80870408203f018e0810407e03dfe03f01b807ff80fc06e02ffc07603700ffe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612d9d8476761199d8446740ba03d00f807803b01900aa740ba03d00f807803b019006aec0f603b015fb01f80ec037f80ec06601b9b84b66e11d9b84466c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005bb80fc06e027e20410188047881040620298203101480478810406202d820310168046080c405a029820310178046080c405e0299784b65e1299784765e119978447780fc05e0279684a65a11d9684665a111d602f015802f580ec05e02bec05e02b005eb01d80b4057d80b405600b,0xb150ae60ab70a880a590a2a09fb09cc099d096e093f091008e208b40887085a082c07fe07d007a207740746071806ea06bc068e06780662064c063605d2056e053f051104e404ce04b804a2043e03da03760348031a02ec02be029002620234020601d801c201ac01960180016a013c0126011000fa00e400b60088005b002d0000) else (0x1f40da04d016f1036813405bf40e206d016fd03881b409bf40da06b016fd03681ac09bc40da06b016f103681ac09be40d2049014f10348124053e40e2069014f903881a4093e40e2069032f9034819c053c40d2067014f903881a40cf6108eff02f813c03ffc0be05700fff02f816c03f840be04f00ffd02e813403b840ba04d00efd030817409b740b604d00efd02e816c09be40b204900cf90308164033840b204900cf90308164093e40b205700cf10288124023c40a204d008e1028813c0934409e04d008f1028813c09b840a204f026d3819c06e02f014009e04a0076d026811401b7409a045006ed02e813408b4409a045006dd028813408b34096045006d902481140139c0ae047003e7027812408f8a04d0228017140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030,0xb6d0b3f0b110ae30ab50a870a590a2b09fd09cf09a109730945091708e908bb088d08770849081b07ed07bf079107630735070706d906ab067d064f062105f305c505970569053b050d04df047b044d041f03f103c3039503670339030b02dd02ae027f0250022101f201dc01c601b0019a0184016e01580142012c00c800640000))) else (if page < 5 then (if page < 4 then (0x4081fc0fa061bf85f6fe179bf85c6fe14fbf8506fe137bf84befe12dbf84a6fe11fbf8476fe111fe07703780fe040fe07702fdf42f37d0b8df42837d09ddf426f7d097df425b7d094df423b7d088ff03d81ac077f40f605b01dfd03d81ac077fc0fa07b01dff03e81ec0b7fc0fa07b035de42e3790a0de426f79097de425b79094de423b0207903b8166ee127fe07703380dfc81dc0ae037f207703380dfc81dc0ce057fe07903b80dff81e40ee067b88506e2137b884bee212db884a6e211db88466e2111b78547f81bc09e02fde06702780bf781ac09e02fe206f02780bff81c40de04fe206f033813ff81c40de067e206f035813ff81c40de06b,0x7db07ac07960780076a0754073e0728071206fc06e606d006ba06a4067606470631061b060505ef05d905c305ad05970581056b053d050f04e104b3048504570441042b041503ff03e903d303bd038e0378034a031c02ee02c002920264024e02380222020c01f601e001ca01b4019e01700142011400e600b8008a005c002e0000) else (0xbe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036f106082c4123e20b10548247c41820b1054e082c4152091f106082c415be20b105682a6c415a0a9048f882c415e091f106082c415fe20b105782a7041620af054e082c415e0adef05f82bc11fde0af053823efc15e0a7047f782bc15608fbf05782ac11f5e0ab053823ec415e0a7047d882bc15608fb105782ac14f620ad0528237ac1760af055f582bc15a0abaf05682ac117760af05682afa41520a5044f482c41520a5b10548294113620a90538296dc15e0a9053f08304142091e10608284133c20c105082770414209d048f0828413a099a104e8264123c20c1050827f0414209f04cd0827c132091df05f827c11fb60bb04e826f5c16e09904bd8824411e08dcf057823c1179e0af048823ebc13e091047d882b412208dcd04e824411b920a90488226a4132091044d482641120878103c81c40830207d0388106040fa071030c081f40f20418103f81c40830207f0388186040fe079020c081fc0fa041,0xc5c0c060bb00b5a0b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xe10688334123e20e10688337841a20cf048e8833c192091e1068833c193a20cf0668247841a20cf066ff83bc1be0cfee06f034019e0ca063013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef067832c09fda0dd06683174419a0c5046f6834419a0c5dd068833418bda0cd06583176c19e0cd065f4832418a089d90648314113d20d90648317a41a20c9062ec83441920c5c90638314113d20c90638317641920c7062f3833c1920c7d5066831408baa0c90628116000c105f02f01700b00504001820be05e02e0140040808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c40830106082fc083820bf05081070417e0b1020e082fc172041c105f82f40837e0bb057827ffc17e0bb05bff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ffe0fb05f82eef81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebec17e0bb055ff83dc17e0b7,0xd4c0d1d0cee0cbf0c900c610c320c030bd40b7e0b280ad20a7c0a4d0a1e09ef09c0099109620933090408d508a608770848081907ea07bb078c075d072e06d706800650062105f105c2059305630534050504d504a604770448041903ea03bb038c035d032e02ff02d002a102720243021401e501b60160010a00b4005e002f0000) else (0xa3011d080867c03f3a01d9b00dcc80664c027220118f007c68036240130107883841830107c83841830107e83841830107e83e41830107f83841830107f83c41830107f83c41c30107f83e4183fe0ef06f82fffc1ee0df05fff83dc1de0dfff07d837c17ffa0f50768377f41f60ed06efe83ec1ea0ddfd07d83d41dbfe0fb07582eff41f60eb05dff83f41f60bbff07e83ec1d7fe0f706b82dfc41de0ed074ff83bc19e0afff07783ac15ffe0f107782be020fd07883b7f41da0cd056fe83c41da0adfd07883b419bfa0ed07582b7f41da0eb066f883b41d60adfd07883b41d7f20e906482a7c41d20c9054fc83c41d20c9f9074839c153e20e90738327841be0d9068f0837c1ba0a18083841be0dde106f833c13ffe0e106f833f841ba0cd04efe83841ba0cde106e836c13bf20d90648267e41c20d9064f083641ae0c9f10708344123e20d10648247841a20c9048f883841a20c9,0xaac0a970a820a6d0a580a430a2e0a190a0409ef09da09c5099509650935090508d508a508750845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f604c704980469043a040b03dc03ad037e034f032002f102c2029302640234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0xae04e024c05c01cac04e024c05801c9c049808c039f809804981f0031f009804981e0031300930398063c01300930380063381300930270063001300930200062d813009301b0062b81300930170062b013009301600626012602300c4f026012601e00c7802400e60700085182400e6010f005182400e0010cc04c024009801800864026012004800c0043f812609003f0043f012609003e0043e012609003c00424c12007300878024c12007000867024c12004e00864024c12004800857024c12002e0084982400460109e049824003c0109c0498240038010980498240030010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfc2061df02fee8177640b3a2051cd026e48126fc07f7a03db901cd880c6bc05f5a02dab015d480a69c04f4a025,0x9fc09c009840955091908dd08ae0872083607fa07be07820746071706db069f0670063405eb05a20566052a04ee04bf04830447040b03cf03a00364032802ec02a3028d02770261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x7e033012607c0267f032012607e0247c032012607802478032012607002467032012604e0247f030012607e0207e030012607c02060024c0e6040e0060024c0c0040cc060024c098040fe05b024c0fc036fc05b024c0f8036f805b024c0f0036b604981cc06de00b604981c006d9c0b6049813806d900b6049812006d800b6049810006dfc0ae04981f805df80ae04981f005d5c09303980bbc015c09303800bb8015c09303000bb3815c09302700bb2015c09302400bb0015c09302000bad815c09301b00bbf815809303f00b3f015809303e00b3e015809303c00b3c015809303800b33815809302700b32015809302400b30015809302000b2d815809301b00b2b815809301700b3f812607e011fe024c0f8023f804981e0047e00a3038004f00126040011db024c06c023ae04980b8047f809e04981f003df009e04981e003d3c093039807bc013c093038007b8013c093030007b3813c093027007b2013c093024007ad813c09301b007ab813c093017007a7812602300f7f027012607e00e7e027012607c00e7c027012607800e4e024c0e601cf004e024c0e001ce004e024c0c001cce04e024c09c01ccc04e024c09801cc804e024c09001cc004e024c08001cb604e024c06c01c,0xe570e1b0ddf0da30d670d2b0cef0cb30c840c480c0c0bd00b940b580b290aed0ab10a750a3909fd09c109920956091a08de08a20866082a07ee07b20776073a06fe06c20686064a060e05df05b005810552052304f404c50489044d041e03e203a6036a032e02f202b60287024b020f01d301a40168012c00f000b40078003c0000) else (0x8203901bf500af5012ca015ea03df402be80979012fa039ea033cc04be80cfb01b80cf280b404b680a404b9808e7011f4032015ac03600b9c02e0079c01e0079c012007f004801fa01cb7761b67f81f00ac03f01e0059fc0f305601f8059fc0ac03f01cc059fc0f005601f80e002cfe06002b00fc0400167f02b015007e01600a3f81f80a303f01f3f81e00a303f01c3f01e00a303e01c3e01e00a303c01c3c01460730387803801460700307803301460700267f02e814607e01d7802e814607001d7f02d814607e01b7e02d814607c01b7802d814607001b7f02b814607e0177802b81460700177802b01460700165b02b01460360167802a014607001478028c13807000e7802600e607000c66032013004c0240063c01460980380062d814609801b0063f81f009303f01e3f01f009303e01e3e0126078039ff03c012607e0387e03c012607c0387c03c012607803878024c0e6070fe067024c0fc04efc067024c0f804ef8067024c0f004ef0067024c0e004e,0xba80b870b730b5f0b4c0b380b250b120aff0aec0ad80ac50ab20a920a710a510a3e0a2b0a0c09ec09cc09ac098c096e0956093e08f508b9087d083407eb07a20766072a06ee06b206830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02f202b6027a023e020201d30197015b011f00f000b40078003c0000))) else (if page < 12 then (if page < 11 then (0x3041720b7f405e02e01640a404a7a8297d417b7a0a5f505cdc8256e414b7a0b9ad0548296cc147560a3a7051d2828e7412a0859d04c8256cc1273609397049ca824e8c1274608b93045d1821e4c10f4608593042fd03c81d7d81cfb81cfd81ac057ec0de06bda06b015f7033809f7819c04fb40ca045d2065022eb033eb032fb02d806ef816c037ec0be05bbe05b025dd02d806fd81740b77c0ae017ee05f02bd902b805fb81640af7c0b2057b205500add02c8157e80f403be80b403bf408203d8203d00ec101e80b7e80f40770407a03be4052019f204101cc101c8066080e4053e4072037,0x72e070c06c306ae06990684066f065a06450630060e05f905e405cf05ba059805760561054c05370522050d04f804e304ce04b904a4048f046e045a04460425040403e303c203a10380035f034b0337031602f502d402b3029202710250022f020e01ed01cc01ab018a016901490128010700e600c500a400840063004200210000) else (0x38a0cd064f903bc1c80cf057828ac008003081780b80500105f810007f03d01d80bc03eb802000e206c0340140061e00c004502181080700207c030011408604201e0081f00c105181e0083bc0be050027c134096fc07c03d41a80a3d506282f01700a3e106f03701b00d0060f1409a049fd07c83d7ac1960abfb07582afec1d60cbfb07783afb41d60abed075832fec1da0ebef07683afdc1ce0a7ef073829fbc1ce0c7f7077839fdc1d20e7ef074839f9418a0a5ed0728317a41ca0c5f207503981c80a2f3051f5828f9c147d60e7e5051f583979c1cbba0d5062ec835418bba0d906af903681ac0d404979824f6c127ae093f306bea824f901a80cc0640314109c80d40660314108044bd0568277f41820bdc105e82770417a0adbd05d8276f41760adc105e82efe4172099f905c82a6e4152099f906082e704172099c105c82a6e416e0a9,0xa320a0f09c6096f091808c1086b081507d907900754071806cf06ac068a066806460624060205e005be059c057a05580536051404f204d004ae048c046a0448040c03f703e203cd03b803a3038e037903570335031302d702c202ad02980283026e022501dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 13 then (0x6342fcdfa2e9df82e8dd02d4da82c0da62bfcea261cc224dc9a22fc9622dc5e21bc5a219c361fdff43d3f28747a60c96fa169da408c0064eb0800202fc08003f81f40dc05e01f00ee80080038810407c03c01c008002300070830417c0bc0580267c419e0be05782a8123fe0f2077839019e0a2ff07903c41de0e40517883841820be05e02c0133ca0c505e02e0127dc0be05802bc14c08efc0700374198093f806402e01320930447382f81700b704980db8a0fc072824c0f92805702b015009303400dc0600089e04e0260126041010c001fe0fa072037817c0b7055824ff81f00f004982040830007c83d01ce0e106482e3c41820bb058824c083f20e106082641270007f83d81ce0e106782fbfc1e20ef072024e000f807083781b80d0064024f941760a804982078a0e5066f141ca0c9fc07c03c0126081020f141fc0cc064024c0fdc507e033019009303e7502b81580ab049e7027812008f045021bf81f80f804982040835009301450018008002080f8060020dc05e0274126091fd070827c13a093a0030010004101e00e005e020f1077839019e093ff070830413e093c505602a014a0938003841820be05e02e015e091ef05882a014e093aa8093e605702a014e093f507402c01520a6,0xe770e5f0e470e2f0e170dff0de70dcf0db70d9f0d870d6f0d570d3f0d280d110cfa0ce30cbf0c9a0c360bc50b6e0b250adc0a930a3d0a0109b8097c093308ea08ad083c07f30782073906e20699065d060605ca0566052a050704e4049b0451040703cb03820339031702c00284024801e401a8016c013000cc00900078003c0000) else (0xea06d033019608ae406a03301900440120050018009c80b405602a008802400a00300125a07401e00e006402400a4321fa83400a1fa0f2c18c046f4874e0be05e00f8079d10ddc1700b201c00cba61be82c8065be0d4c160030dd869a0b00186a432905200931b17e416c036c6c5f905700bafd174415802cca05fa0a004d0080035920bec14002098049707601b32f18d4180040ba45a9051008ae8169c144022ba05a704f007afc04b025002c0149d44c107a01d36c1b0c1ac056d60687067013ad415fc13801cb5057f04c0063a01c541d40e6035019b961c5c1cc066e5870307201938b1bb41c8064e046d906d016b761b0c1b405ad606870660132c002481140860420048014006002580048022810c084008002800c004ed473f07903c00e4070eac74107801c3ab1cb41d406ae8071707501ab9f1c541d406aafc08a043021001400600268832e8320091da41fc0f803f01e3b583e00f1da8e820f203976839f83c80e5d5c1e4072e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807cd60689d5c687d1065fd0c65dcbc637cb8635c6c5fb,0xcec0cb00c410bd20b7b0b490b180acd0a820a510a2009ef09be098c095a092808dd08ac087a0848081607e407b207740742071006de06ac067a062e05fc05ca0598056605340502048f041c03d0039e036c033a030802af027d023e021901e701b50190016d014a0134011e010800f200cd00a80090007800600048003000180000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x8003c41dc0e506282c2701300930480104043c507803301900930387f030012608103cf141800930328103f41e20e4068033c160093040fe033017809d0498233e01e00e0060024c103c4072033018a093ce057027812608f8003c41dc0ec06802a7bc1d60be05e02ec127f20e106c824c120089ed07582f81780bb049f140ca04da001e40e204101d807c023d00dda06a0330193301580930480237811ac7c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a604c0063901a80cc06282a41220898003e01c20dc06a03401900a004c7883b416e0af054f703b41cc0e405f02c015e0a60510218109010708374170099049f083741a20be04f824f3817e0b7057f702f81600af055023b30138090046822810955001400600268033014009c04882381140880427983c00e006a03301933c17c0b005782a814dfc0fa0790278134076037bc03b01b807c03a0190066803201600a8050026012208c0427883b01d00e10680304161dac2020c103e01e3880c105ffc03681ac0d405701e005d2f03f81b80d806b02500ec055bb01fe0f206f835019e022eac70303881bc0c802fb802000e206e0358134060011b802000e206e03401340617c04001f40e806c02e00f3f01c80de06a033019009c02e0114b80dc03e01800bc0477e04001fc0fa06e02f00ec03f7e04001fc0e606e01f75638183900f207103501a7941920b805802a4123bb0d5fd58e060e403f81bc0c804fdd86c302f813c03fd00e2e06f02780be000fa07a03a01c40dc06c03400f0061f40f407903b01c40d805801e00e3ab1c0c1c806f032013c05fe40f1077839019e0a2da067033019608a,0x131412ca1281123711fb11be115b111210c9108c105010060fbd0f740f2b0f080eb10e720e360e1e0dc80d640d3f0d1a0cc40c530c170b8d0b430afa0acb0a820a390a070997094e090508b0085b07eb07950756073306dd0679062005d40570051904c20453040903a5035b030202b902a10248020901ca014d00de0085003c0000) else (if page < 16 then (0xc804c02401120860424001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817d7c0a004f826812c08ede050027c1340960475c02c01520a60520223e01e00e90730390191f00e907303901900a8a804c02401120860427e03b41d40e406602b3b01780b005682a8119d80bc05802b414808cec05e02b41540a40467602f01600ad05502933015809c0468228109f80f007683a81c80acfc07803b41c80cc0567803b41d40e406602b3f41c20c104e824fc81de0e907202af8419e09f0498247f41f40f906e0307b01820ad0548232000fd07d03b01b9c507f839c17c0b805b82c812d0007883841b80d80500247a083f012607cb4e09e049807ab813c093048023f58824ebf024c03201100500278809303cc7007601f00e8064019d00e077804001e40e807103380df6d1abc12607902c806788093020ef82b813e09303f018005dabc12606a0330193c41d40e9064824eb812606a033019005d7c04001f40e605c01e741078024c0e1f009303c01a80cc064e820f804981e3f812607e03501980c9c80d406401b80a404e01200500125804d01e00c005a02a01271416e037fd07083781b80d00608282bf024811408604274037681c40de064017db024006c01080030417c0b004e8267fc1e40e106f8350125e40e106f835019e092f207883bc1c80af0514001fa0fa07a033418a0bce282ec0777804001f40f207603400e3fc1e40ef07202bc145e40e106f835013e092eac7030b802000e20640278134060029,0x113c10f310a9105f10150fcc0f830f3a0ef10ea80e5f0e160dcd0d840d3b0cf20ca90c600c170bce0b920b560b1a0ade0aa20a650a0109aa09780946090a08f208a608830839082107ca077e075b070506c6068a064105f705c5057c054a05010492043b041803c203830337030802be0275022c01e3018c0169011200c900800000) else (0x23005801c008003201400446007002000c80580280088e017007802000e80500191002800c00400110060022000f1076033c15e091a8050024c11004101cf883241700ad0548222000fd07a037019a0ade105f027c1340960476e02f014009d04d02533815c090047822810de00ef075039819c0ae8003841bc0dc0680282000e106f03701b00d0e006002841380980485e028013a09a04a0233f81de0ea073033815d0107f03f01f00f00704001fa0f407603701799c0ae04f023c114086ae04f024011e08a0437802c415c0ac0540243a01700a90530290111d00b805802a414c088e805c02c01520a40447402c01520a60520223d81dc0e8073831814dd80b005682a814808cfa07703b01d60ca0557803001620ac0540243b01b80d006683281190007c83d81e80e806c4001f20f607a03a01710007c83d81e80d805c4001f20f607403601717c04001f40f406c02e7f83e81ec0ee06f02fa000ff07d03d81dc0de8003fc1f40f607702fa000fd07d03d01d80bc8003f41f40f406e02f3801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058fc06e83681a80cc04e7702c015e0aa053023bb817c0b005782a814d0007883b81d80e80687883b81d80e806802c3f81be0da06b033813d2c03600c005a02a0064001c20de06e03601410007083701b00d00507403601a00c90630223401600a00488238111a00a00488238118088d0058028012208e0466802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8,0x1292123b11e4118d113610ec10a3105a10100fc70f7e0f350eec0ea20e580e0f0dc60d7d0d330ce90ca00c570c0e0bc50b7c0b330aea0aa10a580a0f09c6097d093308e9089f0855080b07c20778072e06e4069a0651060805be0574052b04e20499044f040603bd0373032902df0296024d020401bb0172012800de0094004a0000))) else (if page < 19 then (if page < 18 then (0x2f807f03e81e40b803bbc02000f207303400e2e015a0a90530244111ce0b805802a41480888c016008201d00c8022ec07e03b81980ac03693019806c02e013801b0415a09d0498247b01780ad0518233f81f00f706b02dbf81ee0e606b02dad815c0a8053821b9816c0a8053821ae815c0ac055822ba815c0ac055822ba81740ae055822b9816c0ae053821be01ee0e606b02dbf81f60ea06d02ebf01f60ea06d02ebf01f00f50720353880cf027c001fc0f406e02f010407c03c01c00c00410007e83d01b80cd05e02e01500938f017807c037010007c0340199d02e80fe05b01f00ec06401d8c01a409204501c00800320148c012407002000c8058029fe0e106082f01700af048cb009a03b01780b405201d9701b807c03001780980171c02e00f004001d00a002e5807103600ec05e02d0127c83c41c20c905c02c01270007683841b00cd0628283401920c1054828012208eb701c00de06a033013805d5003801800a204e0260122f008003c81d80e805801c5f810007f03d01d80dc03ebe02000fa07a03a01b00792e03700f806002f013003ac008003081780b005001058010006102f01700b00509401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a40480089400e006002901300900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c,0x142613dc13921349130012b6126c122211e611aa116e113210f610ba107e104210060fca0f8e0f520f160eda0eb70e2d0dbc0d580cf40c900c390be30b8c0b350ade0a870a3109da0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x2c0028c120010aa808a0430213a01700a9051824781828f811abc0b405602a7e03c01760b0056828ff01e00ea07202f01600ad0550293e01900b8054828c1117c04001f40f407902e00f3a01bb4147e80c105182741331c01e008003a01a00c803358033815c04e01770833418209d049db026012604101cf141900ae04981a80cc02ebf02000fe07602f013c06e02fc680f605c0298126036e820fe04981fb8a13a03d00f807803b01b806bf813c093020807afc839c1820be04980dbb415c0ac055822a000fd078839019e0cd058024f8a0e504f024c03d3605b01d807c03801b80c800f26090027807c01e004b4e0c80498122d383c0126070e106482a4132093e106c0304132093c906082801320938003c41d80d006782c015f0007903841bc0d4068032414009d04947807c03700f80680320110074b009a03c01780b4054029e20304083fe0fa07b03b81c20c105f5e010007903a01c4092019e2830416e0b2057829812d2e02780f806002f015009a3005801b808003e0190045f010007d03c81b00d603bb802000e204f02680bc05b1c02e00f003e01d00c80323804d01e008003a01a00a4700b803c00f807402800c9400dc06002d01480980111e027810406e01f00d0066f008003c81d80e804901c4bc0ec06e034019c08c026b881e80dc06c03581280551c02e00ec04001f00e8052f807f03e81e40e204d01ddf010007d03a018409a02dbf01fc0fa07602f010407700070834018a0a304f8267f81f00be05c02dc1460368003c41ca0cf06282c2000f907a03601920a9fc04981f00d40660327e03e01e00c00498207d81e20e7067832414dfa0f907403841920c1,0x131212e012ae1272125a121b11d21162111910c2109d1061100a0fcb0f8f0f530efc0e980e4c0e1a0db60d7a0d2e0cf20c8e0c510bed0ba40b720b400b040ac80a8c0a3509b7095308fc08d90883082c07d5077e072706d00679062205cb0574051d04c6046f041803c1036a031302bc0265020e01b8016e012400db009200490000)) else (if page < 20 then (0x1ac0cba1c50260123570714098048ba00a204c0062e008003e81c40dc04d01800465806c02680f006002d0120046e008003f81c40d604d0180047901800be05a02b015009c01e0097802f812607001b00b8051d00dda023e7c6edf007203001680b205602a01200257e04001fc0dc06b02f00ec06f0006102f014009a03c010007402800ca081b00b804101780b404001d0067b02ec1700b7053027c06dda8d5e06a0330193a01bb40fe06f032013f341760a004f82741292e02780f807603001780b404dc08d5e073ed47038f017809e03e010007c02c011e060e403901a80cc064fe07e03e4146090fe07e03041760a304fc001840bc05c02800c00400110070033f01e00c105802b4147fc0fc06082f81760a3be02000fa074026811407800dfc060028c121fe0f907883b81a00c90585fa2e884b01580a803e81340780300067f82ec14609f04ec4009e0300100044018008f605f02e016e0a3e2028ff01f00f00518204083fe0fd07c836016f7c04001f40e206b02e00efa016e0a90518246f808003f81f40d805c01df803001000740340140088038018008fd07083781b00d00507e83e41ec0e106c02e3c01800ae054028c063f00f005c02c01520a3d5c1c5032eec02d01580a99c09303501980c804edd80da06b03531b02d815c03601771407201935703300997e015802cbf00a80146ae067013b6103500a9b6c1b405acb80c002065c05d00eb1a02d806d8d015c02ed0c0c802473e07503980d4066,0x110910ca1098106610020f9e0f3a0ecb0e750e500e380dc90d650ce80c770c210be20b960b4d0ae90ac40aac0a4809fc09c0097708fa08b10868080407d5077f06ff06c3066c0630061a05d10595053e050204ab043003e7039e0355030c02e702b5026c023a01fb01d601b1018c01670142011d00f800d300ae00890064003f0000) else (0x5f80fe07903881b80bc03e01bfd03881a007603701780b40532e037010407c02f015004401d1e02f00f807602000f807401d0007d03081780a001d00c80325c07103580f8076030017803a5c06e01b80c005e02900f803a80080038810406e02d010007ef808003f81f40e804d01dca00f204901800a4048008f107703b01d00c90578246f008003e81e40ae03700cde010007f03c81d00d0037dc06c01d80dc05e02d014f383781a00cf065023809d4003e81c408203e01c0080023fe0f907903901c20d406683141820be05702b413a0920307f02b412604101f807ebf827012601cd5e11e06a027812609002a013c07c03b010007c0320048003841820be05c02b41237004001c40dc06c0248114061e00a804001c40dc049022810407c03c01800a4040019f907803841820930380063f81f80f207802b810007f03801900a804f02080f006002000f80679f1c540d4066fe057024c08203f00fd702780e406e032017808203701800bc05a022010007c0320120070012000e106082f81700b004ec001fe0f207203781820be05782a414408e8003881b80a004f024811408203701800b404001f008c6016c0ac04f027013009302c00b3701980bc056028013a09404802130010006102f013c09204101f00f0040019e106682f013a094048c001c20c105e02e01600af04feb1030817c0a804ffd07903b41cc0ad05179039019e0be05782a814c0a20490213880f9048df810007f038819c0bc03e01bec02e013a0990488222fd02b015007102080c65c07103580f8076030017809a000fe07e03c41d00d006703301600ae0564001f40f406c02680f006002d0120076000fa0740360170078038019009002940070030010006402c0140088038011da8e806af0be02000fa07103501980b803cba00a204e00725c07103700f806e02f01500a6000fa07a03a017007602000f80740298d015c0a801b809f1b174415c0a801b809f1a02b815803b015d7e0480042f811c04001f40b603b01000771a030416202e0166b10700182fc08003f819c0ae04f01f6682f01600ad0550293ab1c0c0fe0710378193811abc1278d8ba20ec05d80b8058028,0x18b7185317f1178d172916c6166215fe159a154314ec1496143f13e81393133d12d9121b11d211a010ec109510310f800f2a0e520e200dd70cf20c9b0c100b5f0aee0a7e09f409ab0947090808bf0842081f07bb0772072606c2063705ba053d04c104340402039e032102e202960257023201ce018f016a011300ca007e00590000)))) else (if page < 24 then (if page < 22 then (0x8c01600ae03701000640291e02f010406e01f00c803aaa83f814409c03f0072aa82b014409e016007aaa83f815809203f00b2aa83f814409e03f007aaa82b814409801700623807d0268074032011aaa0fe05102600fc018aaa0c0051027808001ef907883b81c20c90584600c205501b807c033f80f006082b4146091bc01f40f207602c0107dc1e20e906b032416d2c03e819406002d0154600b004100e806402d2803400dc05e02d014c600b003700f80740332801b80bc05a0290047e83341820ad05502463805c0208074034019e7e0fe07e01f80f9cfc1fc0f003f01c2e9027012001c0085d204f024003c010ba4098048006002174813c09800f0062e9027813801e00e5d204e0260038018f106482b4152099aaa0fe05701f805dcfc1f80f003e01c2aa833015c04c0176af04981680ac054aaa0fe05401f8051f20e104e8264111600a90518264123920b80500264127d00c105682a414d69c16c0a801b00a3f41f40f10708336e80288120010d5e0f004981c2e8028813c01eba00a204e007381808f841a80d1067828f841a80d105182463e0ce04001fc0e406e03201780a8050027813407c022009003a5c0ae03901b80c803e01b80c005e02d00900380096c08003f81d80dc05e01f00e006e03200b4001e40f1074035019e0c505802881090007103701a009a03e01800bc04c00e8003e81e80e206501e00e00600290134001fc0e206702f014007c030017803a800f006002000e80680280110070032000fe07d03b01b00b804f01f00eff01e40e405f02d016409c0190095d00f0076032017808003e016005dd02000f404101d80dc06002a0104001f40f206701b80c0052024bf02000fe07603701ac07c03bbf02000fe07d03b01b807c03b,0x140813b1135a130e12c21276122a11de1194114810fc10b3106910200fd60f8d0f430ef90eaf0e650e1b0dd20d880d490d0a0ccb0c8c0c4d0c0e0bcf0b900b540b150ad60a970a580a1909dd09a10965092908ea08ae087c084a081807e607ce07920756068a05e5055b04dd046003e3036602ea027a020b019b012b00c800640000) else (if page < 23 then (0x8003fc1f20e706c03241710007c83c01c80cc06403141700a80424001f20f0070832018a0b805402801320908003e41e40f0070837819c0cc06402f815c0a004f824812008a04373f07f03f01e40f004081079f83f01e008103f8106000fe06e02f010407c03b01c00c005e02000f803bab1c0c1cc0e40330192400dc05001f00dc05e029010006402200ef804001e40ec07103280f007003001680ab000fa06102f014009a04101c00c0041e00ec07002d00f807403201600880226c12805b01d807c03701800a404c008bc05c01f00f004001f00e806801c00c8003f41e40f1072038419a0c105681f2a00d005001800a404802000c804401db80bc03e01800bc04c02000f805801dfc0fa07903b01780b004101f00ec0710007103701b00a003c01800b404800c8003c81d80e805801c008003201600a4800e005a029013008003a0110070022f012804001e40ec07101c00c00520268003c81d80e806801f00dc06402600b71036013407802d0148080022008fa05002680c004001d00c80440114007803000f8074028011007002fe814009a03001000740280110074001fc0fa07403701b00bc03b01bfd03881a007003001680a4018008bc04a010007903b01a00600290134001e40ec07403400c00520260125e02c00f806e02900f806402200ef403e01d80c005a02a00f80740233804f026810406e01f00e80680332903580f807803001780b404c024dc03e01d80c005e02d01200380197007c03c01b807c03a01a00c803bd41cc0e406682ec1600ad0515f025808003e81ac076030016fc83341780a3050027c13a099f807883b41d60bc05c02a01272e038819c07c03701800bc0552f01800b405402000e8068019fc0fa07403881b009e03b00fff83841820bc05c02c013f3605b0104076037013005a5003701800a4048019003d5507903c013c092038007aaa83c81e00e004901c00c12c03600c005a02400e80465003701780b4052019008cb00d804d01e00b40520119600f005e02d01200440172803400dc06002f0148093880f2070835c13e09d0494700b803b010007c03a00cbf01fc0fa06e02f0104077c509b01d808203b01b805a3804d01d808003a019005dc00fe07103601a008202fbc01fc0fa07902c00e006f7804001fc0f207402c00de3807d02680b404001d00a4700b804101d807c03a019,0x1ad81a811a031978189f184617fa1756170a168015f6157914fe1480140413861309128d121111941117109a101c0f9f0f300ec10e520de30d730d040c930c230bb40b450ad50a6409f50986092308bf085c07f90795073106cf0679062205cb0572051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x3b01820ad05502a7ab1c0c26c0ba05b02000f406f032010407c03b01b80c0041d58e0612e03881b80c803e01d80dc06002f0074d816c06f03380f80700370197f03f01f20f00608104060020fc04981fc0f80710378193f81e40ce064031412607f03881bc08bfc0f2067024c0fe07103781925807d02680f006002d0148033641920c5058028012208eb082000fa074030813408a03c01000740290007f03e81d00dc05e02680f807728037819c0700300148093a01c541e00ae05181fc0e006f9601b007803001680a40190007d038817009a04101f00c005a0200065c0100071032814008a030e806ed0b802000e206e032014009a030014eaf0bf83f810007d038813408a04101f00c005e020ee068033c1940c606082380838d016c0ae02080ff7601840be054027e34057028813c04101fff033815c07e03881bc0c98d016c0ae054009e5807d03880f006002d01500a7dc1ce0be05802bc11dea0cd06082ec15e0addd807f030817c0a9fc0b6057027808203fc6c0b605701fc08203fdb06082f81780bb05902a80837408003d010407c03b018008003e01d0067e03e41e00e10608104060020fa07403881b80b805002681040614105b01d80b003e01c00dc04001f00cfd03881a00a004d02080f80780380180083f81f80f907803841820410180083f01e40ae051026012609003f81c409a04502080f806002e0104001fc0fc07b83d41d00e106c03501980c906283041700af054eaf07f01c40de064017c001820be05c02b41520a08003e41a80cc062830417c0a905302801236c0a804c01f40e807102e013408203e0180082000fe07c83d01c20d606482e016df40e807102e013408203e0148083b81d60c105f02bc15a08efe04981c40de064027ff03c819c09303881bc0c804e8003f01c20d806a03301920c105f02e015e091be02000fa074038817009a0418003fc1f80e106d03601a80cf0660327b502d812006e03501900a003e01800bc05202000c804401dc505f02e016e0ae054024f7683f8126071037819005fc409a03c01680a4040019008e360b883d817c0b805902b012c080034010407c03001780a40410007c836017007d03881b809a04502080f80600290104001f40e807102e013408203e0148082000e106f03601920c1048ff83841820b604980d803df80f907083301920c104c8106820b603f81c40ce03e01c00dc060029ed46af09401c40d403801800bc052008,0x1bca1b8e1acd1a3319cf196c19161899183617d2177c16f11681162a15c4156d14e3148c13ff135812f512b61277122b11d51196113210e910a0106110180fcc0f690edf0e7c0e0d0d8f0d060c960bcb0aff0ab30a5c09d1093a08c9085a080407bb075806c0065c05de051d04c6046d040b033d028b020e01b7016100fe00800000))) else (if page < 26 then (if page < 25 then (0x3a097401c20c1049810407babc12607f02f815003f8a0b805402801320930484400e2050014807c0320110074400e205001480800320110074001e20e406783141820ad049d7e049813c03e00f0024700b802000e8068019abc12605f02a013c03f820bc056028013a09304863405f02bc15209301b6b032e87140ababcafc1c508f024c0bc03e01b808003e01d0074001c20dc06c0324140091f506c0324140099048c001fa0ec07083341780b005682462005002080c0052019008803280080030810407c03801800763005801c0080032014003c001fa0fa076038419bf00ec06e03001780b405200e00465e2e882e815808002080bc0520200065d02b014409c04c024c0dc04101f00bc0520210070032000f907403601820b005702a4140041ba00a204e0260126041010f141820be05b82b8150093ff07e830417c0b805802838a0e106082ec1700b0050027c127c5c1fc0ce04981bc0c802fe2e0fe04981bc09e02fcb80ba05702b00570007903701a00ce05802080f807803801800bc04000ec8051827c12208f0260107e41e40e1066830413e092048f8033815c0a3037819005ff20f106082f81780b805002471a02b814609f04c810407fc506082ec15409f049e360b8030415c08c04001c40dc0680280107fc1f40f607903c41c80e105f028a5c03e01d80c005e02d013003b901a80cc06283041600a90530290123c0c1e00720386ae0e280178183c81e00e403801932e02f817209a01d00b80593a05d01bc0d603e01e00ec065780b004101f007c03a01900b003a000f907a039c18e0b8f906483041520a4048df81fc08003f81f40dc06402f015006e02200f804bf01f20f00608104060020e2e0ff07e030415e09304001f00e204f02680e8061abc1260730327f83e417c0b805b82c812c036fc07c83c018209202080c004160012408a043021005e012008803c0099701740a204802000e206e028013408a04101f00e006002f010003ba01bb4100071032014009a03e01b80c005e0290074001c409e04d02080f807003001780b404110038813405e02d010004401de40ef07203041700b605702b41560a9f005b02b01500a304801f40e204902080d8061f80f006082b41520a3,0x195618fd18b1185b17f71793172f16e31699164d15f715ab157914df1488143f13ce136a130612af126511f7117710c610480fef0f980f420ed10e780e2c0ded0d3c0ce60c830c2d0bca0b710b270a9a0a2a09c60949091708f208a6084d07e9077a073006e7064205ec0545051304b0044d03cd02f2024b01c1015d00e000490000) else (0x13605b01fc0f203e01d80e006e026ac0498240082031014ff02d812607903b81a80c9f00c805c02a4132093048f483901a00cc06282c0158093048823bc41da0e9072031415a093f004e024c0e004f026810407603700f80678a0f0072824c0e1920c505c02c01520a60526482e013c09c04981040430007f03f41f60f506d02e81600ad05278039019e0cc05782b015209302080c7b81d40e405d02c015e0ac054824c11de00ae0498104062029f0056024c120041018c001e20cf06283041780b8058024f3817e09302080c6b812609002080c4053e00e406082e816c0ae0498104063fc0ce066024c12007102080f806201f00b78028012609102080c405201cf005b024c12004101b00c7c013009304801040620188003c41dc0d006483141780b8058024e000f107703901bc0cc06483141780b0056828013a0938003c41dc0c906282f01700b00498246000f106483141820b805b02c015c0ad054ff03e01c80d006782c0126081020de027813009304601040435c0ac04982400820318003f41d80eb06e02c015a0a4ac04e024c08203df005702b0126041018c701e009e04e026012607001d8033c015c0930480104063abcba011e04f027012605e02a013c07c0200025d007e03e4182093020808403f8d01fc0fd07c833c18209e04981040750007e83e41ce0e4070837418a0b8049c001f20f407803801900c505c02a01300938003f41f40f4056024c0757409301d63405782a413e09301b6af04981840be054027df82d304401c209302800c0040019008803b5785f81c809304001fc0f207203701900bc05401f7e83e415a0a9049f6b3a085f81fc0f9066831418209304001fc0dc06402f015007c0370115701c80dc06402480f806e03001780b40400120088038018004e106483141820bf04f8244118041e406283041740b605702b4152093048f141c20c905802b01520a004e024c1239e0be050027c1275f812601f008803c0095f8220093028011406002000f80440195f812602f00f803c009820a904c824c1238d038a0f106082c4126041010007f8a0ff07e83e01e20e405f02dc1600a8049c001fa0f107703901a00c5058024efc17804001fc0f2074033817807c038be02000fa07903601700832c028813408a03c01800b4053d58e0617807f83c41c80e106783141820ba04981e409c041,0x1ac11a501a0719b1195b18de188817fe17c1176b17151697161a159d1554150b149a145e141513a5131b12b81262120c118e10dc105e0fd30f630f0d0ec40e600e240ddb0d6a0d210c870c210ba10b230a980a410a1f09d3098708fa08530817072f066405f4057704f904bd047103f103a5036902f6026b01fa017c012500c10000)) else (if page < 27 then (0x15f823c09303f817809e03e01b807c03a0110024001fc0f207603a01b80d005e01f00df57824c10007f03881900bc05001f00c005e02b00765d2d4071422009c04c024c0a0030008803801a009ba011005c027013009302800c00440110074d816c07601f00dc04c016e4070024c0d406603201838a17e07e024c10007f033017807c03b017c4009e04d01800b402200e0047141f00c10560278126078037013c07c03b01780a4023fa0f906082e01480938003c419e0c506082a4127c507f03e01820be05b824f1a03d81820be04980dabf024c09e02f00780137017807c03701800bc04c01f00e806401dabc1f80f004981b405bf80ed05e02a812603ac506082c414a093048f142000fc07c83841920a004e024c123ac0cba1c5032e5d0e285c012608003881b809e030014ff03f01820be04980ebf81c20be04e824c12203afd07882f015a0aa05202464c0fe06f017eae0e2839743840018a0c105e02e0160093038013a500b605702b013809303400a4039abc2c00e004982000f205e028013c09a02000feaf0bf039012608003f81e40e406e02f013408201ffd04f0260126091030010404201eeac7030b8039010007903881b809e04d01875638185c01c808003c81c40dc04d0180046fc0bc04982000fe07903881b80bc037fa05f02f012603a8003fc1fa0ee072037817c0b7049d801920a904c824c11006102f01700a11802c012405202000c805358197438a005d6065d0e2817807c03b01b807c03a019fc05f02f015e09302080f7b585e01f60f807a83c01c80bb0498124082037014fd02f81760aa04d00eb7c16c0ae02080ff5783fc17c0bc05d824c0f803aba05b02b808203fc6c0b6057010407e01fbe02000fa07a03c813408a03ced610007e83e81d80c104001d80e206e0338134070030cbc0ba05b02b808203fbc02000fa07903401600715c0ac0498104062029e283e01980c804981e38a0cc0640260126018d106683141780b00568293d81dc0e7067832415e0a9bf05c024c082031e2834019a0b005682a01260910477141980c8056024c059a20c906282e01600a90527603301600ad0550290126090f00498240082031014e3405702b0082031,0x1909186f17f2174b16a4161715c0156a14df147b13c91380132912d21286123a11b11165111c10d3105510230fa30f5a0f040eae0e7f0e5a0dda0d690ccf0c280bb80b2b0a9e0a2009e4097308f5089e086c07ec079606ef06a6066a060405c8057c05180464041803c10378032e02e4028e023801fc018b014100eb0088003f0000) else (0xba013a09b04781740b6049814009a04101f00e006e030017808003e0190088038019c20bc05b02b813c098049814009a04101f00ec06002e008ff03841820bf04981f80a004d0208046000fe06283041780b8058024c0fc06f03200bf841820bf04f824c0fc05002681040235f812602f008803c0097401c20c105f824c0fe04d02080dc05e011ba00e106082fc126051026810406e02f008c001fe0e1068032418a0c105e02e01600ae050024c1200700274001fe0e4070834019e0c9062828012608e0274001fc0c506082f01700b004981f80e004e80038418209303f81f00a004d01d80dc05f7401c20bc049813402200dcb80e807203841920c104982440f806e02e010407c03b01b80c005e00e0065f807403901920c506082e816c0a904982440dc03e01d80c005e00e0067142000e1064830417c0a9050024c123c20de060827c12608ed5c0e806703041740b603701780a004a01f00c005e00ee06100070830412607f03e0134076037017c001c20de06e032418a0a0e0610007e838418209303f817809a03b01b80be000fe07e83e41c20d606482e016d6c07f03c81b80bc04101f00ec06e0268003f81fa0e506282f0174093e106483041320939303f810005fd042020e1060824c0fe04f02680ec06fab838a055cba1c504981fc0be04ffa06082a812603a,0xf580e490d8b0d0e0c760bf90bad0b200a9309c7092f08a4081907c006cb05e30565051c046803db038402ea027901fc0198015c012d00ad0088003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1758 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9117 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004400000400000000000000000000000044000000008000000000000000120024181800182025000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9118 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9118 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9118 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9118 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9118 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9118 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9118 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9118 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9118 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9118 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9118 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9118 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9118 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9118 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9118 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9118 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9118 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9118 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9118 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9118 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9118 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9118 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9118 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9118 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9118 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9118 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9118 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 30, refAt (1728+i.val)<9118 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1758) : refAt i<9118 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9118, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1758) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9118, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1758
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68704f7c32b413df068b04f7c142c13df0c7d04f7c041413df01a304f7c07d413df09f504f7c28bc0f6104e183da813860f3a04e1827f813860b4204e182d3813860b4a04e184ce813860aae04e184fd813860dae04e180138138609be04e18270827be13de0ca7805a8329e18fe0ca7808a804120857036f0215c1f0c0857068d0215c1a24085706850215c156c085705530215c153c0857054b0215c1574085705570215c28e4085707f50215c1b940857042b0653c0c5c194f067b0653c1b5c194f04510653c19d4194f00130653c00440d550bb384fc82ece018e0bb3810382ece07720bb382d082ece0f6a0bb381df82ece0a960bb381cb82ece054e0bb3815482ece0c960bb382cf82ece1b160bb3815782ece1a1a0bb3815582ece07260bb383e182ece0d1a0bb3834482ece0d0a0bb3830282ece0aae0bb385d98329e09fe0ca786db8329e12ae0ca7851c8329e05260ca785798329e0dca0ca782158329e195a0ca780318329e0cf60ca7836b8329e0a160ca78653836f6020e010486dbc2ecc1b6f04ff06dbc27e41b6f00c706dbc081c1b6f02a906dbc34341b6f039306dbc1ed41b6f076306dbc0ef41b6f07c306dbc1a341b6f068906dbc1a141b6f05a906dbc01541b6f0db306dbc19ec1b6f067f06dbc1b941b6f068306dbc0a441b6f068706dbc32b41b6f068b06dbc142c1b6f0a0306dbc30541b6f010506dbc1a7c1b6f010706dbc068c1b6f0a0506dbc22041b6f01330445436ce00aa0db3827f836ce018e0db382d0836ce0f6a0db381df836ce0a960db381cb836ce054e0db38154836ce0c960db382cf836ce1b160db38686836ce07260db381de836ce023e0db384c7836ce0b4e0db382d2836ce0aae0db384fd836ce1b460db38440836ce020e0db38023836ce020a0db3857e836ce18fe0db380ac836ce02b60db383dd836ce0d7e06ce85d9c27e4176700c705d9c081c176703b905d9c1684176707b505d9c0efc1767054b05d9c0e5c176702a705d9c0aa41767064b05d9c167c17670d8b05d9c34341767039305d9c1f0c1767068d05d9c1a241767068505d9c35ec1767095705d9c015417670a9105d9c1a0c1767068705d9c1a2c17670a0305d9c1eec17670bb306d9c258c1b6706e706d9c19ec1b670da306d9c31fc1b67088106d9c041c02090bb384fc82ece15220bb3834182ece0d0e0bb3834582ece14060bb3855182ece018e0bb381dc82ece040e0bb386bd82ece12ae0bb383da82ece077e0bb381de82ece023e0bb3863e82ece00aa0bb381b882ece0b420bb382a582ece072e0bb3815382ece05520bb3832582ece0b3e0bb386c582ece1a1a0bb381c982ece0f860bb3834682ece0d120bb3834282ece0b520bb382ab82ece052e0bb3814782ece0dca0bb385d9836ce195a0db3833d836ce0fb20db381ff836ce1aee0db38023829e2152309870548c0a5c130909f98063827e6040e09f981dc827e606e209f982d0827e60f6a09f981df827e60a9609f981cb827e6054e09f98154827e60c9609f982cf827e61b1609f98156827e61a1a09f981c9827e6077a09f98090827e6023e09f983b1827e60aae09f986a6827e613f20a9186bc82a461af60a9184ab82a4600aa0a918548836ce0d160db38343836ce0d060db3833f836ce130e0db3833d836ce051e0db384fd836ce0a0a0c0c8548c31f415210d7b82d0835ee0f6a0d7b81df835ee0a960d7b81cb835ee054e0d7b8154835ee0c960d7b82cf835ee1b160d7b8686835ee07260d7b83e1835ee0d1a0d7b8344835ee0d0a0d7b814c835ee05260d7b84b1835ee07da0d7b8373835ee195a0d7b8031835ee0cf60d7b8285835ee1b460d7b8082835ee020e088086bcc156c1af3055d06bcc0dbc1af3001906bcc29841af3029906bcc1fd41af303170230427e6018e09f98156827e60f6a09f981df827e6077a09f98090827e60f8609f982ad827e60aba09f986d7827e60cf609f9833f827e60d0609f98343827e613f20d7981b7835e600320d798530835e60d9a0d79818b81fd213f305a904fcc1ed413f3076304fcc031c13f30daf04fcc19ec13f3067f04fcc1a0c13f3068704fcc1a2c13f30c1504fcc1a7c13f30a0304fcc353413f3020704fcc0ee413f303bf04fcc0a9c13f302a904fcc192c13f302af04fcc343413f3039304fcc0ef413f3011f04fcc2a4413f30c7d04fcc255c13f3029304fcc32b413f30da504fcc2fec13f3019f04fc42a46182a0a91850182a461a9a0a9186bd82a4615220d798443835e613a60d7980cf827d2018f05a10063c1ed4018f03bf0063c152c018f03970063c0a9c018f02a90063c192c018f059f0063c362c018f02af0063c3434018f02ab0063c0e4c018f03bd0063c0484018f07630063c1f0c018f068d0063c1a24018f06850063c16a4018f0db30063c36dc018f029b0063c0a7c018f02950063c258c018f0cad0063c36e4018f00c706bcc19ec1af3067f06bcc1b9c1af3068306bcc1a1c1af3068b06bcc280c1af30dbb06bcc309c1af30a6106bcc22141af3005506bcc018c07c90a61800a829861b620a6183e3819d2110b07c30442c1a34110b06890442c1a14110b06810442c19f4110b05570442c1a1c110b068b0442c280c110b0aa30442c1b64110b05a90442c3054110b069f0442c275c110b07b50442c2fec110b01130442c0254110b0a610442c2204110b088506bcc1a3c1af307d906bc436ee0c960dbb8317836ee06020cd085fdc1c9417f500c781c98031e055200c786868031e054e00c782d08031e0f6a00c781df8031e0a9600c781cb8031e0c9600c782cf8031e1b1600c786d98031e1b6e00c7814d8031e053e00c7814a8031e195a00c786dc8031e0a1600c784b18031e055600c782ab8031e13f600c786d18031e154e00c780318031e002a00c784408031e007e00c780838031e0f7a00c780828031e154a00c783ec8031e018e0dbb8234836ee14c20dbb8104836ee08c60dbb845e8119a018f00630063c0054018f08810063c031c1b7700b706ddc011c1b75) (ReplayFast.packedGroup 3 0x98504f7c1e3419a1002380638008e0772002381578008e054e002381568008e0552002381558008e0f6a002381df8008e077a002380908008e0f86002383468008e0d12002383428008e0aae002384fc8008e1766002382158008e12ae00238011827be192a09ef833a827be13de0a2f8548828be0d060a2f8343828be0d160a2f8501828be15460a2f836b828be0cf60a2f8372828be052e06e684f7c081c13df05a104f7c1ed413df03bf04f7c152c13df039704f7c0a9c13df02a904f7c192c13df059f04f7c362c13df0d0d04f7c0e4c13df03bd04f7c047c13df076304f7c1f0c13df068d04f7c1a2413df068504f7c13fc13df04e104f7c19ec13df067f04f7c1b9413df068304f7c0a4413df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42b84f7810ae12ae042b814c810ae0526042b83fa810ae085609f984b1827e6195a09f981cf827e6062e09f986a6827e6003209f986bc827e60a1609f986d2827e607e209f98100827e6038e09f980318234a13df064b04f7c16a413df055704f7c005413df001704f7c325413df0d4904f7c19d413df068704f7c251c13df068304f7c0c0413df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x42b81cb810ae054e042b8154810ae0c96042b82cf810ae1b16042b8157810ae055a042b8686810ae0556042b81c9810ae077a042b8090810ae0ab6042b82ae810ae06de) (ReplayFast.packedGroup 0 0x10ae0046042b8063810ae0772042b82d0810ae0f6a042b81df810ae0a96))))))
def a0 : List (Nat × Nat) := [(17,0xe106082fc1260710280134082011), (99,0xe106082fc12607e0280134082011), (533,0xe106082fc126050026810402200f), (624,0x5d02d38384182098049820008203e01b80c004001f), (1090,0xcba0e10608260126071032014008203e01d80e006e030017808002200e), (1271,0x2000e106483141820bc05c02c012607000f804401e004), (1328,0x13c093017804401e004), (1352,0x63406082fc06c02e), (1533,0x1d58e0612e038819007c03b01b80c005e00e), (1724,0x1c20c105f8280126036017804401e004), (1725,0x70830417e09f04982000a004d02080d802200e), (1753,0x5d0070830417e093040014009a04101b807c02200e), (1757,0x2000ff07883841920c505e02e0160093)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b83b1810ae00a6042b863e810ae194a042b80fa810ae17b6042b8082810ae07ae042b8288810ae0fb203c480fbc0bdc03ef030301e74008e0522002386568008e0a160023814e8008e12ae0023814b8008e12c6002381548008e1a1a002381c98008e004601f7808a807de020a01f78029807de078601f780f180fc2004702910011c32b40047029d0011c255c004705a50011c0a5c004708ed0011c1684004707b50011c0efc0047054b0011c0a9c004702a90011c192c0047059f0011c0ab4004702ab0011c1f0c0047068d0011c1a24004706850011c1a040047067d0011c008c03ef01e700fbc078c03ef0acb00fbc0f5403ef079500fbc009c03ef01a705864079e0f6a01e782308079e07e201e782418079e004e01e780d382c3203c7029700f1c168403c707b500f1c0efc03c7054b00f1c0a9c03c702a900f1c192c03c7059f00f1c0ab403c702ab00f1c16a403c705a700f1c154c03c7054f00f1c155c03c705fd00f1c087403c708b900f1c204403c702cf00f1c2f6403c706ff00f1c178c03c705b900f1c239c1045002383da8008e077e002383028008e0b52002382ab8008e07b2002382438008e08d6002384ad8008e15de0023810e8008e0bfa002382688008e004e002384088008e164a002385868008e059e0023816c8008e07060023829e8008e109606c48000c1684000307b50000c0efc0003054b0000c0e5c000302a70000c0aa40003064b0000c167c00030d8b0000c0abc00030d0d0000c0aac000303930000c0ef4000301210000c155c000300230000c0e640003012d0000c04fc0003013b0000c3524000306870000c1a0c0003067f0000c19ec000309fb0000c1414000300630000c000403c7098500f1c2a4403c7029700f1c0a7c03c7029d00f1c0a4403c70da700f1c255c03c70cad00f1c27bc03c7050b00f1c02dc03c700c700f1c138403c7010500f1c19d403c7010700f1c043403c7088300f1c24ec03c7003b03e04031e040600c6805bc1694016f08bd005bc36441831000182ab800060b42000183da80006077e000182a580006072e0001815380006055200018325800060b3e000186c580006055e000181558000600460001809f800060276000186a4800060d0e00018341800060cfe0001833d8000613f60001803180006077a0001809580006025a000181cc8000606e200018156800061a1a000181c98000602420001808f8000606e6000181c5800061b5a000186d5800061af2000184c3800061b4e0001814c80006051e000186a68000612ae00018656800060a1600018000802de040600b7805b8078e018e01e3845e8078e183201e383ec8078e143a01e3801b82d92026b032706284031e19920482805bc0e7c016f0c7d005bc2024016f0991005bc0c2c1991000182858000600c6000182828000616e6000180828000602b2000180ad80006020e000180898000603ea000184418000614f60001838d800060e2e00018000802de010a06fa8011c1684004707b50011c0efc0047054b0011c0e5c004702a70011c0aa40047064b0011c167c004702af0011c3434004702ab0011c0e4c004703bd0011c047c004707630011c031c004703b90011c008c016f042b005bc115c016f0957005bc0154016f00b7009ac3534026b01e3009ac1a0c026b0687009ac1a2c026b0d49009ac280c026b0c15009ac31f4026b0aa9009ac0f04026b07bb009ac22f4026b07a5009ac080c026b0ca5009ac079c026b01f7009ac2204026b0129009a4078e016e01e380638078e077201e3822b8078e12ae01e3802a8078e085601e382d08078e0f6a01e381df8078e0a9601e381cb8078e054e01e381548078e0c9601e382cf8078e1b1601e386868078e055601e381c98078e0b4e01e382d28078e133a01e384f68078e0aae01e3833f8078e0fea01e3833d8078e051e01e384fd8078e1b4601e386568078e0a0a01e384408078e0a1601e3801f8078e020e01e383de8078e020a01e385528078e0fb201e385ba8078e117a061a805bc031c016f03b9005bc115c016f0957005bc0154016f042b005bc008c016f05a1005bc1ed4016f03bf005bc152c016f0397005bc0a9c016f02a9005bc192c016f059f005bc362c016f0d0d005bc0e4c016f0557005bc27e4016f0687005bc1a0c016f067f005bc2614016f0a91005bc19ec016f0291005bc27ec016f0da3005bc36cc016f0cad005bc009c016f0881005bc011c016f00b700f1c224c03c701e30586427e60b4209f983da827e6077e09f982a5827e6072e09f98153827e6055209f98325827e60b3e09f98157827e61a1a09f98155827e6072609f981de827e6023e09f983b1827e60f8609f98346827e60d1209f98342827e60b5209f982ab827e60d1609f986a4827e6140609f9860a827e618fa09f98554827e60f7609f984eb827e60d3e09f98180827e6117a09f98352827e60e1e09f98668827e60a0e09f98101827e6194a09f983c6827e603ea09f98372827e6020a09f9833d831fa08af042b022bc008c08af00c7022bc168408af07b5022bc0efc08af054b022bc0e5c08af02a7022bc0aa408af064b022bc167c08af0d8b022bc0abc08af0d0d022bc0aac08af0393022bc0ef408af011f022bc1d8c08af07c3022bc1a3408af0689022bc1a1408af0605022bc169c08af05a5022bc155c08af0a39022bc27e408af0af3022bc1b9408af0985022bc115c145f04550517c018c145f067b0517c1a0c145f03010517c3384145f08bd0517c368c145f06870517c3344145f04510517c1cac145f08810517c1a2c145f03ab0517c360c145f02030517c079c194909f98149827e6195a09f9814c827e6085609f98011827e6018e09f982d0827e60f6a09f981df827e60a9609f981cb827e6054e09f98154827e60c9609f982cf827e6055e09f98155827e60fea09f98341827e60d0e09f98345827e61a9209f98501827e6155209f984eb827e6117a09f98352827e6040609f986bd827e60e6e0da483fac19fc0feb098703fac19ec1b5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaab01e9c284407a70acb01e9c0f6407a703cf01e9c0f5407a703cb01e9c19ec07a7067501e9c141407a70ce101e9c19fc07a7094701e9c1a0c07a7068701e9c1a2c07a70a0301e9c0f4c085709570215c0a64085702930215c0c5c085707950215c32b4085708090215c069c0857050b0215c365c0857039b0215c071c08570179038340f4e0aae03d3800080f4e155603d3833d80f4e0cfe03d3834180f4e0d0e03d3834580f4e07b203d386a680f4e0f8603d3834680f4e0d1203d3834280f4e0d0203d3833e80f4e0b4203d383da80f4e077e03d382a580f4e072e03d3815380f4e055203d3832580f4e0b3e03d386c580f4e159603d3828280f4e07a6042b8686810ae0726042b81de810ae023e) (ReplayFast.packedGroup 2 0x7a7039701e9c1ed407a7076301e9c168407a705a701e9c169407a7099d01e9c0efc07a702a701e9c0aa407a7064b01e9c1b0407a7054b01e9c167c07a70d8b01e9c000407a701f701e9c008c07a702af01e9c0ab407a702ab01e9c1f0c07a7068d01e9c1a2407a7068501e9c1a0407a7067d01e9c155c07a7))))
def a1 : List (Nat × Nat) := [(0,0x3841820bf0498134082011), (17,0xe2e0fe07c03401980c105f82bc1300930400138082010), (91,0x10007f03e41c20c906082e016c0b00498104060020), (99,0x1fc0f8072034016009304081fc09c041), (154,0x2000f906c03241820b005702a4140041), (241,0xd006783301820bf057824c122041), (243,0x4d81f00ce05b026012607f027010407601f), (251,0x1c20d1064824c09c010), (489,0x3f81f00e106082fc126090040013809a041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bd0011c1814004705570011c07dc0047002300acc0c2c02b3081500acc0e7402b3015901e9c0f4c08af03d9022bc369c08af0487022bc2bbc08af01e3022bc1f5408af0505022bc04d408af045b022bc255c08af0619022bc36d408af0053022bc02dc08af0b8d022bc041408af028f022bc056c08af010b022bc32b408af0037056a40f4e0b4203d383da80f4e077e03d382a580f4e072e03d3815380f4e055203d3832580f4e0b3e03d3801180f4e02b203d3800080f4e03ee03d3815780f4e055a03d3818580f4e101203d381cf80f4e102a03d381ce80f4e055603d3845e80f4e1b1603d383b180f4e0b4e03d382d280f4e133a03d3836080f4e1a1a03d381c980f4e07a6045782158115e104a0457822b813be174e04ef82bd813be075e04ef8277813d612ae04f5851c813d6052604f5818b813d6195a04f58228813d6188e04f585f48121209df055d0277c0a9c09df02ad0277c156409df08610277c0db409df02a90277c168409df07b50277c0efc09df054b0277c0e5c09df064b0277c167c09df02ab0277c22f409df00010277c362c09df0d0d0277c1f0c09df068d0277c1a2409df06850277c1a0409df0cb70277c014c09df03c30277c294409df03f90277c307409df08f10277c05e409df071f0277c07541381045782ae8115e054e045781568115e0ab2045784308115e06da045782d08115e0f6a045781df8115e0a96045781cb8115e0552045783258115e0b3e045781578115e1a1a045781558115e0f86045783468115e0d12045783428115e0d020457814b8115e0532045781478115e026a045784ab8115e195a0457865b8115e00a6045781f58115e0786045781fc8115e1a9a045784788115e0e32045780f78270208570d8b0215c0abc085702a90215c1694085707d90215c364408570299031e40f4e061603d383da80f4e077e03d3832580f4e0b5203d382ab80f4e183203d382f280f4e1ad603d3848080f4e135203d3865980f4e121203d3830580f4e05b203d381d880f4e146a03d3843a80f4e106203d3808280f4e076a03d380fa817e202b302af00acc0aa402b30d0d00acc0aac02b3050b00acc03d402b30cad00acc0a3c016d002382d08008e0f6a002381df8008e0a96002381cb8008e054e002381548008e0c96002382cf8008e0002002380fb8008e1b16002383b18008e0b4e002382d28008e133a002383608008e055e002381c98008e0046015981e9805660856015984ab8056602b2045782748115e09de0457827a8115e09ee045782898115e0a22045782858115e0a1e0457807a8115e195a045781478115e02b60457822b8178e0fb205e384788111a08af0d8b022bc1f0c08af068d022bc1a2408af0685022bc1a0408af067d022bc0ffc08af0401022bc104408af0ac5022bc353408af0027022bc069c08af0b59022bc2a6408af039b022bc0e7c1711015b82d08056e0b4e015b82d28056e133a015b84f68056e15a6015b83ec8105202b3042b00acc255c02b303d300acc0e5c02b307b500acc1d8c02b305a100acc169c02b305a500acc267402b303bf00acc0a9c02b302a900acc192c02b306c100acc152c02b3059f00acc362c02b3000100acc07dc02b3002300acc0abc02b302ad00acc343402b302ab00acc0e4c02b3060500acc155c02b3015900adc369c02b7045b00adc2bbc02b7049500adc2e4c02b7050500adc014c02b7010500adc044c02b701a300adc1c8402b703a500adc05ac02b7061900adc1d4402b708b900adc214402b7036f00adc0e0c1159015982d0805660f6a015981df805660a96015981cb80566054e01598154805660c96015982cf805661b1601598686805660726015981de80566023e015984c7805660242015982d3805660b4a015982ab8056608ae015983958056607ee015983d2805660866015986a6805660a0a01598029805660f760159808280566140601598086805660226015980fa805660d1601598343805660d060159833f805660cf60159836b805660cea0159864880566115a015981c18056609c2015980ac8056e02b605e3835f81b3a08af05a1022bc1ed408af03bf022bc152c08af0397022bc0a9c08af02a9022bc192c08af059f022bc000408af01f7022bc362c08af02af022bc0ab408af0d0d022bc0aac08af0393022bc0ef408af011f022bc263c08af0121022bc1d8c08af05a9022bc169c08af05a5022bc155c08af0507022bc115c0bc7068b02f1c26440bc7068702f1c33840bc7068302f1c19fc0bc7098502f1c19ec0bc70d4d02f1c27ec0bc7005302f1c04140bc7010d02f1c044c0bc701a302f1c07d40bc7071b02f1c1b5c0bc7067502f1c32440bc708ad02f1c0e0c0bc704e102f1c0e7c0bc7015902f1c056c0bc7080902f1c1b3c0bc702d502f1c0b5c0bc706bf02f1c21440bc70c2702f1c18640bc7016b039041386112e04e1857e813860762095c822bc168408af07b5022bc0efc08af054b022bc0e5c08af02a7022bc0aa408af064b022bc167c08af0d8b022bc0abc08af02ad022bc343408af02ab022bc0e4c08af03bd022bc047c08af0763022bc16a408af0a03022bc305408af0c7d022bc1a7c08af04570270c350c09c303ab0270c353409c30a050270c333408a9045782838115e0f6a045781df8115e0f86045783468115e0d12045783428115e0d02045782ac8115e0aba045782ab8115e03ea045780fe8115e020a0457831e8115e00a6045783ec8115e10da045784788115e13f6045781f88115e07f2045781ce8115e0dc6045786708115e1abe0c848215c0f4c085703970215c1ed4085707630215c1684085705a70215c16940857099d0215c0efc085702a70215c0aa40857064b0215c1b040857054b0215c167c08570d8b0215c0004085701f70215c008c085702af0215c0e4c085703bd0215c1f54085702990215c0a4c085704870215c1184085704510215c2644085704830215c32b408570d4d0215c069c08570a030215c142c08570d970215c071c08570a810215c07f41a3d) (ReplayFast.packedGroup 3 0x5a102f1c169c0bc705a502f1c26740bc709ed02f1c13d40bc7045902f1c11a40bc70abf02f1c04e41b4904f58537813d603fa09108277c0f6409df03cb0277c0f5c09df0d4d05f44115e0aa6045782a78115e1b36045785c4821aa07a70d8b01e9c169c07a705a501e9c255c07a7081b01e9c014c07a70b8901e1405660616015981548056605560159845e80566055e01598156805661a1a015983da80566077e015982d3805660b4a0159860c80566016e015984808056605320159816980566103608088011c0004004705a10011c1ed4004703bf0011c152c004703970011c0a9c004702a90011c192c0047059f0011c362c004702af0011c0ab400470d0d0011c0aac004703930011c1d8c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d383b180f4e0b4a03d3845e80f4e061603d380ac80f4e085603d381e9813be147204ef814c813be052604ef85d3813be195a04ef81d7813be08ae04ef81cf813be044e04ef82778178e060605e386328178e102205e386ac8178e073a05e3816c8178e06f205e3841d8178e076205e382f181bee091e06fb80ad81bee027206fb85e882eea0bc7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d381df80f4e004603d381e080f4e000203d382d080f4e0a9603d381cb80f4e054e03d3815480f4e0c9603d382cf80f4e055e03d3815680f4e1a1a03d3815580f4e0726) (ReplayFast.packedGroup 0 0x3d383da80f4e077a))))))
def a2 : List (Nat × Nat) := [(17,0xfe070830417e093040013809a041), (172,0x1fc0f907083381920c105f824c082020), (173,0x3f81c20c104981f80f801c), (489,0xfe07c83841820bf049820009a041), (555,0x2000e106f036019c0c906082b813e093), (624,0x18d02fc11e05c029812608003f81b80bc04101f007c03200e), (634,0x8003f81f40ec07402f013408203b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19f037dc1db40df70291037dc32b40df7036f037dc115c0df704ff037dc255c0df703d3037dc16840df7054b037dc0e5c0df702a7037dc0aa40df7064b037dc167c0df70d8b037dc34340df70393037dc05740df706fb0383c04140e0f010d0383c07d40e0f0afd0383c225c0e0f01a701fb41bee0c7a06fb802981bee0fb206fb81fb81bee0e6e03f8822bc067c08af0957022bc10ac08af03d3022bc008c08af0001022bc168408af07b5022bc0efc08af054b022bc0e5c08af02a7022bc0aa408af064b022bc167c08af0d8b022bc1d8c08af05a7022bc169408af099d022bc1b0408af02af022bc343408af02ab022bc0e4c08af03bd022bc047c08af05a9022bc155c08af0457037dc2a440df70683037dc1a1c0df7068b037dc280c0df70c15037dc31bc0df707bb037dc1a7c0df7095b037dc1e940df7070f037dc141c0df70d43037dc07d40df701f9037dc04140df70d3f037dc014c0df707a9037dc0f0c0df703eb037dc1e341999045784ab8115e0f6a045781de8115e077e045781e08115e1b16045781578115e055a045781548115e1a1a045781558115e0726045783e18115e0d1a045783448115e0d0a045783408115e0cfa045782a98115e0a9e045781c58115e188a045780108115e10b2045781688115e1596045781ec8115e0f2a045782828115e00a6045780ae8115e051e045785b9832b205a30bed05c44067e0f6a019f81df8067e055e019f82d08067e0a96019f81cb8067e054e019f81548067e0c96019f82cf8067e055a019f82158067e1b2a019f81ce8067e07a6019f81de8067e0046019f81e08067e1b16019f83b18067e0b4e019f82d28067e133a019f83608067e1a1a019f81558067e0726019f83e18067e0d1a019f83448067e0d0a019f82af8067e0aa6019f82a78067e0ab2019f851c8067e0532019f81498067e1b36019f822b8067e195a019f81b78067e10d6019f81688067e05aa019f816b8067e1016019f81b68067e033e06fb84cd81bee0dce06fb82f181bee188a06fb86cf81bee0c2606fb847881bee0c1606fb846b815f2033f02ad00cfc0aac033f05a100cfc1ed4033f03bf00cfc152c033f039700cfc0a9c033f02a900cfc192c033f059f00cfc0abc033f03bd00cfc008c033f03c100cfc10ac033f0a3900cfc115c033f02d100cfc0b5c033f054f00cfc154c033f0d9b00cfc21ac033f080b00cfc0db4033f02d500cfc0e6c033f036f00cfc0a4c033f0cad00cfc362c033f029900cfc258c033f0d9500cfc0f4c033f076300cfc169c033f05a500cfc2674033f06c100cfc3434033f039300cfc1814033f055f00cfc1564033f019f037dc184c0df708f1037dc235c0df7057d037dc0e040df7060b037dc21440df70383037dc1bec0e0f0ac10383c1cac0e0f0737022c41bee188a06fb845681bee167206fb80dd81bee088a06fb822381bee160e044880cfc0db4033f096300cfc0e74033f07b500cfc0efc033f07c300cfc1a34033f068900cfc1a14033f05a700cfc154c033f054b00cfc1684033f055700cfc2094033f07e100cfc326c033f061900cfc1bec033f0c4f00cfc19ec033f0a1500cfc19fc033f06e500cfc1a0c033f0c4500cfc22b4033f068700cfc067c0e0f068b0383c35540e0f0aa90383c0ccc100d06fb830281bee0aae06fb808281bee021606fb808981bee09de06fb857981bee07fe06fb826e821ea09df0c450277c01a41159042b81e9810ae0f6a042b81de810ae077e042b8011810ae0782042b8000810ae0b42042b82a5810ae072e042b8153810ae0552042b8325810ae0b3e042b86c5810ae055e042b8156810ae1a1a042b8155810ae0726042b82d3810ae0b4a042b81cf810ae1036042b8113810ae1472042b814c810ae0526042b84b1810ae195a042b8215813be09de06fb821b81bee0fb206fb837d81c1e07aa070781e581c1e0f2a070783be81c1e034e0707808281c1e03ea095e837dc1f640df70293037dc32b40df70299037dc0aac0df702af037dc0a9c0df702a9037dc28e40df705a1037dc1ed40df703bf037dc152c0df70397037dc192c0df7059f037dc362c0df702ad037dc34340df70393037dc1f0c0df7068d037dc1a240df70685037dc155c0df70303037dc20440df70c9d037dc22e40df70bed037dc20540df7036b037dc0db40df70619037dc0e740df705e3037dc1bec0e0f0c4f0383c19ec0e0f067f0383c1b940e0f06830383c364c0e0f06870383c280c0d1506fb82f181bee12c606fb808281bee021606fb808781bee022a06fb837d81c1e0822070781ff81c1e00d20cfe837dc21ec0df704f9037dc13740df7089f037dc01a407d505e384b18178e07da05e382008178e00b605e3826e8178e020a05e38085821ea03db061900f6c258c03db07c300f6c1a3403db068900f6c1a1403db055700f6c17e403db01f500f6c07b40bc701f302f1c04140bc70b6702f1c2854189d043782d0810de0a9604378325810de0b3e043782af810de0ab20437846b810de07ae0437821b815f209df05a10277c152c09df03970277c192c09df059f0277c157c09df05590277c0edc09df08d70277c15f409df04370277c0f5409df073703ca410de0b4e043782d0810de06060437845c810de17da0437840a810de0c160437847882092085705a50215c1ed4085703bd0215c0efc085703c10215c169c0857081b0215c0a4c08570cad0215c0a64085702ab0215c0abc085702a70215c0aa408570a390215c089c085700010215c16840857054b0215c0e5c0857064b0215c167c085707630215c2674085706c10215c0ab408570d0d0215c0e4c085701210215c155c085703d90215c10dc0857095b0215c116c0857046b0215c0c0c085708110215c3274085708b90215c2fb4085707bb0215c1c2c085708150215c0dac085702d90215c0db4085706190215c280c0857039d0215c1a2c085706870215c1a0c0857067f0215c19ec085706d70215c19d408570d630215c315c08570da10215c1124085703b70215c23c41049) (ReplayFast.packedGroup 3 0x89280c4c0f4c031305a500c4c1ed40313045700c4c1e74031308ed00c4c067c0313095700c4c10ac031303bd00c4c0efc0313002300c4c0f04031305a100c4c152c0313039700c4c0a9c031302a900c4c192c0313059f00c4c362c031302af00c4c0ab403130d0d00c4c0aac0313039300c4c1d8c031305a700c4c2674031305a900c4c155c03130b8900c4c2fb40313039b00c4c0b2c031302d500c4c1db40313025b00c4c097c03130ccd00c4c212c031305c100c4c0e9c0313070700c4c1bec031309df00c4c06240f51070783da81c1e0f3a0707827f81c1e0c0a070782ab81c1e15de0707824a81c1e00a60707867d81c1e17720104837dc1ed40df703bd037dc0efc0df70023037dc0f040df7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18983da80626077e018982a580626072e0189815380626055201898325806260b3e018986c5806261a1a018981c980626077a01898090806260f8601898346806260d1201898342806260d020189833e80626033e018984ab8062608ae0189827f806260312025b85658096e07b2025b84a58096e00a6025b80138096e02ba025b80828096e021a) (ReplayFast.packedGroup 0 0x626004601898000806260b42))))
def a3 : List (Nat × Nat) := [(196,0xfe070830417e093040013408203c), (246,0xb605702a013809804982000fe07a03b017808203e01e00dc060008), (360,0x2000e106f032418a0c1058028012208e), (539,0x4001f80f8070833018a0c105e02e01600a004982380f8010), (631,0x1c5c25c0fe049813c07c03701800bc05200e), (753,0x5b0270130093040017008203e01e00d806000c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7182a5801c6054e00718154801c60c96007182cf801c6055e00718156801c60556007182d3801c60b4a007182a9801c60c720071830d801c6060200718670801c60fb200718038807de103601f78113807de033e01f7864e807de102201f783f0807de05b201f781998201a033f03d900cfc080c07a900718180801c619a200718325801c60b52007182af801c60ab2007182ab801c61b2a00718404801c605aa0071816b801c6100e007182ea801c60666007181a8801c60b82007182be801c60ba2007184288182a0047001b0011c03fc004700f70011c0004004705a10011c1ed4004703bf0011c152c004703970011c0a9c004702a90011c192c0047059f0011c362c004707630011c169c004705a50011c2674004706c10011c0abc004702ad0011c3434004702ab0011c0e4c004703bd0011c04840047011f0011c154c0047054f0011c155c0047029b0011c0a7c0047060d0011c0a5400470dbb0011c008c00e303c10038c216400e3019f0038c0b4400e30aab0038c0f1c00e3007100fbc19ec03ef0c6f00fbc19fc03ef068b00fbc1a1c0d05019f814a8067e195a019f83da8067e077e019f81558067e0552019f81538067e055e019f86dd8067e0c1a019f814f8067e0536019f807f8067e01ee019f86c58067e055a019f86868067e0726019f81cf8067e06ae019f80388067e0606019e8038c32b400e307c30038c1a3400e306890038c1a1400e306810038c19f400e305530038c153c00e3054b0038c155c00e303c90038c2b2c00e307950038c0f2c00e303c70038c0f4400e3094b0038c1b6400e300270038c139c00e3018b0038c2d7c00e306770038c2a2400e30071035b4067e0a9e019f82a98067e0f6a019f81de8067e077e019f81e08067e10b2019f86c58067e101a019f845c8067e17da019f84088067e06da019f830c8067e05b2019f841d8067e0c4a019f83ec8067e033e01f78107807de0f5201f7822a807de081a01f781f9807de08c601f78211807de0e1601f78010807de00d20d6080cfc0fdc033f046700cfc109c033f073502084008e0b42002383da8008e077e002382a58008e0b3e002382a98008e0a9e002380fb8008e04be0023818a8008e06ae002381e78008e10b2002382408008e17da002384088008e041e0023816c8008e10760482800dc0004003705a1000dc1ed4003703bf000dc152c00370397000dc0a9c003702a9000dc192c0037059f000dc362c003702af000dc0ab400370d0d000dc0aac00370393000dc1d8c00370553000dc153c00370023000dc0a6c0037029f000dc183400370295000dc36ec00370963000dc32b40037050b000dc006c033f01f700cfc067c07a704e701e9c097c07a7031501e9c0fc407a703cf01e9c216407a7045101e9c22e407a7061901e9c01a407a7041f01acc014c06b3002701acc041406b30115005a4097e0b42025f82a58097e0b3e025f80fb8097e0aa6025f82a78097e1012025f81658097e0616025f812d8097e079e025f842c82fb204b705a9012dc169c04b705a5012dc154c04b70557012dc194404b702ef012dc1bfc04b705df012dc16e404b708dd041a4067e03ee019f82858067e1b16019f84b18067e0f6a019f81df8067e0b52019f85c38067e08c2019f82258067e130e019f81f68067e08ca019f83ca8067e08c6019f818a8067e1b52019f83418067e00a6019f834f8067e1712019f81b78067e0d0e019f80828067e0736019f81858067e0d16019f80898067e08ce019f85018067e14ea019f83928067e13a6019f838a8310200370023000dc0a5400370cad000dc142c003705a1000dc1ed4003703bf000dc152c00370397000dc0a9c003702a9000dc192c0037059f000dc362c0037029b000dc258c003702ab000dc0abc00370dbb000dc18340037029f000dc0004003702ad000dc343400370393000dc0ef400370121000dc16a400370553000dc153c00370557000dc0f0400370859000dc062400370303000dc2fb4003702d1000dc20440037080d000dc22e400370815000dc0e7c00370359000dc0d5c0037036b000dc0b3c003702d9000dc0db400370619000dc23a40037039d000dc212c0037083b000dc1704003703a7000dc006c033f0b8700cfc0fb4033f046700cfc118c033f05e300cfc014c033f013900cfc05ac033f07d900cfc2edc08d1001b830c8006e0f6a001b81df8006e077a001b80908006e0f86001b83468006e0d12001b83428006e0aae001b800d8067e154e019f83e38067e0832019f82118067e084e019f850a8067e0cea019f80c58067e02d6019f86b182a5200370cad000dc1f0c0037068d000dc1a2400370685000dc1a0400370557000dc006c033f063d00cfc014c033f08f100cfc27ec033f03eb00cfc1b8c033f0021062b4006e195a001b82738006e0a16001b84b18006e0f6a001b81df8006e077a001b80908006e0ec6001b83e18006e0d1a001b83448006e0d0a001b83408006e0cfa001b81b98006e0aae001b80828006e0216001b85888006e0036019f84fd8067e158a019f81f58067e11e20c54800dc04540037010d000dc009c00370afd000dc02c4003700b5000dc006c033f054503d040626195a018982858062612c6018983e1806260d1a01898344806260d0a01898340806260cfa018982a9806260a9e018982a5806260aae018981e4806261596018983ca806260796018981e38062607a20189836c8062600a6018980138062609ce01898010806261512018980c5806260cee01898082806260d6e018980898062600e208ac8011c0004004705a10011c1ed4004703bf0011c152c004703970011c0a9c004702a90011c192c0047059f0011c0abc004702ad0011c0aac004703bd0011c1f0c0047068d0011c1a24004706850011c1a040047067d0011c169c004705a50011c154c0047054f0011c008c031303c100c4c0f4c0313018900cfc144c033f051100cfc142c033f0cad00cfc0a44033f0c4900cfc2164033f081b00cfc0b44033f043700cfc1f64159d) (ReplayFast.packedGroup 3 0x181cb800060f6a000181df800060b52000182a5800060b42000182ab800060726000181558000605520001868680006055a0001815380006055e00018325800060b3e000180008006e00360023807b8008e01fe00238011801c600e20159845e805660616015980ac8089e016e022785da8089e05ee0227814b8089e0532022781478089e076e022783ec8089e0bca022786b58089e1202022784048089e102a0227809a8089e12ae022786568089e0c6e022781668089e073e022781ce8089e0c16022782e08089e146a022784188089e0bba022782ef8089e0bc2022785ec8089e0fd2022781b78089e06da022780fb8089e02b6022781038103203ef003705b2401c60b42007183da801c6077e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99d000dc27b4003705a9000dc157c0037055b000dc154c00370559000dc152c00370557000dc2ddc00370639000dc1664003707d9000dc179400370587000dc15f40037064b000dc167c00370901000dc364400370637000dc0c9c0037079d000dc09fc003705c1000dc31340037060b000dc09540037032f000dc182400370253000dc1d040fd1) (ReplayFast.packedGroup 1 0x3703bb000dc000400370397000dc1ed4003703bf000dc1684003705a7000dc16940037))))
def a4 : List (Nat × Nat) := [(0,0x1c20c105f824c09a041), (13,0xfe0780384182093047820409a041), (196,0x3c01740b60570278130093048020009e04101f00c0020004), (207,0x3f81f00930480204082010), (251,0xbc05c01f00f007602000f807401c00c), (301,0x8003fc1f00e406f034019e0cc06302d812604e), (303,0x4001fe0e407083781980c505b02c015c0a004f024c09c010), (428,0x5b020008203e01e00e006e032018009803e019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3010063c18bc018f08150063c0b54100500b783da802de0c4200b78104834520047054b0011c168400470dbb0011c192c0b3d001b807f8006e01fa001b81dd8006e0002001b83da8006e077e001b81de8006e0242001b83b18006e072e001b82d48006e0b4e001b82d28006e0ab6001b82a98006e06e6001b82a58006e0b42001b82ae8006e0aae001b800d8008e10de002384ab8008e004600b7815c802de057a00b78159802de047200b7811b802de046a00b78325802de0e8200b782cf802de016e00c781d68031e19c200c780ac8031e04aa00c781808031e117a00c786688031e103600c781db8031e1ace00c780cf8031e075600c784f78031e040200c7814f8031e079200c781928031e100e00c782ea8031e0b8200c782e88031e10a200c783008031e05ae00c784328031e069e00c786578031e085600c781018031e018e043780ae810de07ee04378219810de092204378395810de149204448215c1ed4085703bf0215c1814085705570215c2bbc08570da70215c056c08570037059e40f260f6a03c986b380f26053e03c981df80f26077603c982d080f260a9603c981cb80f260c9603c982cf80f2619a203c981d580f26033e03c981d680f2601fe03c9807880f260c0a03c982af80f260ab203c982ab80f260c3203c9830580f260afa03c9821580f260f5e03c9840380f26069603c9869c80f26079204378577810de1b4e04378560810de02760b6e8215c0eac0857019f0215c1ed408570d670215c0efc0857064b0215c03fc085700f10215c03f4085703bb0215c1d8c085706050215c155c085703a70215c177408570d390215c0f24085706910215c2bbc08570da70215c2b040857013b05cb40f2601e203c983da80f260b4e03c982d280f260b4203c9810180f26018e03c986b681caa053f046b014fc080c08cd02018199808060e62020183eb81fa2016f07b5005bc0efc016f064b005bc03fc016f00fd005bc0eec016f05a1005bc169c016f05a5005bc2674016f09ed005bc16a4016f055f005bc156c016f0557005bc2ddc016f0639005bc1794016f0d6b005bc02dc040306370100c24040403079d0100c09fc040305c10100c0c9c040306030100c182c040302490100c28d40fd10023800d8008e0776002380008008e072e002383da8008e077e002382d08008e0b4e002382d28008e133a002384f68008e0b52002382af8008e0ab6002382a58008e0aae002380118080616ee0201831c808060b32020182c3808060bca020186b5808060c9602018161808060b3e0201831b80806174e02018480808060b82020183ce8080604fe02018193808060c0602018303808061746060a8011c1ed4004705e70011c0e5c004700230100c15bc040302b10100c16640403061b0100c22f40403047d0100c08040c41002381cb8008e0046029f803880a7e0002029f82ae80a7e0ab6029f800d80a7e10de029f84ab80a7e01fe029f81dd80a7e0f6a029f81df80a7e0b4a029f82a580a7e0b42029f80ac80a7e053e03c9832580f26058603c982cf80f2604ce03c9813980f26191a03c9862680f260d0603c986c880f260d0e03c9834580f26140603c983dd80f2612b603c9810181e92053f03bb014fc1ed4053f03bf014fc169c053f05a5014fc15d4053f02b7014fc15fc053f0587014fc160c053f0619014fc0a5c053f081b014fc0a7c0793062b06c640a7e0776029f83da80a7e077e029f830280a7e0a96029f82d080a7e0b3e029f812a80a7e0602029f86ca80a7e1012029f864480a7e05aa029f81d580a7e100e029f81d480a7e0666029f81a780a7e195e029f81ab80a7e0406029f823580a7e1582029f853281122052f03bb014bc152c052f05a1014bc242c052f075903ba4006e0776001b80008006e0f6a001b81df8006e0ab6001b82a98006e0a9e001b82ae8006e00360297811380a5e053e029781e480a5e07a60297816180a5e052e042b82f7810ae0b0e042b8129810ae10b2042b8183810ae12160cc881e9c1ed407a703bf01e9c154c07a7054f01e9c0ae407a7023901e9c08b407a70ce1030e40f26053e03c9800080f26003603c9811380f26077603c983da80f26077e03c982d380f260b4a03c981e480f4e057203d3811680f4e19c2081a81e4c006c0793000101e4c089c0793029f01e4c19340793039701e4c008c0793007101e4c0564079303bb01e4c0e84079307b501e4c0efc0793054b01e4c0b0c0793029701e4c15d40793057f01e4c161c0793058301e4c094c0793061901e4c0c1c0793073301e4c202c0793062701e4c0b5c079302d901e4c332407930c8901e4c20540793080701e4c1db4079303ab01e4c0ea40793033301e4c0d3c07930caf01e4c0d5c0793020301e4c1ecc0793046b01e4c29940891035782d380d5e0b4a035782d080d5e08ce0357839580d5e14ca0444814fc0004053f001b014fc089c053f07b5014fc179c053f0397014fc15bc053f0599014fc186c053f08bd014fc11f4053f0201031040a5e00020297800d80a5e044e029781cb80a5e00460297803880a5e0776029783da80a5e077e029780ac80a5e0586029782c180a5e04aa029783158363204ab05a9012ac152c04ab05a1012ac155c04ab059f012ac1e3404ab030106444094e0aa6025382a78094e10ae0253864b821aa044f05530113c153c044f02670113c0af4044f02770113c215c044f0c970435405660776015983da80566077e015982d3805660a96015982d0805660c3601598412805660b0e01598325805660b3e015981858056606020159845e80566057a08148038c165c00e307d903b94008e0776002380008008e072e00238011801c60b2e007183ec801c6046a0071830d801c60b0e00718523801c618720071813781d72004703bb0011c0004004703970011c1ed4004703bf0011c16a4004705530011c152c004707410011c1f84004703070011c09dc004705950011c295c004705710011c161c0047061b0011c0ccc00470d4f0011c1cc4004708050011c170c0fad) (ReplayFast.packedGroup 3 0x9783828025e010e009784438025e012e019f804e8067e12720a4080acc169c02b305a100acc235c02b3082500acc0c2c102900c7800d8031e0c1a00c7807f8031e01e200c7807b8031e077600c780008031e0f6a00c781df8031e077a00c780908031e023e00c782f38031e072e00c783e18031e0d1a00c782d38031e0a9600c782d08031e148e00c780118031e0b2a00c782cc8031e0b1e00c781598031e104a00c786568031e018e015982cf805660d52015984c18056612920159831080566080a0159868480566083a015986a5805661216015983bf805660d0601598366805660cea015980aa80566006e015980078056618de0159819c80566130a0159864882d92018f03bf0063c189c018f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26f004bc31b4012f0273004bc1864012f0635004bc32b4012f0267004bc1ed4012f03bf004bc0ef4012f0121004bc1d8c012f07c3004bc1a34012f0689004bc1a14012f0605004bc16a4012f0557004bc3234012f094b004bc1a0c012f0687004bc1a2c012f0a03004bc3054012f07b1004bc1a7c012f009700cfc266c033f03cb00cfc2d0415e5) (ReplayFast.packedGroup 0 0x4bc09dc012f02bd004bc0ac4012f))))
def a5 : List (Nat × Nat) := [(13,0x3f81c20c1049820409a041), (17,0x2000ff07883841980c505e02e0160093), (56,0x1c20cc060827412608c), (75,0x3c41c80c105b02c413c09804981980bc058027813408203e01e00c004001f), (91,0x3f01f00cc064024c102041), (99,0xf107083041700b0049820409a041), (172,0x4001f80f507203841a00cc0648280138093), (275,0x3c41820be058824c11e041), (297,0x17c0ae050024c12008f), (331,0x3f41e20cf06282c0126081), (335,0x3f81f00b60498204082036), (427,0x1f00b605702b012607803701b0076029), (489,0x2000f107083041780b0050824c11e041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9900d9c02e4036701b30101c083c040707a90101c251c04070aa90101c118c040704d10101c19d40407068b0101c1f340407027f0101c1b14040706870101c0e0c040706830101c080c041303850104c2eb4041309f10104c110c04130c9106174080e0c32020386268080e02ca020381c58080e114e020382718283203670d8b00d9c1834036703bf00d9c0ef40367012100d9c157c0367055b00d9c119c0367003300d9c1f340367027f00d9c231c03670d9d03014032e0b3200cb82d48032e0aae00cb82f28032e1ad600cb831b8032e061600cb84848032e106200cb851a8182a017304dd005cc00dc01730925005cc032c017300b900d9c01240367004100d9c0efc036703bd00d9c047c036705e700d9c009c03670adb00d9c233c03670b0d00d9c25640367051d00d9c1514036701b30101c14b413d5019f800c8067e006a019f83ec8067e0b32019f82d08067e0f6a019f81df8067e0a96019f81cb8067e0bce019f80638067e0b3e019f86c58067e0036019f83068067e01fe019f80788067e01fa019f807c8067e01ee019f81dd8067e0002019f82d48067e0aae019f82ba8067e0572019f82bf8067e0b0e019f80cf8080e041e020382068080e07e6020382118080e08c60203826e8080e04020203869c8080e19e6020382408080e0ca20203818a81fea040303b50100c0d1404030cad0100c00dc040309590100c032c1249019f82d08067e0f6a019f81df8067e0a96019f81cb8067e0b3e019f81de8067e0242019f80198067e08ce019f81fb8067e0822019f82138067e0606019f826e8067e033e020181da80806068a0201865680806006e020184ac808060196092480cfc1044033f05a100cfc1ed4033f03bf00cfc152c033f039700cfc167c033f0d3900cfc20bc033f003700cfc0e74033f0b3700cfc2cf4033f036f00cfc36a409050035807f800d601fa0035860c81892005303bb0014c000400530a470014c1684005307b50014c0efc0053054b0014c0e5c005305e70014c0064005300c70014c167c00530d8b0014c006c0053060d0014c03fc005300fd0014c03e4005300f70014c0ef4005301210014c16a4005305570014c312c005305990014c08e400530029001ac00cc006b05e5001ac35ac006b0637001ac2404006b05c1001ac0c9c006b0343001ac182c006b0a350418400a6003600298000800a618960029811c800a60b32002981dd800a6148e002982d0800a60f6a002981df800a60a96002981cb800a60bce0029800c800a6018e002982cf800a61b1600298306800a607720029807f800a601e20029807e800a601f20029807b800a6077a00298090800a606e600298107800a6091200298206800a607e6002984a3800a607a200298211800a609ba0029833a800a613de00298014800d6006a019f85a68067e0f820a20801ac0034006b04dd001ac04ac006b013b001ac248c006b0041001ac0124006b0adf001ac224c006b0889001ac14bc151500298554800a60d1600298343800a60d0600298006800a6128e0029833a800a609ba00298244800a61856002982d0800a6077e002981de800a6023e002984c7800a60242002982d4800a60b4e002982d2800a60abe002982ad800a60aa6002982a7800a60a96002982ab800a6004e00298014800d6004a003584c3800d60d9e00358355800d60f9a0035835f800d6006a019f85a68067e0b82019f80a78067e16ca019f809d8067e0686019f81cf8067e0902019f832881fea006705530019c153c0067054b0019c155c006703f70019c1e94006704330019c122c006704110019c109c006703d50019c1eec006704dd0019c00340067013f0019c280c0067068b0019c1a1c006706830019c19fc0067067b0019c1b5c006706750019c325400670c930019c2d340067003300cfc1f04033f06ab00cfc009410f900c783da8031e077e00c783138031e0b8e00c786788031e041e00c781068031e08f600c783208031e0b0e0d6a800cc006c0033060d000cc03fc003300f1000cc03f4003303bb000cc0004003307b5000cc0efc003303bd000cc04840033011f000cc179c00330397000cc1f0c0033068d000cc0064018f02b70063c15fc018f05850063c160c018f00970063c189c018f0d4b0063c170c018f05c50063c253c018f090b0063c1dfc018f06a90063c117c018f0d130063c1cc4018f04770063c0eac018f03390063c1a0c018f00270063c0c1c018f0c6f0063c252c018f044f0063c285c16bd009782d28025e0a96009782d08025e0b3e009783178025e0602009784018025e100a009785718025e0f5e009782eb820ca0033001b000cc0eec00330001000cc0e5c003307b5000cc0efc003305a9000cc16940033055f000cc15640033054b000cc168400330557000cc031c00330267000cc0ac4003302bd000cc09dc00330273000cc09bc0033064b000cc313400330c6d000cc182c0033059f000cc18bc0033057d000cc0c0400330159000cc0064012f034d004bc0d44012f0c31004bc2b8c103d001981cb8006607760019806380066057a001983da80066077e00198158800660c960019813b8006604de00198636800660b42001982a5800660b3e001982af800660ab200198139800660c16001982be800660602001980ac800660036001983178006618f60019813380066000200198626800660c320019831a80066195a001983068006601fe001980788006601fa0019807c8006601ee001982d4800660aae001983cd80066102a001981cf80066062a001981cd8006605aa0019840f800660652001982e08006607460019800c8025e08c2009781f88025e079e0097820f8025e0812009782208025e004e0097800382da200330277000cc0af4003302b1000cc09bc00330c6d000cc09cc00330619000cc099c003307c3000cc1a3400330689000cc1a1400330681000cc19f400330605000cc155c00330097000cc106c00330acd000cc0f9400330419000cc2b1c00330af9000cc01a400330007000cc006416ad) (ReplayFast.packedGroup 3 0x2982d0800a60f6a002981df800a60a96002981cb800a60bce00298063800a60b3e002986c5800a6003600298306800a6077600298065800a601320029807c800a6005200fd8211803f6041e0426807cc0fdc01f3020f01f940266081a0099810781042005307b50014c0efc005303bb0014c16840053054b0014c0e5c005305e70014c0064005300c70014c167c005300350014c067c005300cb0014c0004005305990014c34e400530029004cc0af4013307d9004cc1d8c013305a7004cc16940133099d004cc1b040133001b004cc03fc013300f1004cc03f4013300f9004cc03dc013303bd004cc0484013303a1004cc157c0133055b004cc0dcc013304dd004cc00dc01330925004cc01e40133))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8b0014c00d4005307d90014c067c00530029007ec0d1401fb0343007ec32b401fb05c1007ec1f3401fb00fd00d9c17940c6d00fd807e806ce0f6a01b381b9806ce013201b3807c806ce08ce01b3805c8109a01fb07b5007ec0dcc01fb03b3007ec083c01fb0099007ec03e401fb0423007ec02e408c5002980cf800a600320029801a800a60fb2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3bf000cc16a40033055f000cc156c0033054b000cc168400330557000cc0eec003300f7000cc03c4003300ff000cc006c0033060d000cc0064005300c70014c167c0053) (ReplayFast.packedGroup 0 0xcc0004003307b5000cc179c00330397000cc0e840033))))))
def a6 : List (Nat × Nat) := [(12,0x1c20c1049820409a041), (25,0x3e01e009e04e026012609003c013408a03c01c00c0040004), (26,0x1f80f0060824c102041), (75,0x4001fe0f107203841980c505f02d8160093), (76,0x3e01e009c049820408201c), (92,0x38a081030013408203e01e00ec06e02000f8074032012), (99,0x3c01ca0c10498204090041), (101,0x2000fd07d03e41c20c90628304170093), (124,0x3e01e00980498204082018), (256,0x1c507f83f41f609302680f8078037010007c03a014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77809f801de13ee007780ea801de00ee00bf868f802fe076a0d388046c08e4011b02710046c0c0c011b075104054020602fa00818660802060a96008182a980206072e008183f0802060b4e008182d080206104a008183da802060c4e0081846b802061b160081800c802060002008183e1802060d1a00818344802060d0a00818340802060cfa00818302802060b52008182ab802060aee00818158802060b1e0081815980206056a00818656802060cb60081801580206154a0081852d80206158a0081820780206082600818208802060a0a0081834f802060a9200818368802060dba00818336802060cd20081804080236190a008d80ee80236020a008d806a8023601a6008d857d802360c1a0ac68040c19ec0103067f0040c1a0c010306870040c1a2c01030a030040c05f4010306270040c0efc010303bd0040c04840103011f0040c1d8c010307c30040c1a34010306890040c1a14010306810040c157c010305530040c153c0103054b0040c04ac010301310040c05340103065d0040c2aec0103065f0040c1b7c010306610040c1bac010300770040c2274010308190040c2704010304eb0040c020c010300810046c341c011b06f10046c1ec4011b06ab0046c2054011b06f70046c198c011b01250046c0b2c0de9007780ce801de03aa007782fb801de125607148015c32b40057017d0015c1684005707b50015c0efc005703bd0015c047c0057098f0015c0484005707630015c169c005705a50015c154c0057054f0015c152c005705570015c003c005700bf0015c05540057014f0015c10d4005704930015c0fe4005707c90015c141c005704dd0015c1eec00570a030015c1afc0057068b0015c1b3c005706870015c050c005706830015c19fc0057067b0015c1b5c005706750015c00ac00ef008f003bc023400ef0b0b003bc316c0d55002b821a800ae0aae002b83e4800ae0f76002b8501800ae0d16002b8343800ae0d06002b833f800ae0cf6002b836b800ae0cea002b8656800ae0aa6002b82a7800ae0a96002b844e800ae1032002b85f1800ae09d6002b827d800ae0106002b8040800ae1886002b830c800ae120e002b8355800ae18d6002b80b0800ae0356002b8015801de00ee0209806782d4a017f000f005fc32b4017f017d005fc02fc041304930104c0fe4041307c90104c141c041304dd0104c1eec0413087b0104c280c0413008f0104c042c0413068b0104c206404130be30104c0414041306870104c1864041300cf0104c034c041306830104c310c04130cab0214402fe001e00bf80be802fe17c200bf8104802fe144a00bf844e802fe017e020d8047831c2041304f90104c13ec04130b030104c07441735002983da800a60bce002981cb800a6077e002982a5800a60b42002982cf800a60ef60029868a800a60c4200298325800a60a26002980bc800a60b2a002982cb800a61a1200298202800a6001e002980aa800a6190a002980e8800a603aa00298581800a609f2089c800dc1ed4003705e7000dc0e5c003703bf000dc152c003705a1000dc18cc0037001b0014c167c0053077b0014c344c005305c70014c192c00530d6b0014c1654005305970014c3424005304050014c029c0053005b060c4006e06ce001b83198006e0032001b80008006e072e001b83da8006e077e001b82af8006e0ab6001b82ac8006e0aba001b800d800a60052020982cb808260ee60209811a8082610da020985238082606da020981ce80826071a0209860c8082601ea02098078808260c32020980d98082611e2020986ad808260442020982be8082610de020981d7808260406020980298082614a2020981fc8082607d2020985cd8082603aa0bee8101c1814040705570101c108c040704290101c2be404070b9b0101c075417dd01b3811a806ce0b2e01b383e1806ce0d1a01b38344806ce0d0a01b38340806ce0cfa01b382ad806ce0aba01b38636806ce04c201b38129806ce10de01b380cf806ce07ca01b3803182b32033f005500cfc014c159500f1811a803c60b2e00f186ce803c6175a0c6c8014c1ed4005303970014c00040053001b0014c0c2c005306270014c0d9c005306330014c16a4005305a70014c154c0053054f0014c1684005305570014c00a401e300fd0078c03c4033f0bbd00cfc1834033f0b7f00cfc2e64033f038d00cfc1704033f019f00d9c18640367032700d9c24240367060100d9c15e4036708df00d9c231c0367078500d9c338c0367061d05d14067e0002019f81cb8067e0b42019f86728067e173a0d028078c18cc01e303670078c1ed401e303970078c000401e3001b0078c03f401e300290078c0c2c01e306270078c169401e305a10078c2e9c01e30d530078c1e2401e300f100cfc1864033f0bb500cfc336c033f0b9d0681403f60f6a00fd81be803f61ab2077c8078c15ec01e3030b0078c0d9c01e306330078c1ed401e303bf0078c168401e303270078c307401e3083b0078c1df401e30bb10078c32ec1769002983da800a6072e00298000800a60036002982d3800a60b4200298412800a60c66002982af800a60ab6002983ce800a604fe00298609800a6005200f182bd803c601e200fd811d803f6183a00fd865d803f60efa0bf68078c157c01e3055b0078c000401e307b50078c1e7401e30c130078c0e5c01e3001b0078c0c2c01e303670078c18cc01e305a10078c186401e30c4d0078c2e7401e30d030078c1df417ed002982af800a60ab600298000800a60f6a002983ce800a61826002981cb800a6003600298185800a606ce002981df800a60b4200298400800a6121200298169800a60c3200298626800a6102a002985ce800a606fa0029868182ed20037030b000dc189c00370367000dc0efc003705a9000dc169400370553000dc152c00370557000dc1664003707d9000dc179400370d6b000dc032c00370637000dc24240037060b000dc170400370a57000dc28d400370343000dc178400370741000dc2e9c003707e9000dc09841899) (ReplayFast.packedGroup 3 0x6188015c33040057054b0015c154c005703970015c1f84005705a10015c1ed4005706270015c235c00570d8b0015c0064005700010015c0efc005703bd0015c16a40057055f0015c156c005705590015c1574005705570015c05f4005700810015c15f4005703810015c182c0057008d0015c01dc0057000f0015c00ac017f089d005fc1e24017f0287005fc0444017f0d53005fc0ed4017f0349005fc1834017f0a25005fc1704017f0429005fc1f34017f0a710234401de02fa007783e1801de0d1a00778344801de0d0a00778340801de0cfa007782d4801de0aae00778552801de081e00778209801de08220077833d801de0d3e0077833f801de0d0600778343801de0d1600778501801de159e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b86c5800ae0f6a002b8313800ae0032002b81df800ae077a002b83e1800ae0d1a002b8344800ae0d0a002b8340800ae0b42002b82ab800ae005600778371801de07d200778223801de088a007781fe801de09ba007780bc801de02aa00778642801de03a2007780ef801de15e20077843d801de155600778096801de011a007782fb801de02d6) (ReplayFast.packedGroup 0 0xae1982002b82a5800ae0aa6002b81cb800ae0fc2))))
def a7 : List (Nat × Nat) := [(13,0x7c83c01c20c105c024c09a041), (20,0x7e03e01e00c806082e01260800268104060020), (21,0x3f01f00ec07083241820b805602701260710268104060020), (70,0x1c80e106a03301920c506082a412208c), (120,0x38a10007083241820be05c02a413a093), (126,0x2000fc07c838419209c04c024c082021), (207,0xba4098048010404201f), (217,0x1c20c105f02c413a0980498240082021), (257,0x3f01e00ac04f024c10007402e013408203c01800a403c00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55f0002c156c000b05590002c1684000b055d0002c00a4000b06270002c362c000b08d70002c0014005703790015c165c005707730015c08d40057086d0015c15f4005700790015c0d84005703190015c354c00570d670015c17bc0057050b0015c258c005709570015c034c005701050015c04540057002b003bc124c00ef03f9003bc056c00ef0469003bc009c00ef01a70586400ae0032002b800d800ae0052002b86c5800ae0f6a002b8000800ae000a002b82cb800ae072e002b83b9800ae0b42002b8313800ae11ae002b82af800ae0ab2002b82be800ae00f2002b81b0800ae1ace002b84b1800ae1aa6002b8285800ae0aba002b811a800ae0ab6002b8436800ae0632002b82f7800ae12ae002b8069800ae020a002b80ee800ae073a002b82d3800ae0b4a002b84ce800ae13da002b82d4800ae0056007783d5801de0d6a0077803b8122a00f303bf003cc291c00f300f1003cc09340c1500778289801de1aa600778348801de01aa0077847f801de03ba01048015c165c0057055d0015c08d4005705590015c21b40057039d0015c0e5c005707730015c0db4005705a10015c1ed4005706270015c235c0057055f0015c15f400570d8b0015c0064005700010015c0efc005705a70015c16940057099d0015c27b4005705a90015c155c005701790015c00ac00ef03f7003bc1e9400ef0491003bc1eec00ef06a1003bc280c00ef068b003bc1a1c00ef0683003bc19fc00ef067b003bc01dc00f30619003cc182c00f308f1003cc093400f30aab003cc291c00f3013f003cc0d8400f30c5f003cc1a9c00f30d53003cc073c135d007782d4801de0b42007782d3801de0b4a007784ce801de13da007783da801de0c4e0077846b801de0abe007782ac801de0b2e007782be801de005600778248801de0d42007782ae801de046a00778436801de073a007781cb801de0ee6007781b6801de003200778000801de01e2007782b6801de06c200778222801de0d4e007786a9801de01aa0be08015c05e4005705130015c0e04005705970015c1574005702350015c15640057086d0015c0e74005703970015c1dcc0057036d0015c0064005700010015c1ed4005705070015c020400570c850015c1864005701dd0015c0754005700f10015c15b4005701050015c2274005703610015c354c005700d50224400160b420005800d800160f6a0005800c800160052000583138001611ae000583b1800160b4e000582d280016133a00058360800161b16000581de800160f8600058346800160d1200058342800160d020005833e800160abe000582ac800160aae00058015800160b2a000582be800160702000582b6800160c32000582818001600ee00058002801e6154a00798562801e6082600798208801e60cf6007980bc801e602d600798040801e60cfe00798095801e6029a00798341801e60bee007984c6801e60d0e007980e0801e60d16007983db83462000b05030002c1654000b00190002c0004000b05a10002c1ed4000b03bf0002c0ef4000b011f0002c263c000b01210002c1d8c000b05a70002c1694000b05570002c1444000b00930002c10d4000b04930002c0fe4000b07c90002c05ac000b04dd0002c1eec000b0a030002c1a2c000b06870002c1a0c000b067f0002c19ec000b06d70002c19d4000b00790002c2494000b0005005ec14a4017b012b005ec04bc017b06bf005ec17dc017b06cf005ec065c017b01c1005ec050c017b0aff005ec209c017b03b106b2401e60b42007982d3801e60b4a007984ce801e613da0079803c802f6033200bd8450802f60e4200bd8003802f617ea00bd81eb802f615a600bd81b08295a000b04dd0002c21ec000b013300024024e0a22009382818024e0f6a009381df8024e077a009380908024e0ec6009382a98024e0a9e009382a58024e0aae009380bc8024e02aa009380408024e07ee009383d28024e08660093826e8024e09a2009383dd8024e1406009383458024e0d0e009383418024e0cfe0093833d8024e0dae0093833a8024e012600bd80b1802f60f4e00bd8362802f6015e00bd80e8802f603a600bd8460802f60d5600bd8591802f60c8609868057c26cc015f08390057c0ed41a71009380aa8024e02f2009382d08024e0b4e009382d28024e133a009380028024e00f2009380cc8024e012600af8453802be111e00af829d81d7a000b04dd0002c21ec000b00050057c04b4015f08a70057c066c0bed009380cc8024e03a2009384478024e0a8208388002c1374000b05530002c153c000b054b0002c21ec000b08c10002c04b4000b06ab0002c17dc000b00050049c136401270197043e4020602f200818281802060a92008180b580206190a008185c58020603be008180e98020603c20081844780206114e00818450802061a32008183c38020617ce008180498020609aa0081828f8020603ca008180578020611ea008180d8823ca00ef002b003bc168400ef001b003bc1ed400ef0019003bc00a400ef0627003bc235c00ef055f003bc156400ef0595003bc15f400ef056d003bc186400ef0503003bc0e0400ef0d8b003bc1d8c00ef03bd003bc169c00ef05a5003bc267400ef09ed003bc1ea400ef040d003bc0fcc00ef0aa9003bc122c00ef0abf003bc144400ef04dd003bc1a2c00ef0155003bc1a1c00ef0683003bc19fc00ef067b003bc01dc010301750040c04cc0103075f0040c21ec010301650040c01e4010301b50040c229c0103053d03c3401de02aa007782a4801de09ba00778288801de003200778000801de0aae00778511801de190a007780e8801de03ba00778578801de124a00778082801de15560077805e801de14ae007781b08354a005700190015c006c005700290015c362c005707b50015c189c005703970015c1684005705a70015c16940057099d0015c27b400570cc10015c1f740057002b003bc103400ef03f3003bc122c00ef0abf003bc110c00ef000f003bc137400ef017f003bc055400ef087b003bc07441909) (ReplayFast.packedGroup 3 0xa6904f9400a60f6a00298000800a61aa6002983c4800a60036002986b3800a6071a002981df800a60b42002982d3800a60b4a002984ce800a613da002982af800a60ab6002982ac800a60aba002982cb800a6046a00298436800a6148e00298325800a6073a002983a4800a606320029846b800a619b6002982f7800a60afa002984ab800a6005200778015801de07e600778245801de15a200778231801de11fe007780d3801de004e007780ec82c32005703970015c05e4005700ab0015c029c005706190015c15b4005704450015c112400570ce90015c152400570b290220400a6091a00298056800a6014e002981eb800a611e204468002c006c000b00190002c0004000b03970002c1ed4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3bd003bc047c00ef05e7003bc0e8400ef05a1003bc169c00ef05a5003bc267400ef09ed003bc0dcc00ef0479003bc122400ef040d003bc251c00ef048b003bc2b4400ef0463003bc362c00ef0155003bc1d4c00ef0549003bc071c00ef08ff003bc139c00ef01a7003bc1cdc00ef04dd003bc286400ef01db003bc078400ef08cd003bc13d400ef) (ReplayFast.packedGroup 0 0xef07b5003bc1e2400ef0001003bc359c00ef0019003bc0efc00ef))))
def a8 : List (Nat × Nat) := [(2,0x1f80f007083041700930268104060020), (20,0x3f81f80f0070830417009d0498134082031), (21,0x1fc0f8078039015e0a504981f40e204d02080ec06201f), (59,0x1fc0f8078038418209c04981f40e004d02080f8076020), (60,0x7142000e1064830417c0b8052827412608d), (87,0x2f80be05e024c10007d03881b00d605c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b0076c0e5c01db05990076c192c01db059f0076c362c01db060d0076c024c01db03650076c02f401db00790076c312c01db057b0076c169401db00ed0098c20bc0263031b0098c1fe4026307fb0098c173411b900ed82d0803b60f6a00ed81df803b60a9600ed81cb803b6000a00ed82cc803b60c9600ed82cf803b61b1600ed84b1803b6000200ed800c803b6003600ed83ec803b60c1a00ed8049803b606ca00ed805e803b600f200ed8625803b6047200ed8285803b60f1200ed831e803b6077a00ed8090803b60ec600ed82d4803b60aae00ed81da803b6068600ed82e0803b6017e00ed8067803b6150e00ed8082803b6070e00ed808b803b612b200ed8076804c601e201318092804c603120131809d804c61b7201318098804ce14c2013380c5804ce110a0c0c8098c108c02630cf301f940496083e0125801b8102201e305a10078c1ed401e303bf0078c152c01e3059f0078c0ef401e303c10078c0c5401e302f70078c0b2404b500ed82d4803b60aa600ed82a7803b60aae00ed83c2803b6104200ed83a1803b60ba600ed831881872017f07b5005fc1e24017f0401005fc1e54017f041b005fc0034017f00d305df401e60f6a007981df801e61ab60079803c800aa01270cad0049c0d141a71007981df801e60abe007982ad801e60f3a0079813f801e60c860079811e801e60c06007981308182a0057050b0015c18f4005707b50015c0efc005703bd0015c0484005705570015c258c005700330015c00ac00f30a1d003cc27ec00f30aa7003cc2aac00f300d3003cc00dc00f3000d003cc041400f3010b04b4400ae0a16002b81c0800ae0f6a002b81df800ae0f86002b8346800ae0d12002b8342800ae0cf6002b833f800ae0dce002b8341800ae019e002b8343800ae020a002b8345800ae021e002b8088800ae1552002b8015801e60ada00798130801e60c3200798372801e602d60b148015c19ec005703810015c1f0c0057068d0015c1a24005706850015c1a040057060b0015c1b8c005702630015c05f4005708bf03724001600360005800080016072e000583da80016077e000582a5800160b4200058002800ae06fa002b8015801e60c9600798040801e60b3e007986c5801e600f2009381b08024e0c1a009381618024e0c7a009386ad806ca00f305a1003cc1ed400f303bf003cc152c00f30397003cc00ac00f3064b003cc167c00f30d8b003cc006c00f30081003cc0e0400f30005003cc03ec00f300f5003cc000400f307c3003cc1a3400f30689003cc1a1400f30681003cc19f400f30605003cc155c00f30d53003cc359c00f300790049c18f401270cc70049c255c0127036d0049c014c0127019f0049c27ec012703f70049c0fcc012703f90049c2bbc012708f10049c2454012701790049c1b8c012701d5044e401e60002007986a9801e60b42007983da801e6077e007982a5801e6072e00798325801e60b3e007981be801e60ab6007982ac801e60aba007982f7801e6192e00798049801e60ee600798436801e6063200788049c1684012707b50049c0efc0127054b0049c0e5c0127064b0049c167c01270d8b0049c0df4012700010049c1f0c0127068d0049c1a24012706850049c155c0127077d0049c313c01270d5b0049c19ec012702c30049c19fc012706e70049c1a0c012706870049c1a2c012706cd0049c280c012707bb0049c361c12b5002b8002800ae06fa002b800d800ae0032002b8000800ae0f6a002b82f3800ae072e002b81df800ae0b4e002b82ad800ae0aa6002b82a5800ae0b42002b82ae800ae0b2a002b8158800ae0b1e002b815a800ae0b2e002b83f0800ae195a002b8412800ae0052002b8306800ae0bde002b864b800ae1ace002b81cf800ae0056009386c58024e0efa009381818024e18ca0093816b8202a005705e70015c0e5c005703bf0015c0ef4005705a90015c1dec00570d150015c18840057047d0015c2fcc0057045f0015c05e40057054905a4400a619da00298202800a6009e041c8002c006c000b00190002c0004000b07b50002c179c000b03bf0002c00140053038d0014c00ac005300290049c0d8401270a470049c024c017f0479005fc1034017f0947005fc2aa4017f048b005fc362c017f0155005fc1d4c017f068b005fc1374017f0687005fc1a0c017f067f005fc02f4017f0081005fc1654017f0995005fc05fc017f0b03005fc0744190900bd81c6802f60aee00bd8161802f6047200bd8681802f619c600bd82b681862012700050049c0e34012700010049c006c0127002b0049c00a4012703610049c291c012703970049c1ed4012703bf0049c02ac012706190049c024c017b02c3005ec0204017b0239005ec15b419c5009380558024e0c32009380538024e071a009383da8024e0b2a009381598024e1a120093864c8338a0103055f0040c1564010305a10040c192c010308d702be400ae0f6a002b82af800ae0ab2002b82d0800ae091a002b8320800ae0156002b8053800ae11ae002b830c800ae088e002b82ca800ae0ada057c8014c0014005300290015c000400570d530015c03b40057001b0015c1ed4005705e70015c0e5c0057055f0015c1564005705a10015c01dc005700ab0015c029c005706190015c02040057002b0049c11ec012704450049c189c012705950049c15b4012708d702be402060abe008182ac802060b420081831180206089200818313802060b2a008182b68020611ae057c8015c1524005700ab0015c1864005701790015c1ed4005700010015c354c005707890015c006c00570d670015c0efc005703bd0015c047c005707630015c0e5c0057055f0015c1564005705a10015c2454005701fd0015c0204005709570015c2ca4005700930015c31f400570d4b0015c2644005708d70015c336c00570ce90015c00ac017b059502be4024e161e009384888024e03020cfa8040c0004010307b50040c1d8c010305a90040c156c0103055d0040c08b4010305ef0040c325c0103039f0040c2fc4161d) (ReplayFast.packedGroup 4 0xbd8002802f60f6a00bd81df802f60b3200bd8325802f60b5200bd82ab802f6000200bd83ce802f60c8600bd82e0802f6068600bd81d3802f60ab600bd82af802f604f600bd81d8802f604fe00bd81c1802f6012600bd83c4802f60b4200bd82a5802f6072e00bd82cf802f61b1600bd83ec802f60c1a00bd831e802f606ca00bd800d802f6003200bd82a9802f61a6e00bd831d802f6075600bd819d802f60ca200bd82ea802f6172a00bd85ff802f60fc200bd865f802f6011a00bd805e804c60d1601318343804c60d0601318621804c60cfe013184c2804c617a60131833d804c6132a0131850e804c6154e01318555804c61b46013184c8804c6125e0131801b82caa017b00bd0554403b60d0600ed8621803b60cfe00ed833d803b6132a00ed850e803b6154e00ed8555803b617a60b3e805ec1ed4017b0763005ec280c017b07b1005ec1eec017b09d7005ec1e94017b0507068e401e6000200798002801e60b3200798049801e60c1a007982d0801e60f6a007981df801e60a96007981cb801e60c96007982cf801e61b16007983ec801e606ca0079800d801e60032007982d4801e60aae007982bd801e6017a0079803c803b6189600ed8076804c60f3a01318321804c60b82013181a1804c6105e01318418804c60636013182ea834da01db00010076c001401db00190076c006c01db07d90076c168401db07b50076c0efc01db))
def a9 : List (Nat × Nat) := [(2,0x7e03c01c20c105c024c09a041), (20,0x2e013c09c0498120082021), (21,0x7c03c01820b6058829413c09c04c024c1200800268104076030), (60,0xff07803841820b8052824c09a041), (64,0x3f01f00c505e02e0148093), (73,0x1fe0fd05f02f012603a), (94,0x1fe0f007083781820b805b824c09a041), (95,0xb604f027012609004001e809a04101d80d8060020), (118,0x32e02e815c0ac051027813809003d0104076030), (120,0x8003fc1f00e7072038419e0cc06082d8126041), (146,0x33813c09c049813807601b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5000ac1664002b0093000ac1e24002b060d000ac1684002b03bf000ac152c002b0397000ac192c002b059f000ac362c002b07d9000ac0d94002b0019000ac16a4002b0553000ac153c002b0557000ac01e4002b0619000ac0534002b0741000ac1874002b07d1000ac005402eb026300bac1e1402eb0a4500bac312c02eb0ce700bac0c6c02eb034303e740056007a001584b1800560a160015831e8005619c60015808280056020e001580a7800560f86001580ba80056083e0015822080056079e001584b380056002a0c0680bac00f402eb096300bac142c02eb063d00bac338c02eb010500bac044c02eb010700bac1ed402eb078900bac0efc02eb03bd00bac048402eb07c300bac1a3402eb068900bac1a1402eb068100bac062402eb013900bac36e402eb018b00bac302402eb071b00bac298402eb06e306bb4053604720d9c803cc001400f307d9003cc168400f307b5003cc0efc00f3054b003cc0e5c00f30599003cc192c00f3059f003cc362c00f3060d003cc000400f30093003cc02f400f3014f003cc00f400f30131003cc258c00f3007900a6c142c029b063d00a6c0d94029b001b00a6c0064029b05a700a6c1694029b00ab00a6c0414029b01a300a6c053402eb08c700bac295c02eb017500bec111402fb072b00bec24a40905014d8055805360c1a014d800080536000a014d82cc805360126014d805e80536007a014d82d0805360f6a014d81df805360a96014d81cb805360c96014d82cf805361b16014d84b1805360abe014d82ac8053600f2014d82be80536075e014d8285805360f12014d83ec805360c7a014d800d805360032014d81de805360242014d80198053602d6014d80a6800e2007b00cf001ec034c083500398285800e60f6a003983c4800e60c1a0039800c800e60002003982d0800e6077e003981de800e6023e003984c7800e60ec6003983e1800e60d1a00398344800e60d0a00398340800e60cfa003982d4800e60b4e003982d2800e6020a0039808a800e6022e003980d1800e6037e00398390800e611fa0039844c800e611360039834f800e607620039828f800e6126a00398367800e6076a0039805f800e617fa003984ac800e60072003d835f800f6007a0ac680bac006402eb07b500bac0efc02eb059900bac192c02eb05a100bac152c02eb039700bac167c02eb0d8b00bac1f6402eb060d00bac18f402eb000100bac024c02eb078900bac142c02eb096300bac02ac02eb016b00bac053402eb055f00bac156402eb057d00bac0ebc02eb036500bac0ef402eb011f00bac263c02eb076300bac16a402eb05a700bac169402eb055300bac348c02eb010500bac043c02eb011500bac045c02eb01a300bac06fc02eb072100bac23f402eb089900bac226c02eb069f00bac0ec402eb039b00bac147c02eb093500bac1b3c02eb03b500bac0d0c02eb034d00bac238402eb017500bec351c02fb003900bec02fc02fb02390632400e60a16003983c4800e617fa003984ac800e6007206be80bac154c02eb054b00bac295c02eb074103f2405360b52014d82ab805360756014d83c2805360e42014d869180536034601048098c1684026307b50098c0efc0263054b0098c0e5c026300050098c16640263064b0098c167c02630d8b0098c02f4026309630098c157c026305590098c01e40263057d0098c0004026300930098c142c026307890098c1f640263060d0098c18f4026303650098c006c026300190098c0ef4026301210098c16a4026305570098c0d2c0263013100a6c053402eb093500bac1fe402eb03ab00bac1e1402eb02f100bac175402eb0d2300bac21a402eb07db00bac041402eb05c900bac174402eb0a5700bac068c02eb0ab100bac00cc02eb061900bac053c02eb016b03904053e0846014f82408053e08c6014f867980fca029b000100a6c0014029b05a100a6c1ed4029b03bf00a6c152c029b039700a6c1664029b064b00a6c167c029b007900a6c02f4029b013100a6c362c029b096300a6c157c029b055900a6c15f4029b03af00a6c024c029b050b00a6c1e24029b07d900a6c1834029b063d00a6c0d94029b001b00a6c0064029b03bd00a6c0484029b05a500a6c154c029b054f00a6c0ec4029b08dd00a6c174c029b05b900a6c03c4029b05cb00a6c1f6c029b0ab100a6c295c029b061900a6c00cc029b061d00a6c04cc029b0d2300a6c0414029b01bf00a6c2264029b016b00a6c108c029b048100a6c118c029b0cf301f9404ce04c20bca8098c16640263055f0098c15640263057d0098c0d2c026307b50098c024c026307890098c0efc0263064b0098c0d94026305a90098c155c0263038d0098c336c026308c70098c1e1402630d030098c338c026308330098c186402630a350098c174c19dd00bd8002802f60b3200bd82af802f60ab200bd803c802f60afa00bd81d7802f6000200bd8049802f60c1a00bd82d0802f60f6a00bd81df802f60a9600bd81cb802f60c9600bd82cf802f61b1600bd83ec802f6003600bd800c802f60b5200bd82d3802f60ab600bd82a9802f60aae00bd83ce802f60c8600bd813d802f60b8200bd81d8802f6074e00bd805e804c6062a01318380804c60262013381d4804ce146a0133809980536197e014d84638338a0267050b0099c18f4026705570099c04cc029b068700a6c1a0c029b067f00a6c19ec029b099500a6c2874029b09fb00a6c2a9c029b000f00a6c1414029b00d300a6c1ef4029b010b0082404ce0f6a013383b1804ce0f86013382d4804ce0d1601338366804ce14060133860a804ce1552013383d8804ce0f760133834f804ce0272013380c3804ce0f4a01338445804ce0a0e0133838a804ce038208988098c156c0263055f0098c1e740263027b0098c0d54026303bf0098c16640263064b0098c16a4026305570098c190c026305c10098c0d0c0263027f0098c024c026307890098c0d94026305530098c1f3c026308470098c0c6c02630c4b0098c093c02630b950098c2eb411c9) (ReplayFast.packedGroup 3 0x741003cc166400f300bd003cc142c00f307d1003cc338c00f100bd8656802f6068e0d38803cc1df400f30963003cc168400f307b5003cc0efc00f3054b003cc0e5c00f3064b003cc167c00f3003d003cc041400f30115003cc01e4017b0831005ec1f3c017b057b005ec0e74017b0cef005ec0e0c017b00b3005ec1004017b0795005ec00340bc500b38273802ca00f3003d003cc0ed400f305e1003cc02fc00f30739003cc139c00f303830059400560f6a001581df80056000a001582cc800560c96001581b28005600360015800080056072e001582d4800560b4a001582ab80056017a0015800a801e60ca20079818a801e601e20079846e81ff2002b0131000ac02f4002b07b5000ac0004002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x798285801e6077a007981e0801e612c6007982d0801e60a96007981cb801e60b3e007982a7801e600f200bf81d4802fe146a00bf82ec802fe0e9600bf8671802fe05de00bf81c1802fe020a00bf8167802fe059a00bf8088802fe022a00bf8427802fe016600bf81c0802fe087600bf84fb81e5200f30263003cc152c00f30553003cc0e5c00f3) (ReplayFast.packedGroup 1 0x1e60b32007983da801e6077e00798325801e60b52007982ab801e60b820079805e801e6007a00798131801e60efa))))
def a10 : List (Nat × Nat) := [(10,0x7f83c01c20c105c024c09a041), (28,0x3fc1dc0e106082d813809304801e40e8071034013408203e01d80e0060020), (30,0x16c09e049810407e03b), (60,0x4001fa0f007703981bc0d0067830417c0b805b02bc15209e04e026012609004001d809a041), (89,0x9b02d80ec03e01d80e006e026), (94,0x1fa0eb05f02f012603a), (153,0x3dc1ce0c105f02bc15a08e), (166,0x1c508003841920c105f02a4126091), (167,0x3c019c0b604f0270130093038013408203b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4986b38012612c6004983ec801260032004981de8012602420049803c80126073e0049818b801260c7a004984ab8012603160049805e801260a160049801e80126032e004980c480126006e004980cc80126001a0049809780126112200498024806be021a01af832b832f2033307c300ccc155c03330aab00ccc0f0c0333079500ccc19ec03330d2f00ccc1a0c0cfd012f81b7804be002a012f84ab804be0002012f8002804be0b32012f805e804be006e012f800d804be0f6a012f86b3804be007a012f8285804be0b42012f81df804be0a96012f81cb804be0c96012f82cf804be1b16012f83ec804be0c7a012f84b1804be0032012f81de804be0242012f8006804be192a012f8530804be0cea012f84a3804be027e012f8056804be0cae012f86dc804be0216012f8088804be1746012f8492804be0f7a012f8588804be09f2012f81f4804be025e09f680c4c1f0c0313068d00c4c1a240313068500c4c1a040313067d00c4c296c03130acf00c4c32540311019782858065e0b42019783da8065e077e019782a58065e072e019780028065e0b32019783258065e0b3e019786c58065e0036019780008065e002a019786b38065e12c6019783ec8065e06ca0197800c8065e04720197852b8065e0c12019780a68065e197e0197830c8065e020a019780858065e021a019780878065e032e01998206806660822019980b58351a032f039700cbc1814032f055300cbc152c032f055700cbc29e4032f003700cbc0dbc032f092500cbc1cf4032f04dd00cbc0dac032f03ed00cbc2bcc032f0ad901f44062e002a018b803c8062e062e018b84ab8062e0b42018b83da8062e077e018b82a58062e072e018b80028062e0b32018b83258062e0b3e018b86c58062e0fb2018b831e8062e073e018b817b8062e077a018b81e08062e0036018b80008062e1ace018b84b18062e0b4a018b84768062e06ca018b800c8062e0b52018b82d38062e0abe018b82a98062e0a9e018b82ac8062e0aae018b82e08062e0dfe018b81648062e05da018b81b78062e03160197811c8065e14ae019783048065e029a019786608065e0c16019786938065e197e019784748065e0c32019782be8065e020a019784258065e021a019780878065e074a0197816a8065e1122019786a38065e18ca0197801b8065e069a0d3880c5c0dbc0317095700c5c18f40317096300c5c1694031708ed00c5c1f0c0317068d00c5c1a240317068500c5c1a040317067d00c5c18140317055300c5c153c0317055700c5c215c03170d0f00c5c186403170d0300c5c05f40317018700c5c06240317018b00cbc0fcc032f0aef00cbc2b2c032f013f00cbc0384032f000d00cbc2204032f010700824062e1a06018b80c58065e000e019780068065e008a019784418065e08c60197802382bf2031703d900c5c1e54031700e100c5c2bf40317010d00824011609ba0045809f80116000e004580068011618f2004585478011614420045808380116008a010480c4c258c031307c300c4c1a340313068900c4c1a140313068100c4c19f40313040d00c4c2b140313041500c4c100403130acf00c4c038403130afd00c4c04340cad0187830c8061e1a06018783e18061e0d1a018783448061e0d0a018783408061e0cfa018782798061e0a22018782068061e158a018785678061e02d60187809f82d8202fb063d00bec1ed402fb03bf00bec0ef402fb012100bec104402fb05110019401e60b42007983da801e6077e007982a5801e6072e00798002801e60b3200798325801e60b3e0079817b801e6077a007981e0801e60b4e007982a9801e600f2017d82dc805f60592017d837f80bba00f305a1003cc1ed400f303bf003cc152c00f30397003cc001400f30599003cc192c00f3059f003cc362c00f307d9003cc000400f30131003cc18f400f3001b003cc005400f30d67003cc258c00f30365003cc0edc00f30019003cc1d8c00f303bd003cc16a400f305a7003cc169400f3055f003cc156400f30557003cc170400f303a7003cc02f400f30789003cc142c00f300bf003cc00f400f3007900bec295c02fb060900bec053402fb0b8900bec182c02fb0cdb00bec186402fb039b00bec15f402fb010500bec0ebc02fb010900bec044402fb01bf00bec290402fb08b300bec320c02fb049500bec119c02fb0da50395401e6000200798002801e60b32007983da801e6077e00798325801e60b52007982ab801e60b820079805e801e600360079800a801e61ace00798098801e6007a007983b1801e6074e0079805f801e60a16007982d0801e60a96007981cb801e60b3e0079817b801e61b16007984b1801e60fb2007981b2801e60032007981de801e60242007982af801e60aa6007982ac801e60e82007983be801e600f2017d830c805f61a06017d8019805f6020a017d80df805f60056017d815e805f602ea017d844c805f6075e017d82be805f60c16017d851a805f60fd2017d82f0820c202eb05a100bac169c02eb05a500bac267402eb016b00bac059402eb07a903af400ae0002002b8002800ae0b32002b805e800ae0036002b83da800ae002a002b86b3800ae0262002b801e800ae0032002b82d0800ae077e002b82a5800ae072e002b8325800ae0b3e002b86c5800ae12c6002b8285800ae0fb2002b83be800ae020a002b80df800ae077a002b8090800ae0066002b83b1800ae074e002b805f800ae06ca002b82af800ae0ab2002b8161800ae1356002b8015805d60736017582be805d6075e08b28098c156c0263055d0098c08b40bdd007983da801e6077e007982cc801e60c96007982d4801e60aae007982e0801e6077a007981e0801e60b42007982a5801e6072e007982cf801e60a9e0079803c804c60f8a0131846f804c605d601318174804c60bbe013182ec804c6059e01318166804c61062013182bd8214a017f05a1005fc169c017f05a5005fc2674017f09ed005fc16a4017f0545005fc33ec017f06a1005fc1a9c017f0467005fc06bc0f4d) (ReplayFast.packedGroup 3 0x18b846f8062e017e018b84188062e057a018b82bd8062e075e018b86778062e1132018b80ba81862025f05a90097c169c025f05530097c155c025f05c10097c1bfc14c5007985e2801e612c60079865d801e6020a007980d1801e6021a00798085801e612ae007983da801e60ec6007982d4801e60aae0079803c804be1a72012f805e804be076a012f82e0804be11a6012f81d1804be091e012f81ec804be0f46012f809f804be02e2088a803cc0efc00f303bd003cc048400f30037003cc066400f30a79003cc249400f30a61003cc137407d5004982d0801260f6a004981df801260a96004981cb80126000a004982cc801260c96004982cf8012605ee004986c58012600360049800080126002a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b83da800ae077e002b8002800ae0b32002b8325800ae0b52002b8024800ae0bfa002b865d800ae0b42002b82a5800ae072e002b82cf800ae05ee002b81de800ae0782002b86c5800ae0036002b8000800ae002a002b86b3800ae12c6002b81b2800ae0032002b83b1800ae0a9e002b8097800ae0b72002b81d3800ae0bba002b82ea800ae0056) (ReplayFast.packedGroup 0 0xae0aae))))
def a11 : List (Nat × Nat) := [(21,0x17807803841bc0cf06082e012609004701e409a041), (34,0x100071026810407803801800a404001f00e806402200e), (36,0xf0077038419e0c105c024c09a041), (60,0x7f03f41e00e405f02f016c0ae04f026012609004001b80bc04d02080f004001d), (95,0x3f81f00b604981dc0d4064), (151,0xea07203781a00cf066024c11c04e), (152,0x1c20de06082f813e093), (186,0x3c012607903501a40c8029), (190,0x7c03c013c09c04c024c1200780268104070030), (195,0x7802a013809804982400f204d02080f404000e), (196,0x3f81e00b604e0260126090040017808203c010007c038004), (204,0x71416c09804982400bc03e01d807c03a010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10002c1ed4000b03bf0002c0ef4000b01210002c047c000b07630002c0e5c000b07c30002c1a34000b06890002c1a14000b06810002c19f4000b03730002c152c000b05a10002c006c000b0005000ac1664002b0365000ac1f64002b064b000ac167c002b0d8b000ac005400570d670015c00ac006700490019c18f4006709570019c00cc00f30511003cc03ac00f30cc1003cc296c00f3040d003cc0fec00f30ac5003cc103c00f30415003cc100400f30409003cc295c00f30c73003cc284400f30187003cc009c00f3015d003cc04e400f30a9d04ea400ce002a00338024800ce12ae003382d0800ce0f6a003381df800ce0a96003381cb800ce000a003382cc800ce0c96003382cf800ce1b16003383ec800ce0c7a00338015800ce003600338000800ce1ace003384b1800ce06ca0033800c800ce077a0033808f800ce0ec6003383e1800ce0d1a00338344800ce0d0a003382d4800ce0aae00338019801e608c6007984c3801e608ce00798373801e608d600798232801e6085a00798230801e6030e00798341801e60cf600798070801e60d3e007980ae801e6032e00798343801e60dae0079830c801e60d160079833a801e6029a00798501801e6194a00798508801e619aa007980fc834f2006700150019c0124006709570019c1684006707b50019c0efc0067054b0019c0e5c006700050019c16640067064b0019c167c00670d8b0019c1f640067063d0019c00ac0067001b0019c000400670d670019c258c006703650019c0064006703bd0019c0484006707630019c0364006700790019c061c006701970019c18640067014d0019c00cc02c301af00b0c041402c301a300b0c07d402c3072100b0c0584036301b100dac1c8c036b099f00dac02fc036b07a300dac0574112d01b181ec806c6079e01b180ae834ea035f00d900d7c3364035f00270669400ce0c7a003383da800ce077e003381de800ce024200338019806be015a03d480cbc1ed4032f076300cbc1684032f05a700cbc1694032f099d00cbc02ac032f010500cbc068c032f072100cbc05ac032f07a500cbc120c032f013905ee401e60b42007982d3801e60b4a007984ce801e613da007983d4801e6128e00798245801e615a200798240801e607e6007984ef801e60cea007980d3801e602ba00798013801e618e60079844b801e603d608928024c00ac009305a10024c1ed4009303bf0024c152c009303970024c0014009305990024c192c0093059f0024c362c0093001b0024c0004009300150024c359c009309630024c1f64009303650024c0064009307630024c156c0093055d0024c08b4009307f70024c04c4009302c30024c0e7c0093038d0024c012400f30609003cc098c00f30251003cc098400f3077d003cc186400f30c35003cc330400f30cad003cc035400f30105003cc068c00f301f5003cc062c00f30197003cc01e40915019780c38065e0e42019780b58065e02c60197824a8065e13d207a680c5c118c031703ed00c5c10ec03170b9103ca4035601aa018b8067811aa030f05a900c3c2e84173d007982d0801e60b4e007982d2801e6133a007984f6801e60f5200798568801e6090200798231801e613be0079806a801e611a6007986c7801e600de007980e681d7a009300050024c1664009303650024c00040093022d0024c0b0c0093038d0024c04c40093039f0024c156c0093055d0024c1fdc0093036f0024c00ac0093001b0024c1ed4009300150024c359c009305a50024c23b4009305a10024c0efc0093054b0024c0e5c0093064b0024c167c00930d8b0024c1d8c009305a70024c2674009306c10024c1f64009300190024c0e84009309ed0024c157c009305530024c153c009305590024c21ac00930d270024c295c0093014d0024c356c009306190024c15f4009303af0024c012400f3007900c3c2b44030f048100c3c118c030f045500c3c13bc030f01a700c3c07c412bd00798693801e6073e007983da801e60ec6007980b5801e600f2018782288061e0896018783d98061e1742018780d3835f200f307b5003cc1d8c00f307c3003cc1a3400f30689003cc1a1400f3055f003cc156c00f30c47003cc2a5400f30721003cc01a400f30b8f003cc100400f3005b01f6401260b42004982d3801260b4a004984ce801260f4a004982458012608ce004983958012609060049809c8302a005700010015c00ac0093022d064b400ae0aae002b83da800ae077e002b8002800ae0b32002b8325800ae0b52002b8024800ae0bfa002b81d5800ae0b42002b82a5800ae072e002b82cf800ae1b16002b800d800ae0002002b800a800ae1ace002b84b1800ae0fb2002b81b2800ae0032002b81de800ae0242002b83b1800ae0b4e002b82d2800ae0c7a002b84ab800ae178a002b8015801e614ae007980a6801e619820079865f801e60c3200798082801e60226007980d1801e600f2018783908061e02d6018780b18061e08ce018783958061e088a018783d38061e00fe0756803cc251c00f30463003cc115400f30675003cc324414e5002b800a800ae12ae002b82d0800ae0f6a002b81df800ae0a96002b81cb800ae000a002b82cc800ae0c96002b82cf800ae1b16002b83ec800ae0c7a002b82ab800ae0b52002b8024800ae0bfa002b800d800ae0002002b86b3800ae12c6002b81de800ae0242002b83e1800ae0d1a002b8344800ae0d0a002b8340800ae0cfa002b82af800ae0aba002b865d800ae02fa002b8015801e60a2200798285801e619820079852d801e6159e00798656801e6192a00798145801e6180a01868015c006c005700050015c1f64005705a10015c1ed4005703bf0015c152c005703970015c16640057064b0015c167c00570d8b0015c0004005700150015c359c005709630015c155c005705a90015c0124005705fd0015c32ec0057017d0015c1f1400570bc50015c255c0057063d0015c0eac005700190015c0ef4005701210015c0414005701bf0015c00ac00f3039f003cc01e40311) (ReplayFast.packedGroup 3 0x2b8641800ae07aa002b8493800ae088a002b847881042003700ab000dc1ed400370763000dc18140037055b000dc157400370557000dc061c00370197000dc0364003700d7000dc036c00370957000dc12540037045b000dc2bbc00370487000dc1fdc0037016b000dc086c00370139000dc0dbc00370721000dc0f6400370195063b400560b060015830c800560156001582c3800560ade0015800c800560002001583e1800560d1a00158344800560d0a001582af800560aba001582ab8005609e60015827b800560a2600158288800560a16001580ad80056195a001586a9800560516001583ec80056198200158552800560822001581228005602d6001580d380056142a0b428002c0064000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf0019c1e9c006707b10019c05ac0067068b0019c299c006706870019c13b4006706830019c02c40067067f0019c009c0067067b04fd400ae0b06002b830c800ae0b0a002b82c3800ae0b42002b82d3800ae0b4a002b84ce800ae0e42002b80b5800ae02c6002b83d2800ae092a002b81fb800ae0f4e002b85ee800ae13ea002b8096800ae0256) (ReplayFast.packedGroup 0 0x19c06fc006701150019c155c00670b830019c06040067))))
def a12 : List (Nat × Nat) := [(2,0x3c01c20c105c024c09a041), (10,0x1fc0e106082e4126071026810407a037), (13,0x7f03e019c0be0500260126080038813408203c01c00dc052020), (21,0xb804b02380fe06082e412608003881b80c804d02280f006001f), (25,0x14107f03e016c09804982000fe071037819007c03801b80c005201f), (106,0x1fc0b6049810407e03b), (195,0x1fc0ce04981c40de064), (197,0x3c016c0ac04c024c12004d01e00d8052020), (203,0xf8067024c100071037013408203e01e00e0052020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b80298006e00f2001b83da8006e0bce001b823c8006e0b06001b830c8006e0576001b815c8006e056e001b81c78006e0ade001b800c8006e072e001b81df8006e0b4e001b82d08006e0aae001b800d800ae143a002b8412800ae18ca002b86ca800ae0736002b85f6800ae073e002b81b783082003705a1000dc169c003705a5000dc2674003709ed000dc2afc00370397000dc0de400370773000dc23c400370cd7000dc0db400370443000dc04140037011105f740056000a001582c2800560b0e001582bf80056057200158000800560b42001582d3800560b4a001584ce8005613da0015800a8006e0036002b8245800ae15a2002b8231800ae07e6002b8031800ae00a6002b802d800ae07a2002b8211800ae081a002b86a8800ae192e002b8309800ae0902002b839b82afa003700fb000dc03d400370583000dc186400370585000dc0ae40037056f000dc006400370001000dc1ed400370763000dc0e5c00370605000dc155c0037002b000dc006c008706910021c2bbc008709d70021c018c008700530021c016c00870a030021c0f64008709570021c056c00870afb0021c23c400870c970021c184c008701790021c1dcc008704490021c061c008709910021c0db4008704e30021c04e416b5002b807d800ae01ea002b82c1800ae0c32002b82c2800ae0b0e002b815c800ae0ade002b800c800ae0002002b83da800ae0ec6002b81cb800ae07ee002b8031800ae00a6002b802d800ae07aa002b84ab800ae0822002b8478800ae192e002b8309800ae0ee6002b8222800ae030e002b8241800ae0926002b81b6800ae02fe002b8271800ae02720b5a800dc006c005700fb0015c03bc005705830015c1864005705850015c0ae4005700190015c0004005707b50015c1d8c005707c30015c1a34005706890015c1a14005706810015c19f40057016b0015c010c0057063d0015c255c005707d90015c067c0057002b06a94010e192e004380988010e030e004381cf8010e0e42004380fc829fa005705830015c18640057016b0015c03ec005705850015c0ae4005702b70015c0e3c0057056f0015c0004005707b50015c1d8c005705a10015c169c005705a50015c2674005705a90015c00ac00870b930021c2fc4008701850021c0604008707ad0021c325c0087021d0021c0bec0087075f0021c18f400870cc70021c255c008708110021c1f64008708f10021c0db4008700530021c0dac008707c90021c2d1c07d1002b800d800ae034e002b82c1800ae0c32002b80b5800ae01f6002b8077800ae0b0a002b82c3800ae0afe002b81c7800ae0032002b8000800ae0f6a002b83b1800ae0742002b8390800ae03f2002b80cd800ae0342002b80e0800ae14fe002b8541800ae1502002b8586800ae073e002b8024800ae0f92002b8021800ae02620d40800dc03bc00370585000dc161c0037057f000dc0ae400370019000dc0004003707b5000dc1d8c003707c3000dc1a3400370689000dc1a1400370557000dc119c003706e7000dc11ac003703ed000dc19ec00370063000dc014c00370c4f000dc1e5400370957000dc1f6400370d51000dc325c00370131000dc11a400370187000dc0e7c0037054905f440056000a001582c1800560c32001582c2800560b0e001582bf800560572001581c7800560ade0015800c800560002001583da800560ec6001583e1800560d1a00158344800560d0a001582d4800560abe001582ad800560aba0015800a8006e08c6001b84c38006e08ce001b83738006e08d6001b82328006e0156001b83418006e02d6001b833d8006e0d3e001b83438006e0d16001b85018006e0f76001b85028006e18fe001b83908006e0346001b80828006e01aa001b80708006e1786001b86568006e12ae001b81458006e0fee001b81228006e0436018a800ac0014002b0583000ac1864002b0587000ac0e3c002b056f000ac0064002b0001000ac1ed4002b0763000ac179c002b0397000ac1684002b05a7000ac1694002b099d000ac27b4002b0015000dc33c400370479000dc122c00370ad1000dc1b04003700db000dc01e40037001b0015c00ac0209001b80028006e002a001b85548006e0d16001b83438006e0b42001b82d38006e0b4a001b84ce8006e13da001b85688006e01b6001b82c38006e0916001b80d38006e128e001b833a8006e0f6a001b83b18006e19e2001b83608006e0b0a001b81f98006e0f52001b82f38006e08f2001b82c18006e0c32001b82bf8006e0572001b815b8006e071e001b82b88006e0ade001b800c8006e0002001b81df8006e077a001b80908006e072e001b82a98006e0a9e001b82a58006e0aba001b804f8006e19ca001b86818006e0146001b866b8006e0886001b86128006e06f2001b82738006e00ee001b82468006e0162001b83578006e0036015d80f48057603e6015d858580576129a06aa8058c0cbc0163024903f1401e60a2600798288801e6091a007983ec81032005701a70015c1ea4005705a10015c169c005705a50015c26740057010f0015c06fc005701f50015c006c0057075f0015c05d40057006f05a24006e0f52001b82688006e0b4e001b82a98006e0a6a001b81d38006e0d8a001b837f8006e0036002b8458800ae1506002b81da834e2003707a9000dc1684003705a7000dc16940037099d000dc0eac003709df000dc150400370481000dc17e4003702f7000dc0b240037039f0177400560b060015830c800560b0a001582c3800560afe0015815c80056071e0015800c800560002001583da800560ec6001581de800560c0a001582ab8005601560015800a8006e0036002b864b800ae12ae002b806c800ae020a002b8085800ae021e002b8088800ae0346002b80df800ae03ba002b8015801e600660079824a801e612b600798577801e602d600798024801e602e2007982a0801e60bee0079868f801e6025a00798095801e6124e015a8024c1684009305a70024c16940093099d0024c02fc0093075f0024c01bc16a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b80298006e01b2001b83438006e0d06001b833f8006e0cf6001b80158006e0036004386818010e07a2004380828010e1b46004380038010e192a004380838220a00570aa90015c1a2c005706870015c1a0c0057067f0015c19ec005700050015c15fc005704630015c00540057060d0015c108c005700d90015c1614005703f30015c014c005700790015c1ed400570cf10015c0aec0057056f0015c0004005705a90015c155c005707d90015c024c00570a1d0015c053c005704dd0015c1944005703150015c08040ff5001b85548006e0d16001b83438006e0d06001b833f8006e0cf6001b80028006e0afe001b82318006e0b0a001b81f98006e002a001b83068006e0846001b80138006e01b2) (ReplayFast.packedGroup 2 0x15c02ac005705570015c2aac0057013f0015c368c18bd001b800a8006e0c1a001b80028006e0b06001b830c8006e0b0a001b82bf8006e071e001b82b78006e0032001b83da8006e077e001b81de8006e0242001b84a38006e1552001b82318006e07e6001b803c8006e0846001b833a8006e0d16))))
def a13 : List (Nat × Nat) := [(10,0x3f81e00e1060824c09a041), (13,0x3c01c20c104981c009a041), (21,0x17402200e105e024c1200710268104052019), (88,0x3f41d60bc05802bc15a0a4)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b82d4800ae0aae002b8015800ee170e003b84a7800ee154e003b8212800ee082e003b8213800ee0cf6003b834f800ee02d6003b833f800ee0d06003b8343800ee0d16003b8501800ee0d86003b801d8010e195a0043869c8010e1a4a004381da8010e0692004382898010e02f2004382a48010e0e12004382e08010e0d62004380c18010e01e2041e801dc16a40077069f001dc02ac007707b5001dc1d8c00770789001dc142c0077003d001dc139c00770105001dc045400770117001dc068c00770721001dc1e0400770bf9001dc1c9400770c23038e400ae000a002b82c1800ae0c32002b800d800ae0156002b800a800ae0772002b82c2800ae0b0e002b82bf800ae071e002b82b7800ae0032002b8000800ae0f6a002b83b1800ae077a002b83e1800ae0d1a002b8344800ae0d0a002b8340800ae0cfa002b82d4800ae0aae002b8015800ee13f6003b81fa800ee07ce003b81fb800ee07da003b833d800ee0d3e003b80b5800ee01b2003b833f800ee0d06003b8343800ee0d16003b8501800ee0f76003b801c800ee0f92003b83ec800ee0126003b8562800ee0f12003b8285800ee09ce003b801b800ee020a003b808a800ee022e003b80d1800ee0186003b8390800ee0f02003b82a0800ee17f2003b839281c720073016b001cc02ac00730513001cc2edc00730549001cc04ac1749002b8015800e600760039801c8010e0a26004382888010e0a1e004382098010e11e20446801cc00ec00730005001cc160c00730619001cc006c007300ab001cc00540073060d001cc161c0073057f001cc15bc00730019001cc0004007307c3001cc1a3400730689001cc1a140073055f001cc1574007300390021c03640087003d0021c3484008704670021c11a400870cad0021c34e4008705490021c05e40087028b0021c0ed4008708af0021c0e1c008702450021c075400870bcd021d400e6007600398015800e6000a003982c1800e60c320039800d800e601560039800a800e60b0a003982c3800e60afe0039815d800e6071e003982b7800e6003200398000800e60f6a003983b1800e60b42003982d3800e60b4a003984ce800e60abe003982ae800e6020a00398088800e603ba00398021800e6007200498656801260516004981c3801260092006f80b5801be02c6006f83d2801be0926006f83af801be02f2006f85e6801be015e006f8222801be02aa006f847881042009300010024c00140093056f0024c34e4009303b50024c00640093038f0024c160c009306190024c006c009300ab0024c0414009301dd0024c068c009307b50024c0ef4009307210024c012400df01790037c2edc00df012b041c40126002a0049865680126000200498002801260ade0049869c801260692004982c1801260c320049800d801260156004982c3801260afe0049815d801260032004983da801260ec6004981cb801260b42004982d3801260b4a004984ce801260b52004982ab801260f9200498320801261a4a004983cb801260d82004982e08012608b20049807880126182e09908021c1864008700ab0021c1ed4008703bd0021c119c008704690021c05ac008705490021c2ea40087012b05db400ee000a003b82c1800ee0c32003b800d800ee0156003b800a800ee0c1a003b82c3800ee0afe003b815d800ee071e003b82b7800ee0032003b8000800ee0fb2003b8049800ee0a16003b801e800ee020a003b8085800ee0072003b8200800ee09ba003b801b824920073050b001cc02ac00730105001cc068c00730117001cc04540073010d001cc1ed400730789001cc0ee4007303bf001cc0ef400730121001cc1d8c007305a7001cc169400730373001cc168400730027001cc139c007300b5001cc2c3400730069001cc1514007303b1001cc00e400770197001dc1c8400770315001dc05ac007707fd001dc0cf40e5500398034800e600de0039826f800e609ce00398285800e61846003983d0800e60e3a0039801d8247a005700050015c160c005706190015c006c005700ab0015c00540057060d0015c0064005702bb0015c196c005706730015c19c40057066f0015c19ac005706670015c1994005705850015c161c0057057f0015c0ae4005702b70015c0e3c005705710015c15bc005700010015c1ed4005703bf0015c0ef4005701210015c1d8c005707c30015c1a34005706890015c1a14005706810015c19f40057055f0015c156c005705590015c0dcc0057055d0015c00ac007307d9001cc024c0073017d001cc1e240073050b001cc00f40073016b001cc1bcc00730105001cc042c0073010f001cc045c007301a3001cc06fc00730721001cc23f4007303ab001cc00e4008704fd0021c13ec008704ed0021c229c008708a10021c2f9c008706ef0021c308c008704df0021c1354008706ed0021c1bf4008706e90021c00ec008706e10021c2494008706d30021c1004008700270562400ae000a002b82c1800ae0c32002b800d800ae0156002b82c2800ae0b0e002b82bf800ae071e002b83e1800ae0d1a002b8344800ae0d0a002b8340800ae0cfa002b80158010e07ee004381fc8010e07da004385658010e02d6004382898010e01b20043809f82eda0057001b0015c00540057060d0015c0014005705830015c1864005705850015c161c0057057f0015c0e3c0057056f0015c0064005700010015c1ed4005703bf0015c0ef4005701210015c1d8c005705a10015c169c005705a50015c26740057002b0021c144c008700eb0021c34b4008707c90021c11a4008703d70021c11640087013f0021c1e5c00870a6105b7400ae0c32002b83e1800ae0d1a002b8344800ae0d0a002b82af800ae0aba002b80158010e01b20043801e8010e1a42004380c58010e195a0043812280a2a005706190015c02ac005707b50015c0ef4005701050015c041c0057002b0021c19ec0087067f0021c1a0c008706870021c1a2c00870a030021c1eec008707a50021c1f240087016b0021c152400870ba90021c04ac176d) (ReplayFast.packedGroup 3 0x582ab80016000a001582b7800560572001582c3800560b0a001582c1800560c320015800a8006e0c1a001b800d800ae0156002b8015800ee01ea003b831e800ee198e003b83ec800ee10da003b81b6800ee073a003b801d8010e00a6004380cf8010e13f6004381fb8010e07f2004384788010e02f2004384e08010e03aa0c84801dc18f4007700f5001dc1f0c0077068d001dc1a2400770685001dc1a040077067d001dc0f9400770427001dc10a400770063001dc152400770acd001dc23c40405002b8002800ae0b06002b830c800ae0036002b8055800ae002a002b8306800ae0772002b82c3800ae0afe002b815d800ae071e002b82b7800ae0032002b8000800ae0f6a002b83b1800ae072e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b81b48006e0002001b83da8006e0bce001b81df8006e0052001b82cb8006e148e001b81378006e0c16001b83ec80202002b0005000ac0da4002b0001000ac0e5c002b07b5000ac0efc002b02b7000ac15fc002b0585000ac025c002b06270689400160032000583e1800160d1a00058344800160d0a00058340800160cfa000582ac800160aba) (ReplayFast.packedGroup 0 0x6e000a))))
def a14 : List (Nat × Nat) := [(2,0x1e00e1060824c09a041), (10,0x7f83841820b90498134082018), (13,0x1f00e106082e015009e0498134082021), (28,0xfa079038813408a04101f00e0052020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b003bc167c00ef0d13003bc170c00ef05c5003bc08dc00ef0c7b003bc0c1c0e61002b83da800ae0bce002b801b800ae072e002b8002800ae005600778021801de06d200778000801de148e00778024801de0c320077800d801de075a0077800c801de077e007781de801de0242007783e1801de0d1a00778344801de0d0a00778340801de0cfa00778302801de0aae00778313801de1b1600778180801de13f6007781fa801de07ce00778562801de0cf60077836c801de0cfe00778364801de0d0600778343801de0d160077803b801e61b7600798668801e61a92007986b3801e615de007981d5801e61b0600798639801e607da0079806d801e61a86007980f58319a00ef0595003bc166400ef058f003bc0fa400ef03f9003bc32b400ef00a3003bc05fc00ef000f003bc2f8c00ef0155003bc023c162100378024800de0c320037800d800de000a0037803b800de117a0036803bc001400ef0369003bc000400ef0a47003bc1ed400ef03bf003bc0ef400ef0121003bc179c00ef0397003bc1f0c00ef054b003bc168400ef059f003bc260c00ef0949003bc101400ef05c3003bc171400ef090b003bc192c00ef06cd003bc19d400ef04dd003bc1cc400ef0595003bc166400ef0c73003bc0e6400ef0307003bc33f400ef0621003bc2d2c079900378002800de06d200378000800de148e003781cb800de0f6a003781df800de0aa6003782a5800de06020037801b801de04720077852b801de0586007783f0801de015e0077816b8202a006f0005001bc0c04006f07b5001bc189c006f0369001bc0004006f0a47001bc0124006f0619001bc140c006f001b001bc0eb4006f0019001bc0efc006f03bd001bc0484006f0397001bc16a4006f0553001bc152c006f0557001bc1d04006f0077001bc0e94006f02d5001bc1ebc006f00ab001bc025c006f0079001bc02a4006f0007001bc02bc006f0cd1001bc2cbc006f09ef001bc1e34006f07d7001bc1da4006f0a4b001bc1fa4006f0cad001bc00dc018701050061c043c1a8d0037826e800de001a0037801b826b2015f00050057c0da4015f03970057c169c015f05a10057c1664015f02b30057c209410290079803c80f12015700050055c0c04015707b50055c189c015703690055c000401570a470055c0e5c015703bf0055c169c015705a10055c359c015700230055c322c015702b30055c20941029007982ab801e615560079833d801e60cfe00798341801e60d0e00798345801e6000a007981b4801e60002007983da801e6077e007981de801e6023e007981cb801e60f86007982af801e60aba0079804b801e60f2a007981ec801e601b20079863e801e61a5e00798656801e61aa6007982c7801e6068e0286803bc153c00ef054b003bc0dd400ef07ed003bc1ed400ef0627003bc186400ef0503003bc0efc00ef05a9003bc168400ef0557003bc2a5c00ef0803003bc201c00ef078d003bc193c00ef05d5003bc2e5400ef0a4b003bc337400ef085f003bc041400ef05cf003bc042400ef0813003bc0e6c00ef006f003bc001c00ef03c5003bc2b6c0f29006f847b801be125a04008024c0014009303970024c1ed4009303bf0024c09cc009300490037c0dd400df00770037c22f400dd00778139801de0a9e007782a5801de0b42007782cf801de0b8e007782e1801de0b8a00778427801de0e620077818381ffa00df00490037c141400df00050037c0da400df00010037c09cc00df0a470037c1ed400df03bf0037c35a400df001b0037c0dec00df00190037c0ef400df01210037c0e5c00df07c30037c1a3400df06890037c1a1400df06810037c19f400df05a90037c169c00df05a50037c155c00df06270037c0c0400df03250037c053400df08070037c200c00df078d0037c193c00df05d50037c292c00df081b0037c359c00df085f0037c332c00df05d10037c1fac00df0cc50037c214400df05990037c041400df036b0037c0b5c00df010b0037c041c00df05e90037c0e7400df034f0037c34e400df0b010037c102400df0acf0037c0ff400df094b06b740126000a004981b48012600020049813980126148e004983da80126077e004986b4801260032004981de8012602420049808f801260ec6004981cb801260f8600498346801260d1200498342801260d020049833e801260c0a004982d48012606e6004982ab80126005600498024801be1a26006f84fd801be07ea006f81f3801be158a006f81f8801be0c4e006f8180801be064a006f80a6801be0cf6006f836c801be1296006f8401801be1596006f833f801be0d92006f81d5801be0f1a006f8327801be0276006f8341801be1496006f86b3801be15de006f86c1801be153a006f86bf80fb2009300050024c0da4009300010024c09cc00930a470024c1ed4009303bf0024c35a40093001b0024c0ef4009301210024c047c009305e70024c0e5c0093054b0024c1684009309450024c193400930cf90024c167c009309490024c1014009304770024c16640093058f0024c0f3400930d4b0024c1904009306750024c055400930c730024c31bc00930cad0024c0034009300d300fb4010e08f6004386c580fda005706330015c22f41a25001b81bd8006e000a001b81b48006e0002001b83da8006e0bce001b800d800ae0b06002b8139800ae148e0028800dc014c0037037d000dc0dec00370005000dc0004003707b5000dc179c003707c3000dc1a3400370689000dc1a1400370681000dc19f40037002b000dc00ec00370029000dc006c008705970021c18cc00870c3900cf400ee0b0e003b82c280fda005700530015c03ec0057037d0015c0dec005700010015c1f0c0057068d0015c1a24005706850015c1a040057067d0015c1814005705590015c1574005705570015c0ecc0057001b0015c15bc005705850015c005400570cc70015c18f40057019f0015c27ec00570aef0015c0db4005707d90015c21b400570d510015c23c4005703f90015c0e74005709c10015c075411fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5030015c00ac006f038d001bc099c006f0635001bc0ac4006f02bd001bc09dc006f026f001bc3234006f0b95001bc23a4006f0d1b001bc32b4006f064b001bc31ec006f0c6d001bc182c006f0683001bc0414006f059f001bc15f4006f0687001bc0434006f0111001bc06fc006f01f5001bc0c04006f03af001bc0564006f068b001bc1794006f0a03001bc3054006f07bb001bc1a7c006f07a5001bc00dc00ef0a59003bc1b3400ef0c81003bc23b400ef095b003bc240c00ef0c7d003bc321c16e1003783e1800de0d1a00378344800de0d0a00378340800de0cfa003781f5800de07d20037846282b12005700490015c0014005703970015c1ed4005703bf0015c152c005705a10015c00dc0057) (ReplayFast.packedGroup 2 0x15c006c0057037b0015c0014005703690015c0064005700010015c1ed4005703bf0015c0ef4005701210015c047c005707630015c0e5c005707c30015c1a34005706890015c16a4005705a50015c157c0057054f0015c15640057054b0015c1684005700490015c18640057))))
def a15 : List (Nat × Nat) := [(13,0x70830412604d02080f004201f), (21,0x708304170093026810407801f), (29,0xc105c824c0f0018), (33,0x3e01c20c104981e0090018), (55,0x2300b604e024c0b0041010007c032008), (85,0x7c03841b00c906082e016e0b0054024c09a041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3784a7800de0c5e00378180800de012e00378401800de1386003782bf800de064a0037816a802aa005b03750016c0014005b03690016c0004005b07b50016c179c005b03970016c0efc005b07c30016c1a34005b05a70016c156c005b05530016c153c005b054b0016c1684005b055d0016c1834005b022d0016c325c005b07f70016c21ac005b002d001bc167c006f06a9001bc0f34006f07ff001bc11dc006f05b5001bc171c006f05c3001bc1714006f077f001bc0124006f0683001bc018c006f013b001bc0964006f025d001bc1d1c006f067f001bc3414006f0c35001bc2134006f0995001bc1d74006f08db001bc1864006f00a3001bc01c4006f07cf001bc001c006f0405001bc2d3c0c41002d81b4800b60b52002d82a7800b60a96002d82ab800b60c4e002d8180800b60f1a002d8401800b6100a002d8575800b6064a002d818f800b60e96002d86b38239a0037001b0016c08b4005b01310016c1834005b03690016c0efc005b05a90016c156c005b05530016c153c005b054b0016c1574005b05570016c325c005b07f70016c21ac005b002b0016c344c005b06270016c0c04005b078d0016c200c005b08050016c2bac005b03250016c0c7c005b074b0016c359c11cd002b81b4800ae0a96002b82d0800ae1282002b84a1800ae0b3e002b818e801220037041d000dc362c07c90015800c800560f6a001581df80056077a0015809080056023e001582f3800560f8600158346800560d1200158342800560d020015833e800560c0a001582ab8005606f60015800d800560056001582b780056071e0015815b800560572001582bf800560b0e001582c2800560b060015830c80056006e001581f68005613f6001581f38005600860015800a800b601b2002d833d800b60db2002d8577800b60cfe002d8364800b6034e002d8341800b60d0e002d8345800b618fa002d803b800b61596002d8054800b6192a002d8082800b6021a002d80fa800b61126002d8448800b60bf2002d8016801e60a620aba803bc001400ef0397003bc1ed400ef0d13003bc0c0400ef0627003bc155c00ef09fb003bc186400ef0019003bc000400ef03bf003bc1f0c00ef068d003bc1a2400ef054f003bc152c00ef0077003cc01e40117031f0045c0b64011707af0045c0cfc01170cf50045c239c0117080b0045c1d940117074b0045c0db401170c5501f5401e60602007981b4801e60b52007982d3801e60b4a007982a9801e60a9e007982a5801e60b42007982ab801e6152e00798401801e61036007983c6801e610b202d0801bc00ac006f057f001bc0ae4006f02b7001bc0dec006f0005001bc0da4006f0001001bc0e5c006f07b5001bc0efc006f05a9001bc169c006f05a5001bc154c006f054f001bc152c006f05a1001bc155c006f0037003cc0c1c00f30049003cc167c00f30097003cc01e401170a970045c200c0117081b0045c1e34011708590168401e60f6a007981df801e6000a007981bd801e600560079815b801e605720079801b801e60b42007982a5801e6072e007981b4801e6060e00798024801e60b3e0079803b801e60752007982c1801e60c32007982bf801e6071e0079800d801e6003200798000801e60a9e007982ab801e6063e0079816c801e605aa0079819f801e619ea00798473801e6101600798408801e61712007983a5801e606da007981b7801e6073e00798693801e61a2e00798082801e6021a00798088801e615fa007985f1810ea00ef0369003bc0c1c00ef0049003bc16a400ef0553003bc153c00ef0557003bc1cc400ef0805003bc0b6400ef078d003bc1c0c00ef08590408401260b86004982e28201a006f002b001bc160c006f0619001bc15fc006f02b7001bc0e3c006f001b001bc0014006f0369001bc0064006f07b5001bc0efc006f03bd001bc0484006f011f001bc179c006f0397001bc1f0c006f054b001bc1684006f00370024c167c009309830024c2524009303cd0024c117c00930d4b0024c242c009306cd0024c19d4009300a90024c3254009300d90024c009c00930c6f0024c04140093010d0449400de00560037815c800de0ade00378000800de003200378002800de06d20037800d800de0ae2003781c7800de056e003782bf800de0b060037830c800de006e00498636801260fb2004982c2801260b0e004981bd801260f6a004981df80126077a0049809080126023e004983b180126072e004982d0801260b4e004982d280126133a004982d4801260aae00498313801260d820049804b8012618ea004986a98012610360049852e80126199e004983c68012619ba0049808280126021a0049808980126022a00498024801de12960077852c801de0d1600778343801de0d06007784c3801de09de0984801bc0dec006f0397001bc1ed4006f03bf001bc169c006f05a5001bc154c006f054b001bc1684006f0741001bc01dc006f07e7001bc1714006f0333001bc167c006f0097001bc00dc00f30825003cc206c1b29007783da801de0b52007782af801de0aba007782ab801de19fa0077803b801e6195a0079869c801e60516007981c3801e60bc20079830f801e600f2008b83138022e0602008b83d78022e0f1a0802803cc0efc00f303bd003cc048400f305e7003cc0e5c00f3054b003cc168400f3059f003cc252400f303cd003cc342400f3090b003cc19d400f30007003cc325400f304e3003cc1e7c00f30477003cc022c1add007783da801de0bce007781cb801de01a600778082801de021600778084801de00ee00798202801e6079a0079800681ef200ef037b003bc1ed400ef03bf003bc1f0c00ef068d003bc1a2400ef0685003bc1a0400ef067d003bc169c00ef05a5003bc189c00ef0301003bc025c00ef0037003bc206c00ef0809003bc219c00ef039b003bc0e7400ef006f003bc2c0400ef000705674012603ce0486801bc0c04006f05a9001bc169c006f054b001bc1684006f0557001bc183c006f0a97001bc3224006f02d5001bc20941029) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2f801b800be045a002f83fb800be0036002f810d800be0262002f83da800be000a002f81b4800be0b42002f81df800be0a96002f81cb800be060e002f8024800be0b3e002f80a6800be189a002f8693800be0c32002f83b1800be0b4e002f82d2800be133a002f8360800be073e002f81b7800be192e002f8306800be0032002f82d4800be074a002f8191800be05b2002f816a800be0f5e002f8405800be102a002f81d3800be06da002f81ce800be017e002f8017800c60756003183eb800c6067e003182ee800c61b0200318018801e60b2a0079852b801e60ae207e28018c0db4006300190018c0e5c006305530018c152c00630d170018c1f84006307d90018c00c400f30077003cc10ec00f30449003cc111400f3006906c7401de09c60b388018c169c006305a50018c16840063044b0018c11640063045b0018c1cac0063054906be400be074a002f8281800be0f6a002f81df800be0092002f8402800be1912002f81d4800be19ea002f86a9800be1a2e002f8016800be020a002f803b800be09c6002f85f1800be0122002f805d800be0372002f8450800be0062002f8017801e6104e007985868119a00ef0441003bc112400ef0a8d0223400b60222002d8089800b617c6002d8220800b60872002d8277810ea00370037000dc001400370001000dc1ed4003705e7000dc0e5c0037002d000d400de000a003781b4800de0002003783da800de0bce003781cb800de077e003784ab800de083a) (ReplayFast.packedGroup 0 0x2f82ad800be0aba002f8000800be002a))))
def a16 : List (Nat × Nat) := [(10,0x384182093026810407801f), (13,0x708304160093048013408201e), (21,0x1e20e106f833018a0c10580280132093), (22,0x1c5c2820fe06702d815c0ac04981b007c03c01800a401c00c), (23,0xe907083041600930268104078019), (27,0x70830416009e049813408201e), (36,0x2000f1072834018a0b0), (59,0x6e01f00ec06002f01680a401c00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81cf8006e0036002b8656800ae19d6002b8306800ae06a6002b83e3800ae12aa002b802a82a1a00370965000dc0c4400370365000dc21c4003705e5000dc1044003703af000dc0cd400370c59000dc155c00370aa5000dc19ec0037067f000dc1a0c00370687000dc1a2c00370a03000dc16a40037040f000dc1a7c003703b7000dc2f2400370345000dc0a0c003703ff000dc056c00370955000dc039c00370725000dc069c1af900198000800660f6a001981df80066077a001983e1800660d1a00198344800660d0a00198340800660cfa001982d4800660aae001981c88006609ee00198289800660a22001982858006601d60019807b8006601e60019865680066000a001982ff800660c52001984b280066080a0019866080066154a001983aa8006614b60019820980066023a0019800a80066066a0019833d80066128e001981b28006606220019862c8006618c20019843880066068a00198567800660af60019859a800660bca001985e48006602b6001983f1800660822001981ff800661a9a001981c3800660506001980b4800661b62001984438006612aa001980dd8299a002b036905b14001608fe000583ec8101a000307b50000c157c0003055d0000c0e5c000305e70000c0004000b0005000ac005400330391000cc144c00330511000cc142c00330d39000cc32b40033028b000cc18d4003305e1000cc0064003707d9000dc006c1981001981b480066077e001986a9800660032002b82bf8008a003707d9000dc0ccc00370405000dc0c04003707af03984006606d2001981df800660c820019804b8354a002b0005000ac0064002b0001000ac1ed4002b05e7000ac1f0c002b068d000ac1a24002b0685000ac1a04002b067d000ac156c002b055d000ac155c002b0015000dc006c005702b70015c099c005706350015c0ac4005702bd0015c09dc005702730015c09bc005702270015c31b4005706190015c21bc005700290015c2b1c00570aa70015c0f1c005704190015c003418a9001b800a8006e000a001b81b48006e0032001b80008006e0f6a001b83b18006e0bce001b81cb8006e077e001b82d08006e0b4e001b82d28006e133a001b83028006e0ab6001b82a58006e0aba001b82ab8006e006e001b83068006e045a001b864b8006e0fee001b80988006e0056001b81b78006e073e001b800d800b6060e002d810d800b60092002d8360800b60b3e002d80a6800b60c32002d8626800b61a4e002d8017800b6005a00318577800c607e2003181f5800c607da00318021800c6013e003180c8800c609de003180d3800c603e208968017c161c1179002d8000800b6000a002d800a800b6006e002d8306800b60ab6002d82ae800b6045a002d83fb800b60036002d810d800b6060e002d81b4800b6005e002d8403800b61006002d82ea800b6011e002d83da800b6077e002d8024800b60b52002d82ab800b60b82002d81d1800b60756002d8098800b60b42002d82a5800b6072e002d82cf800b6029a002d8626800b61a4e002d830c800b60a06002d81cf800b606de002d864b800b60032002d83b1800b60c0a002d803c800b6017e002d8016800c611e200318199800c60062008b804f8022e010e008b84438022e0226008b80f88022e020a008b86b88022e00b60afa8016c0004005b00050016c0054005b00370016c1834005b055b0016c1574005b022d0016c1fdc005b001b0016c086c005b03070016c0da4005b002f0016c201c005b08030016c1754005b008f0016c01e4005b07b50016c1e24005b03bf0016c0124005b05a90016c155c005b05c10016c0e8c005b03a90016c0eac005b01310016c1684005b054b0016c0e5c005b059f0016c0534005b0c4d0016c349c005b06190016c0e7c005b036f0016c325c005b07630016c0ef4005b0d170016c0d5c005b002d0045c04a40117012d0045c022c0157044b0055c069c08b5008f82af8023e0aba008f86568023e1aa6008f82c78023e0516008f81998187a00f307b5003cc0efc00f30005003cc0da400f30015003cc006c00f30307003cc012400f305a9003cc155c00f3002f003cc200c00f30807003cc175400f305c1003cc0e8c00f303a9003cc0eac00f3055b003cc157400f30001003cc00dc00f3022d003cc1fdc00f3021b003cc04c400f305a1003cc152c00f30397003cc167c00f3014d003cc313400f30d27003cc186400f30763003cc169c00f305a5003cc267400f306c1003cc0e7c00f3036f003cc00ac00f30c97003cc183400f30019003cc0ef400f30789003cc01e4011f0a270047c345c011f002d0047c1f64011f036d0047c04a4011f012d0047c202c011f036b0047c022c011f044b0047c116c011f07ad0047c073403d9008b86cc8022e1406008b83d88022e0f76008b80438022e12b6008b83948221a00f303a9003cc001400f30369003cc006400f30397003cc169c00f305a1003cc23c400f30333003cc209400f307cb003cc0e6c00f30031003cc01e4011704110045c120c011704950045c124c011701550546401e6013e007982d0801e60b4e007982d2801e6133a007984f6801e60c0a007982ab801e600f2008b82358022e15f6008b85698022e090e008b82778022e02aa008b80eb8321200f3009f003cc140c00f30897003cc2d7400f301f1003cc11a400f304ef0242400c60b4e003182d2800c60b4200318225800c608b20031822d800c60e560031839b81142005b00050016c0054005b001b0016c0c1c005b03690016c00bc005b08070016c0ea4005b08030016c0eac005b055b0016c1574005b00010016c00dc005b022d0016c1fdc005b021b0016c04c4005b07b50016c1684005b03bf0016c152c005b03970016c0124005b059f0016c0534005b0c4d0016c349c005b06190016c140c005b07630016c169c005b05a50016c2674005b06c10016c0dbc005b002b0016c325c005b060d0016c0064005b05570016c289c005b0d170016c1f64005b002d0018c04140063005b0018c314c07fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d8340800b60cfa002d8562800b60a0a002d8656800b60f6a002d8314800b6077e002d81de800b60bfe002d8202800b60236002d82ab800b6154a002d833d800b60cfe002d8341800b60d0e002d8345800b61406002d8361800b60b52002d8207800b60d3e002d83aa800b60b4e002d81d4800b6065a002d82e0800b60d62002d846d800b612aa002d8041800b60c1a002d8273800b6019e002d83e3800b60c7a002d8062800b6004e002d8064800b6019a002d8464800b609f208a48015c2594005707c30015c1a34005706890015c1a14005706810015c19f400570ac50015c14140057040d0015c155c00570aa50015c19ec005707550015c1ed4005705ff0015c1014005703110015c0d94005705990015c18a4005703bf0015c16a4005705a10015c31640057078b0015c1f4c005702e10015c0cb4005703af0015c1044005700990015c1d3c005705c10015c24cc0057037d0015c08b4005709550015c06fc005707c70015c03640209001b84b28006e081a001b82ab8006e154a001b833d8006e0f6a001b81df8006e077a001b82ff8006e080a001b808d8006e0eaa001b81888006e06ca001b82cc8006e0c52001b83e18006e0d1a001b83448006e0d0a001b83408006e0cfa001b82d48006e0b4e001b819a8006e10e2001b862c8006e18c2001b82bd8006e0bca001b81da8006e159e001b83f18006e1986001b86888006e0822001b804c8006e015a001b81c38006e0b82001b83168006e02d2) (ReplayFast.packedGroup 0 0x2d81da800b612ca002d83e1800b60d1a002d8344800b60d0a))))
def a17 : List (Nat × Nat) := [(0,0xe1060824c09a041), (2,0x3841980c104981f009801c), (10,0xfd07903c41c80e1066830415a07c), (12,0x1c20c1058024c08203d), (13,0x1fa0f007083341820b0056824c08201c), (21,0xfd07d03c01c20cd06082f813009302080f006001c), (22,0x3f41f60ed07083341820be05d026012604101e00c005a01c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8386198020e02d2008382418020e07aa008382338020e14860444801bc1ed4006f03bf001bc18a4006f002b001bc006c006f05a7001bc236c006f0575001bc00bc006f0957001bc013c006f0a4b001bc1794006f0639001bc0ebc006f057b001bc16a4006f0557001bc1704006f03a3001bc0ed4006f0311001bc0d94006f0599001bc17fc006f0019001bc1684006f05a5001bc2674006f09ed001bc18b4006f039f001bc00dc010706450041c250c010706550041c0dac0107039b0041c34340107028f0041c0a0c01070a070041c022c010701050041c06fc0107008f0041c002c01070cf90041c186401070083004fc1224013f06b5004fc34ac08c50083830c8020e020a008380878020e0106009f80b68027e0c7e00308005c013c00170a4b0005c1ed40017000b003c4023e08fa008f823d8023e160a045e8045c13fc0117050702334002e0f6a000b81df8002e077a000b808d8002e0b42000b82d38002e0b4a000b84ce8002e020a000b80838002e0106000b85c98002e0796000b821c8002e0282000b8005821e2010701050041c068c010707b50041c0efc010703bd0041c046c010708d30041c2954010704490041c05cc0f45007981df801e6077a007982d0801e60b4e007982d2801e6133a007984f6801e606e60079823c801e60912007984a3801e615a20079822a801e608c6007981e8801e608860079808e801e602360079833a801e61922007986a6801e600160c9e801bc1794006f07b5001bc17fc006f0365001bc0c44006f062d001bc0e7c006f03bf001bc18a4006f002b001bc006c006f05a7001bc236c006f0575001bc00bc006f0957001bc013c006f0a4b001bc18e4006f057b001bc16a4006f0557001bc1704006f03a3001bc0ed4006f0019001bc1684006f05a5001bc2674006f09ed001bc153c006f054b001bc1d3c006f02ad001bc08e4006f0d67001bc1ffc006f0cbb001bc258c006f08f9001bc0414006f0619001bc06fc006f0037003cc11e400f30489003cc1ad400f30d2b0231400de14960037831c800de12c600378082800de03460037830c800de0f6a003781df800de077a0037801b801e600f2008382998020e02360083829c8020e0a6e008384b08020e1612047c803cc00c400f305a1003cc169c00f305a5003cc267400f30b93003cc00cc08b50037830c800de0f6a003781de800de0c0a003782ab800de11a60037823e800de14a60aee8018c1f0c0063068d0018c1a24006306850018c11ac00630d4d04cd400be045a0c488015c0d94005705a90015c155c005702fd0015c2544005703310015c2ab400570c890015c1cc40057078d0015c193c005705dd0015c172410bd001b83da8006e0c52001b81df8006e077a001b82ff8006e12ca001b82028006e0236001b82ab8006e154a001b833d8006e0cfe001b83418006e0d0e001b83458006e1406001b83618006e0b52001b82078006e0d3e001b808c8006e06ca001b82cc8006e076e001b800c8006e0742001b83e18006e0d1a001b83448006e0d0a001b83408006e0cfa001b82af8006e06e6001b82ae8006e081a001b800d800ae07fa002b8053800ae0056002f83c4800be005e0031869c800c60caa00318145800c61a4a0031805e800c6076a00318562800c6070e003180ad800c60b8200318358800c60a0a00318103800c6140a003184aa800c602e60031806d800c614aa003180d1800c603f20031848c800c6020a0031844a800c6116200318295800c600a6003186c1800c60a4609f28017c029c005f09650017c155c005f0aa50017c19ec005f067f0017c1a0c005f06870017c1a2c005f0a030017c275c005f07bb0017c16a4005f040f0017c1a7c005f07b50017c0ef4005f03bf0017c17fc005f04050017c0464005f011b0017c0474005f0a5b0017c0fec005f06290017c0dcc005f03930017c0a44005f02950017c0a3c005f02930017c0ffc005f015b0017c255c005f04010017c1c94005f0c910017c081c005f0c7d0017c2a6c005f01f10017c3294005f0ca103d2400ae12ca002b8206800ae0036002b81fe800ae014e002b83da800ae0c52002b81df800ae077a002b82ff800ae080a002b808d800ae0aae002b8552800ae0cf6002b833f800ae0d06002b8343800ae0d16002b8501800ae0d86002b82d4800ae081e002b834f800ae0622002b81b2800ae0b32002b800c800ae195a002b8015800be055a002f8018800be18b2002f83c5800be0fa6002f81d4800be065a002f845d800be075e002f8017800de08220037804c800de0d62003781cd800de0a8200378283800de02d20037844d800de03820a548018c0ab400630cad0018c0c44006303650018c1664006307b50018c0efc006305a70018c0ed40063002f0018c216c006302e10018c0cb4006308670018c0d4c11b5002f8154800be0726002f84b2800be081a002f83da800be0bfe002f8202800be076e002f83e1800be0d1a002f8344800be0d0a002f8340800be0cfa002f81d7800be0bca002f8208800be0132002f80b4800be005e00318563800c605420031814e800c60532003180ad800c607fe00318200800c61a9a00318533800c6034e003180fd822c2005f07b50017c17fc005f09650017c1014005f04110017c05a4005f05070017c029c005f07c30017c1a34005f06890017c1a14005f06810017c19f4005f002d0017c2b14005f06450017c250c005f036b0017c0e6c005f089b0017c06fc005f01b70017c1d84005f03c50017c33e4005f06190017c138c14d9002d8283800b61266002d8029800b6037e01048015c32b4005709650015c10340057001b0015c0ff4005700a70015c1d54005707b50015c17fc005704050015c0c44005703650015c1664005700190015c1f0c0057068d0015c1a24005706850015c1a040057067d0015c195400570ac50015c00ac005b002d0017c216c005f05750017c0ebc005f05e50017c0b0c005f04110017c0264005f02390017c08b4005f09330017c2b3c005f07c70017c06fc0ec1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3782e882f62001708670005c0e7c00170cbf0005c1684001706390005c1d3c0017008b0005c002c006f036b0322400be0f6a002f82d3800be11b6002f83c4800be077e002f8314800be0056002f800d800be0622002f81b2800be0b32002f82ff800be0032002f81de800be0f86002f8346800be0d12002f8342800be0b4a002f82af800be0aa6002f82ae800be0af6002f82ba800be075e002f82f2800be0c72002f8017800de12ae00378525800de009e0037801b8020e0732008381718020e1a22008381798020e05fe0083865f8020e11c60083840d8020e0516008381568020e051e0083840b8020e01160083803c8020e0736008380828020e0346008380df8020e17be008380478020e030e) (ReplayFast.packedGroup 2 0x5c1694001705a70005c219c0017081b0005c2054001709570005c013c00170cbf0005c0e8c001700190005c154c0017054f0005c215c001700370005c18e40017008b0005c002c010701050041c10fc010703cd0041c04441639003783b3800de183e00378190800de10a2))))
def a18 : List (Nat × Nat) := [(5,0x4001fc0f4078039c1c20dc06803281900c105c02d81600ae05602a414009e04982400f406c02080f804801d), (13,0xfd078038419a0c1058024c08201c), (21,0xfd07883901c20cd0628304160093), (22,0x2000f2074038812408203e01e00c003e019), (23,0x7f03f41f60f5075038419a0c105802b8126041), (24,0x1fc0b6057024c0de036), (60,0x7141fc0f006402d815c0ac04982400e003e018008003e01d), (69,0xf805b024c082039)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fd041140096008e0025804a8009611220025844980096110e002580128047e09b6073e808ec1a54023b0699008ec24dc023b072d008ec15fc023b058f01604046e1b0a011b857481a4a007f0147001fc13741a6500098004800fe12d2003f801f826f202330205008cc07fc157d011784318045e04220844808ac359c08bd010783478041e0b32010783528041e0e5e010782f28216a01f70a55007dc223401f70173007dc0ea401f7016d0500403de107e00f78420803de0b1a00f782d7820b2016b0687005ac1a34016b06bb005ac179c0d510069827f801a601ae00698034802d6020600b58274802d201eb02650324403ce07ba00f382f380f6a01e300670078c0194159500e784c38039e130a00e785e78039e034e00e784af8039e01ce00f180f9835d201df075b0077c282c01df0a370077c275c01df08ab0077c17ec01df068f0077c1a9401df01450077c054401df0149024d403ae077e00eb81de803ae0b6200eb8163828fa01d3035f0074c099c127d00e580b282d1201c303a70070c16d401c307b10070c35cc01c309070070c265c01c3013705b54036e0ca600db82ed821da01b3021d006cc0be401b30269006cc194c01b305db006cc092401b30cf705354034e0aba00d386568034e049600d381a4834a2019f07c30067c1efc019f0d310067c31a4019f06870067c1a2c019f068d0067c1aa4019f09ff0067c2acc019f037d0067c3514019f0231065c4014606e2005182d08014600a20a588066c09b4019b032b040e403260abe00c982ad8032604fe00c98140809e2002702f30009c16a4002705a70009c155c002703bb0009c1de4002706510009c0c540027062d0009c0c44002702e50009c24140027081f0009c1dac002707ef0009c16e4002705cb0009c1ff4002708350009c0a3411b1001182a9800460a9e001182a58004600260011800881aaa00bb04dd002ec0174019305150064c003c13cd002782368009e1316002783438009e0d16002783e18009e0b52002782a98009e0a9e002782a58009e0b42002782ab8009e060a0027813a8009e018a002783b78009e0b3a0027834d8009e0d3a002786348009e0c1e0027854b8009e103a002781dd8009e066e002782398009e004e00c98237803260c8e00c9809b80326195200c980a880326019200cd81f780336019a00cf82b78033e0b1600cf830a8033e0be600cf82018033e029200cf82a48033e09ba00cf802e8033e0a2e00cf85f5822a2019b02750066c0854019b08730066c213c019b043d0066c15dc019b06150066c100c019b000f053b4032608da00c982398032602a200c9813a80326018a00c9810a803260c0a00c982ad803260ab200c982ab803260b1200c98415803261a6a00c9856180326045e00c984278032606fa00c981148032602be00c9821e803260fd600c98201803260aee00c98576803260bb600c980078032616220d5c8013c1f0c004f098b0013c09d4004f00c50013c1dbc004f0d310013c0854004f03050013c0c94004f09450013c009c07dd00c58313803160e2600c582c081a52004f02750013c10bc004f05570013c1f0c004f068d0013c1a24004f06db0013c19fc004f067b0013c1b5c004f06750013c262c004f06870013c1a2c004f0a030013c275c004f05a90013c11c4004f069f0013c1814004f03730013c152c004f05a10013c1dbc004f069b0013c1a74004f07770013c31a4004f060f0013c2a5c004f07d50013c2074004f03bb0013c0d74004f0aed0013c1a44004f0c6f0013c31cc004f0d890013c1c3c004f044d0013c1d34004f021d0013c1174004f08110013c009c018b00e90062c306c018b037d0062c07ac1125001782a98005e0a96001782a78005e0bea001782378005e0ee2001781058005e040a001781868005e08e6001784da811d2001b06050006c2af4001b03ff0006c114c001b03cb0006c054c001b01570006c0034002f001704e64012e01ca004b80108315a0083004b00204030e0c6600c3831e82ef201770605005dc155c01770afb005dc0f64017700590577402be0b4200af82d3802be0b4a00af84ce802be13da00af8568802be1b1204548020c1424008304dd0020c245c008300410057c21fc015f0d330057c001c079900ad8028802b600b20ac68026c2b14009b0acb0026c0134159100ab82d2802ae0ab600ab82ac802ae0b4200ab8120802ae047e00ab8400802ae1056082c8053c1814014f05570053c2bd4014f0d89020c4028e077e00a382cc8028e06c600a382f28028e0f1600a382a98028e10e200a3856b8028e194600a3816f8028e050600a382f08028e1a1600a3812b82382013f05a5004fc156c013f0559004fc1684013f083d004fc20fc013f082d004fc090c10550079803c81032011f038d0047c337c0585008383028020e0aae008382118020e014e0af8801bc00bc006f07c3001bc1a34006f0689001bc1a14006f0681001bc19f4006f0ac7001bc01840841002f8027800be00ae040a8015c1864005707c30015c1a34005706890015c1a14005706810015c28ac005700a302214006e077e001b82c38006e0b4a001b82af8006e0ab6001b82d08006e105a001b86588006e1002001b841e8006e0642001b84758006e047609308005c1ed4001705a70005c236c001707890005c18a4001705a90005c155c001705c10005c0e8c001703b50005c0efc0017002b0005c006c001703110005c0d94001705990005c17fc001700190005c0ef4001707c30005c16940017055f0005c154c001705590005c16840017055d0005c00bc0017085b0005c21c4001703a90005c0b84001709530005c0b7400170cbf0005c30d40017028b0005c255c001703930005c0aa4001702ad0005c0a3c0017004f0005c23440017057d0005c219c001703810005c0e7c0017081b0005c0f040017000b001bc323c006f074f001bc258c006f0cb5001bc1a0c006f0687001bc355c006f068b001bc3524006f07b1001bc280c006f07bb001bc256c006f0207001bc060411a5) (ReplayFast.packedGroup 3 0x50d003dc1a4400f7038b003dc28c400f7038d003dc1a6400f70693003dc021c00f7007b0060c0304026f0a13009bc1314026f04cd009bc1a0c026f0277009bc09c4026f0501009bc1524026f0687009bc131c026f04c3009bc1a2c026f0b81009bc2a4c026f01b7009bc1ee413c1012d845a804b6032608b68081c16cc020705b903ef402a609fe01028052c0e34014b00a50054c02a4025b09950096c264c025b056d0424404ae0b5a012b8388804ae0d16012b8187804ae0626012b84ce804ae132e012b82d1804ae1626012b8184804ae0bce09828094c0a9402530245051940486027a0121809b827f2023f0523008fc149416190095834a8025611aa07448023c1554008f02470023c087c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b82628026e0992009b82668026e0996009b833f8026e04ee009b81388026e0a02009b83518026e0d06009b82638026e0986009b83438026e02d6009b83458026e1052009b804d80306036e00c180e980306143600c1859680306145200c183c3803061a3200c1850f80306175e00c180d6803060a3200c18549803060a4e0976803dc1a5c00f7) (ReplayFast.packedGroup 1 0x7b803d8026e0d2e009b82868026e0d22009b84eb8026e0d26009b80718026e1462009b81c68026e132a))))
def a19 : List (Nat × Nat) := [(4,0x9e04901e00c004001d00d006402200c), (5,0x3f81fa0fb075038419a0c105802b8126041), (6,0xe006602b813809304802000a004f01800b804001f), (8,0xafc093027804401e004), (9,0x3e01c80e106783341900c5060024c102079), (11,0xf007003241800b704c824c102040), (13,0xe284001fc0f907a03c01c00c806082bc130093), (18,0x2aa04440dc05e01f00c005e02000f806401c004), (19,0x1e20e8066032418a0c0054824c122040), (21,0x1e00ac054024c082031), (23,0x1c009c049810404201f), (27,0x1c009e04e024c082021), (31,0x4600c2049014808003a019), (32,0x19009304801700b003b014807c03a019), (35,0x79039019e0b005782b414c08b), (37,0x4f01d80dc06002f01680a403e008), (38,0x174813c09c04c0240042018), (40,0x357847813c09302a013c07c03b00f8064022004), (46,0x4001840bc05002680b403a019), (52,0x50026c0c005b010406e03001780a4040016), (60,0x7141fc0f006402d815c0ac04e024c12007001f00c004001f), (61,0x1c407f02c415809104001f80fa04001780b004c008), (65,0x3c015809e049810406201e), (71,0x10006703041780b8050024c082031), (74,0xe202fc15e04f), (79,0x4001f20f607a03801900b80548294140093), (81,0x38a0fd07c83341820bf05802b4126091), (82,0x17e01d80aa0460104062011), (83,0x1fc0ae04f024c08001e), (84,0xa0030008203e01e00dc060020), (85,0x4001f20f407003201700b10548294140093), (86,0xba409e04e0084032011), (87,0x1fc0f0057024c0e0040), (90,0x6b032e87141980c8), (93,0x3f813809804982400fc021), (97,0x1f80f9078038418209e04e024c082030), (98,0xe506482c0152091), (100,0x1fe0b805b8298126036), (102,0x3c41dc0eb074034015a0a9), (103,0x32e97402c011e05c027813209304001e40bc050027812007c01f), (105,0x1fe0eb05f02bc12603a), (108,0x7883b81d60e406783301920c505f02bc126091), (109,0x4001e20eb06782f815e091), (112,0x1f80eb070033018009303301900bc04f02080e0060020), (114,0x17809402000f207603380c0052026), (115,0xc680b605702a010007f03c817809e016), (116,0x3fc1e20ec068033c1820af), (117,0x1c506a82f01580a004e8250120084), (119,0x6b10b003f01f00e0066032013008002a014009e020), (120,0xba40980480184082021), (121,0x7141980c804c0240030010), (122,0x3c41dc0be05782a414c08e), (123,0x10007c83d81e80e807003581900c5), (125,0x6362e885c017608003881b80d6050024811406002e), (129,0xfc07803b41ce0ac), (131,0xed60ec06e03040f8078), (138,0x1c507f03e01900c105f024c090036), (139,0x1e00e006002c41580a104e0240112087), (140,0xe7e0fc07802040fe061), (141,0xd5c118030815403e019), (142,0xe204001820a0), (143,0x71426c05f02b8104076037), (144,0x6ae0e281840a204f), (148,0x3c81c80cf05d82bc15a0a6051027c124084), (149,0x1bb01c20dd06c827c13a092), (150,0xe006f03501980c0051027013009002e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ab002fc0afc00bf02b7002fc0af400bf05eb002fc022400bf09d1002fc306400bf005f0031c018c00cf006700a4c1b2c029306c900a4c2c7c02930a5f00a4c2e1416f5008984e28022600aa00898252802260b2a008984dc80226077e008982db802260aca008982b4802260b7a008984b980226056e008982f580226180200898250802260a060089815f8022605560089806b80226094e008981ef802260142008982ab802260aa200898218802260b7e0089825c802260d3e008983598022612da00898388802260d1600898343802260d060089833f802260cf60089833c802260cee008982a6802260aaa0089861480226181e0089825e802260a26008983cc802260be2008984db802260bda0089804480526020a0149802f8052600c6014983658052612d606c88044c16fc011304b90044c1a7c011306b30044c25b4011307110044c1a2c011306870044c1a0c0113067f0044c19ec011306790044c19dc011305b70044c26e4011309a30044c266401130c290044c10c4011304a70044c16f4011305bb0044c155c011305550044c15440113054d0044c044c011301bf0044c0774011301510044c22b4011308870044c01ac0113006d0044c1ae401130089036340156094e005581ef801560142005584e2801560aae0055802a805261822014982f8805260a0e014984db8054a00ab09c5002ac053c00ab0583002ac0e2400ab03df002ac16fc00ab04b9002ac1a7c00ab06b3002ac25b400ab0711002ac1a2c00ab0687002ac1a0c00ab067f002ac19ec00ab0679002ac26e400ab03bf002ac155400ab0551002ac153400ab0557002ac1e6400ab097d002ac0df400ab005f002ac018c00ab005500a4c019c0293014900abc1b2c02af06c900abc2c8402af0b1f00abc0aac02af02bf00abc0ac402af090f00abc25ac02af05eb00abc17b402af078300abc2a8402af0b3100abc2e1416f1015384e28054e029e015382c18054e07120153806b8054e094e015381ef8054e0142015382ab8054e0aa2015382188054e0b7e0153825c8054e0d3e015383598054e12da015383888054e0d16015383438054e0d060153833f8054e0cf60153833c8054e0cee015382a68054e0aaa015384dc8054e1852015386078054e13460153825e8054e0a26015381df8054e0ad6015382b48054e0ace015386088054e020a015382f88054e134a015380898054e037e015380ee8054e05560153815f8054e0562015382f58054e02a20153854d8054e110e015382558054e04fa015384868054e1886015381a08054e1782099c80a8c152402a305b700a8c26e402a305bf00a8c12e402a3069f00a8c1acc02a3096d00a8c1c4402a309a300a8c266402a304a700a8c0ef402a3037f00a8c0eac02a30c3b00a8c2f9402a304bf00a8c1c9c02a307fb00a8c1ff402a303b500a8c0ec402a30d1f00a8c247413f9014f81c48053e138a014f806b8053e094e014f81ef8053e0142014f82df8053e0972014f834f8053e0d66014f84b68053e0e22014f83458053e0d0e014f83418053e0cfe014f833d8053e0cf2014f833b8053e1372014f86148053e097a014f82898053e0862014f82ab8053e10aa014f82508053e0a06014f80018053e0292014f86088053e136e0104806bc16fc01af04b9006bc1a7c01af06b3006bc25b401af0711006bc1a2c01af0687006bc1a0c01af04a7006bc26e401af03bf006bc154401af0555006bc153401af097d006bc15ac01af0569006bc159c01af0557006bc0e4c01af00df006bc037401af00d700a7c0344029f0bd700a7c12fc029f0b2100a7c12c4029f057f00a7c163c029f0bc100a7c278c029f05eb00a7c0d040b55014981ef80526138a014982df8052609720149834f805260d66014984b6805260e2201498345805260d0e01498341805260cfe0149833d805260cf2014982aa805260aa2014982a6805260aae014983cc8052612fa0149802f8052600c60149802a8052600ce01498365805260d920149859080526163e014982c280522000704e30001c155c000705550001c15440007054d0001c043c000701110001c2c5c000706b90001c000c029f006b044f405260ac2014984e28052612d6014982cb805261372014982a68052604560149807580526164e014984e8817b2028f04e300a3c155c028f055500a3c1544028f054d00a3c043c028f011100a3c2484028f0b1700a3c000c0d710145806b805160a06014580508051600c60145858d80516021e0104809fc04fc028b0b1900a2c06740bed000782aa8001e0aa2000782a68001e0aae000783cc8001e0cea000784bc8001e0eb6000784dc8001e0956000783ca8001e130e000785578001e095a0007824b8001e0946000783418001e0a26000786018001e000e014580318051602f6014585a8827fa00e7079d0039c06ac00e7007300a2c1ee4028b01bd005940506121a04ae809ec1544027b0555009ec1534027b097d009ec155c027b02bb009ec0afc027b0367009ec0d84027b09cb009ec2694027b05f1009ec12a4027b0af7009ec12fc027b09cf009ec1304027b0ab9009ec12cc027b016b009ec29f4027b090d0257404ee13a2085c809cc25e4027305bf009cc16f4027305bb009cc16dc02730711009cc2764027306c1009cc1a7c027306b10362404de0b7e013782de804de0b76013782db804de07c2013784bf804de0d3e0137833b804de0d620137833c804de0d8a0137833d804de0d820137833f804de0e2201378341804de0d160686802cc1cec00b30137002cc1a7c00b306b3002cc1d7c00b30711002cc1a2c00b30687002cc1a0c00b3067f002cc19ec00b30aab002cc016413f50137824e804de00b203e28071c158c13b900c1852680306133200c182d9803060b6a0980804dc1a5c013701cb004dc151c01370549004dc1434013709d7004dc1a4c013704e7004dc1c44013709e1004dc27b4013704e5004dc2b84013706b5004dc06e4013706f9004dc059c01370b6d004dc34640137051b004dc06b412ed) (ReplayFast.packedGroup 3 0x5870031c26e400c703bf0031c154400c705550031c153400c7097d0031c16fc00c705b70031c155c00c705970031c1e4c00c7096b0031c09c400c7005f0031c12dc00c700570031c2c8400c70b310031c2df400c7030d06314017e0ac2005f82cb8017e0b0e005f84dc8017e077e005f82db8017e0a9a005f851d8017e170a0b7c802ac16fc00ab04b9002ac1a7c00ab06b3002ac25b400ab0711002ac1a2c00ab0687002ac1a0c00ab067f002ac19ec00ab0679002ac129c00ab09b9002ac0efc00ab0555002ac154400ab054d002ac155c00ab0799002ac25f400ab05bd002ac16dc00ab0569002ac159400ab09c5002ac0f7c00ab00a1002ac015400bf04a5002fc165400bf0c01002fc25cc00bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b70031c159c00c700630033c126400cf00530033c019400cf005b0033c2c8400cf0b1f0033c1b2c00cf07830033c30f400cf0a9f0033c2eac00cf093d05be4018e1372006381df8018e0aa2006382aa8018e0a9a006384be8018e0b7e006382ab8018e00c60067824f8019e00c2006780278019e163e006785908019e153e090e8031c0df400c7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x96d0031c1c4400c7068b0031c1a1c00c706830031c19fc00c7067b0031c19e400c709b90031c0efc00c705550031c154400c7054d0031c155c00c707990031c25f400c7) (ReplayFast.packedGroup 0 0xc7037d0031c161c00c705bf0031c12e400c7069f0031c1acc00c7))))))
def a20 : List (Nat × Nat) := [(1,0x2c0050414603c01c00c005e02d0148048022004), (3,0x3f01e00b605602a0146098048010406c030), (42,0x3f01e00ae05182400e0041), (44,0x1e00a204c02400e006a033019004201d), (47,0x8003f01f20f007083041500a304e8264122041), (49,0x8003f01f20f006a030417c0a304881c0082021), (57,0x71410007903a01c40ce03e01d80e006e02f), (77,0x3b51abc3880f807903c010007d03d81e40d406601c00c005a02a), (96,0x39f01a80cc064), (107,0x3c01820ae05181c008203f), (113,0x19a0bb050027c13a085), (155,0x14609003501980c8010), (156,0x6af05181a80cc064), (157,0x4041fc0fc0780380146090), (158,0x4041f80f0070830417c0ae051827c0fc041), (159,0x10007103601a009a03c01800b4052011), (160,0x3f81f00be05c028c0fc036), (162,0x8002080f006e02f01680a4032011), (163,0x5800a0828c07803701800bc05a0290130048022004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1270035c22bc00d7053f0035c24bc00d708870035c01ac0293001d035c401b60aae006d82aa801b60aa2006d82a6801b602ca006d803680526031e0149841480526115a014984618052609a606b88093c0ed4024f05bf0093c12e4024f069f0093c1acc024f096d0093c1c44024f068b0093c1a1c024f06830093c129c024f056b0093c15a4024f05430093c0724024f01c30093c24bc024f04b10093c12fc024f0bcf0093c1644024f02a301444024603ba00918088802460a92009181de8024609c6009180308024613fa009184e382fba00c301bf0030c043c00c3016f0030c29b400c30127068c4003e1372000f82df8003e0972000f834f8003e0d66000f84b68003e0e22000f80318003e00aa000f83458003e0d0e000f83418003e0cfe000f833d8003e0cf2000f833b8003e0b6e000f84d18003e1332000f86148003e097a000f82898003e0862000f82538003e077a000f82de8003e0b76000f82ab8003e0aaa000f82a88003e0a9a000f806b8003e15ce000f86808003e094a000f80308003e0be2000f84db8003e0a0e000f82a48003e001e009181cb802460bfe009184fe802460fe20091807f802460942009182718024602de00918082802460292009180358024600da0091835c802460d8e0091803e8024602ee00918452802460122014b80dc8052e14da014b8093834620293057f00a4c138c029305b700a4c26e4029305bf00a4c12e40293069f00a4c1acc0293096d00a4c1c44029309a300a4c2664029305bd00a4c16ec029308a700a4c2d0c02930b3b00a4c0ec4029306c700a4c1ab4029309bb00a4c06940293029b056840416094201058271804160b7e0105825c804160d3e010583598041612da01058388804160d1601058343804160d06010582db804161372010584d180416133201058253804160b7a010582dd804160956010585e780416150a0105856e80416167606c6807fc160c12f500a180a5802860a0e00a182898028600b600a1826e80286020a00a1808480286037e00a184658346200cf0a9f0033c08e400cf09b90033c17fc00cf054d0033c165c00cf02170033c0c4c00cf0a3b0033c1d3c00cf05730033c0afc00cf097b03994003e097a000f84dc8003e0b7e000f825c8003e0d3e000f83598003e12da000f83888003e00c6000f80308003e0be2000f82a48003e0a0e000f82f68003e136e000f802a8003e15ce000f82528003e0d16000f83438003e0d06000f86808003e01ae000f82898003e094e000f82a88003e0aaa000f82a68003e12fa000f82ab8003e132e000f80078019e12d60067824c8019e01120067803380286163e00a1815780286057600a1815f8028606c200a184e480286134a00a1825f80286131200a1862180286094200a185378028603aa09388007c1294001f05bf0007c12e4001f069f0007c1acc001f096d0007c1c44001f09970007c05fc001f054d0007c16dc001f09b90007c018c001f03bf0007c167c001f05070007c1a2c001f06870007c1a0c001f067f0007c144c001f05510007c1554001f097d0007c155c001f049f0007c1f84001f000f0050c055401430c850050c0774014301d50050c317401430bef0050c2c7c0143008d04c94019e00aa006785738019e094a0067825e8019e0b7e0067825c8019e0d3e006783598019e12da006783888019e132e006780bf8019e0a9a006782db8019e1372006780318019e077e006782cf8019e00c2006782f88019e0a92006782838019e136e006783458019e0d0e006783418019e1a020067806b8019e0a26006782538019e0aa2006782aa8019e12fa006782ab8019e01120067858f8019e00ce00a1824f8028600b600a180078028602aa00a184f280412011305130044c0194011309130044c077402090067802a8019e0466006784dc8019e0b7e0067825c8019e0d3e006783598019e12da006783888019e00c6006780308019e136e006783458019e0d0e006783418019e15ce006786808019e0cfe0067833d8019e1b0a006784d18019e097a006782898019e0aaa006782a88019e0a9a006782ab8019e0f320067833a8019e153e0067849e8019e0f22006783c78019e0f060067825f8019e13220067836a8019e00a60a4e8031c1a2c00c703bf0031c0ef400c702c50031c0b1c00c709830031c179c132d006182df8018609720061834f801860d66006184b6801860e2200618345801860d0e006183418018600aa00618573801861a020061860c8018606fa006182c3801860cfe0061833d801860cf2006184dc80186077e006182aa801860aa2006182a6801860aae006183cc8018612fa006182db801860ace006182b28018600c60061815580186055e006180308019e0932006780298019e00ca0067802d8019e16420067858f8019e0d96006783c18019e187a0067854f8019e185a0067849e82df200c302af0030c26e400c303bf0030c154400c305550030c153400c3097d0030c16fc00c305570030c019c00c3049f0030c01840113004f0044c2c7c01130b210044c2a7c121d006781558019e156a006781578019e054e006781be8019e0b0e006784dc8019e077e006782a88019e0aaa006782a68019e12fa006782df8019e0b6e006782ab8019e12d60067802f8019e096e0067802b8019e1642006785988019e16fa006781868318a00c705bf0031c12e400c7069f0031c1acc00c7096d0031c1c4400c7068b0031c1a1c00c706830031c015400c70ae70031c340400c70c190031c03fc00c7037d0031c129400c700d70031c19fc00c7067b0031c19e400c705b70031c26e400c709a30031c266400c70d850031c12f400c705130031c129c00c705550031c154400c7054d0031c155c00c707990031c25f400c700630033c0ad400cf02bf0033c0d9c00cf035b0033c12dc00cf04bf0033c272400cf00570033c019400cf00610033c2f1c00cf0be50033c262400cf0c430033c2c8400cf06c90033c1b2c00cf06590033c2cc400cf0ab50033c07bc00cf09970033c24e40941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10f806f8043e01ba010f80688043e097e010f85908043e0962010f861b8043e137e010f824c8043e093e010f802d8043e0c22010f80ee8043e0122010f82528043e12ea010f82c88043e0432010f81448043e11de010f81da8043e075208ae8035c128400d709a70035c152400d705070035c26e400d7069b0035c16fc00d704b90035c1a7c00d706b30035c25b400d707110035c1a2c00d706870035c1a0c00d7067f0035c19ec00d706790035c19dc00d705b70035c268c00d709990035c30a400d705130035c10c400d704a70035c16f400d705bb0035c155c00d705550035c154400d7054d0035c040400d7010f0035c044c00d701dd0035c024400d704a50035c01b400d706c70035c063400d7) (ReplayFast.packedGroup 2 0x6b825e801ae0976006b82a4801ae0a0e006b84db801ae001e006b802a801ae0b7e006b825c801ae0d3e006b8359801ae12da006b8388801ae0d16006b8343801ae0d06006b8289801ae094e006b82a8801ae0aaa006b82a6801ae12fa006b84dc801ae0ad6006b82b4801ae0aae006b84d3801ae0942006b80358043e0726))))
def a21 : List (Nat × Nat) := [(7,0x3f01e00c1057028c0e0041), (48,0x28208003e81e409204501c00c0052024), (49,0x1ab838a0d5), (51,0x3e01d00e106a03341820a304e8260122041), (53,0x7e03e01e00ae054028c0e0041), (54,0x58009704a0146079033813c07c03001780a4024004), (68,0x2000fa074030813408203e01c00c005a019), (72,0x1ab838a14104001f40f203c01c00c005a029), (80,0x10007d03c812408a04101f00c003a019), (127,0xe806082a4146091), (130,0x1e00b605702a014608003e81e40e006801f00f006002d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x505000fc1b24003f0ab5000fc084c003f026b000fc1294003f001f0027c228c009f036d0027c203c009f0c3f0027c1b54009f004f002bc015c00eb06cb003ac2adc163d001f855a8007e04d6001f82528007e0956001f80f88007e12f6001f81d28007e094e001f82df8007e0972001f834f8007e0d66001f80328007e1372001f84b68007e0e22001f86c28007e00c6001f84c78007e0d16001f83438007e0d06001f833f8007e0cf6001f833c8007e0cee001f82db8007e1346001f84cc8007e1852001f82678007e0862001f82de8007e0b76001f82b58007e0ace001f82ab8007e0aaa001f82a88007e0a9a001f800f801d618860075803e801d60d8e0075835c801d602460075803a802161236008581d88021613760085813c8021605460085811180216097e0085850481b3a00ff0431003fc26e400ff05bf003fc12e400ff069f003fc1acc00ff096d003fc1c4400ff0c29003fc1a2c00ff0687003fc1a0c00ff067f003fc19ec00ff0679003fc19dc00ff001d003fc019400ff05b7003fc268c00ff0999003fc16f400ff05bb003fc155c00ff0555003fc154400ff054d003fc01ac00ff08ad003fc007c00ff06c7003fc01d400ff06b9003fc01f400ff0085003fc129400ff04b1003fc09ac12e9001f803f8007e010e001f82528007e0962001f8135825d2003b0557000ec1554003b0551000ec1534003b001d000fc007c0d71006b82ab801ae0aaa006b82a8801ae0a9a006b8497801ae110e006b826b801ae003a06b88032c16dc00cb09b90032c25b400cb07110032c268c00cb09990032c16f400cb05bb0032c063c00cb018d03634016e03ba005b80898016e0222005b84b68016e0e22005b83458016e0d0e005b83418016e0cfe005b833d8016e0cf2005b833b8016e0b6e005b84dc8016e1346005b84cc8016e1852005b82de8016e0b76005b82ab8016e0aaa005b82a88016e0a9a005b84c48016e1886005b85998016e13b6005b83638016e0a76005b803a8016e110e005b800e81ae200a700210029c162c00a7000f0029c015400a705bf0029c12e400a7069f0029c1acc00a7096d0029c1c4400a7068b0029c1a1c00a706830029c26e400a70d850029c12f400a705130029c129c00a705bd0029c16dc00a705690029c159c00a705650029c0e3400a70d010029c2ad400a707f30029c25d400a709730029c126400a7036b0029c262400a7059b0029c141400a7049f0029c016c00a704dd0029c184400a7010b0029c042400a701dd0029c283c00a708f70029c21f400a7052104d040086001e0021802a800860b7e0021825c800860d3e002183598008612da00218388800860d1600218343800860d060021825e80086094e002182de800860b6e002182b4800860aca002184db800860976002180358008601a2002180108014e071a005386808014e134a005382b7825ca004304bb0010c141c004309b70010c26e40043069d0010c1a6c004305bf0010c12e40043069f0010c1acc0043096d0010c1c4400430d850010c018c0043098f0010c1a2c004306870010c1a0c0043067f0010c19ec004306790010c12f4004305130010c0ef4004305550010c15440043054d0010c155c004307990010c15ac004305690010c04040043010b0010c0434004301bf0010c0774004300530010c1264004300dd0010c1b2c004300650010c347c004303b50010c037c004304b10010c164c004302850010c0ddc004302250010c0084021f06bd0087c0714097d002182aa800860aa2002182a6800860aae002183cc800860b7e0021825c800860d3e002183598008612da00218388800860d1600218343800860d060021833f800860cf60021833c8008613720021825e8008601ba00218365800860cea002180108043e0546010f84df8043e0956010f848f81b5200cb09b90032c1a6c00cb05bf0032c12e400cb069f0032c1acc00cb096d0032c1c4400cb0d850032c16ec00cb05b70032c12d400cb09fd0032c17fc00cb07f10032c25ec00cb056f0032c15cc00cb0a3b0032c12dc00cb00650087c2f541479002184dc800860b7e0021825c800860d3e002183598008612da002183888008600c6002181bf800860e4e002182aa800860aa2002182a6800860aae002183cc800860d1600218343800860d060021833f800860cf60021833c80086097a0021806e800860d96002182a4800860a0e0021828980086077a002182de800860042010f84c48043e01be010f868f8043e12de010f84578043e096a010f84fe8043e073a010f81d48043e05ea010f810b8043e123a010f84218043e0762010f816d8043e05ce010f846c820da01bf05b7006fc26e401bf096d006fc1c4401bf09a3006fc266401bf0d85006fc16f401bf05bb006fc072401bf01cb006fc1b1c01bf09a1006fc06a401bf014305724014e0976005382df8014e09720053834f8014e0d66005384b68014e0e22005384dc8014e077e005382b38014e0b12005381098014e12f60053847d8014e12e20053816a8014e094a005381ca8014e145a005384fe8014e093e005380aa8014e02fe0c848010c26e4004307890010c1c4400430d850010c018c0043098f0010c1a2c004306870010c1a0c0043067f0010c19ec004306790010c1554004305510010c1534004305570010c1e64004306750010c15ac004305690010c0374004306cb0010c26fc004305930010c1b540043028b0010c014c00430021006fc1c3401bf03770448403760a9200dd828980376077a00dd802d8037609ba00dd80508037613fa00dd84e38037602aa087a8068c141c01a305bf0068c12e401a3069f0068c1acc01a3096d0068c1c4401a3068b0068c1a1c01a306830068c144c01a304a70068c154401a305550068c153401a3097d0068c155c01a303930068c037c01a300dd0068c0344021f0bd70087c12fc021f0b210087c12c4021f05810087c26c4021f0c370087c26fc021f09bb0087c0e94021f04990087c127c021f03b10087c016c021f07870087c06fc0c21) (ReplayFast.packedGroup 1 0xfc1e64003f0675000fc25f4003f007f000fc044c003f009d000fc185c003f0101000fc0df4003f04f1000fc13fc003f))
def a22 : List (Nat × Nat) := [(14,0x160014604f017804801e004), (15,0x2e816a01f80f907903c01a00c806002e015c0a9051824812208a0430210100070027813009204101f00f006002f), (16,0x3f01f00f0057028c0e0041), (41,0xfc07802b81520a304001c0082031), (45,0xe8014105d02b81580a304001f409e03e01800bc05a012), (50,0x74005181bc09e02f), (53,0x160025c0a3037013c07c03001780a8024004), (110,0x35707142f811c04001f40f204101f00c003a019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1759 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1759 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1759 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1759 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1759 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1759 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1759 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1759 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1759 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1759 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1759 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1759 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1759 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1759 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1759 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1759 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1759 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1759 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1759 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1759 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1759 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1759 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1759 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1759 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1759 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1759 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1759 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1759 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1759 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1759 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1759 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1759 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1759 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1759 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1759 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1759 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1759 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1759 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1759 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1759 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1759 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1759 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1759 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1759 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1759 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1759 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1759 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1759 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1759 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1759 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1759 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1759 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1759 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1759 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1759 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1759 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1759 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1759 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1759 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1759 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1759 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1759 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1759 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1759 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1759 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1759 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1759 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1759 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1759 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1759 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1759 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1759 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1759 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1759 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1759 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1759 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1759 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1759 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1759 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1759 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1759 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1759 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1759 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1759 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1759 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1759 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1759 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1759 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1759 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1759 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1759 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1759 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1759 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1759 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1759 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1759 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1759 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1759 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1759 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1759 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1759 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1759 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1759 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1759 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1759 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1759 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1759 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1759 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1759 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1759 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1759 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1759 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1759 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1759 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1759 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1759 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1759 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1759 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1759 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1759 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1759 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1759 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1759 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1759 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1759 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1759 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1759 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1759 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1759 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1759 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1759 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1759 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1759 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1759 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1759 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1759 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1759 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1759 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1759 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1759 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1759 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1759 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1759 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 45, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1759 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9197) : outRef i%2≠0 → outRef i/2<1759 ∧ newAt (outRef i/2)=i := by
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
        · by_cases he135_139 : i<8896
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
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
          · by_cases he139_141 : i<9024
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · by_cases he142_143 : i<9152
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9197 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9197 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9197 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9197 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9197 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9197 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9197 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9197 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9197 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9197 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9197 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9197 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9197 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9197 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9197 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9197 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9197 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9197 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9197 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9197 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9197 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9197 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9197 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9197 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9197 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9197 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9197 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 31, newAt (1728+i.val)<9197 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1759) : newAt i<9197 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
