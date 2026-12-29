import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x346d1ea347cd2147c1158457930145551684c55157501d15d4c0245991389b93edc9c3916244d4c5879739a07ad3df8f5e4520f693da107641d4f4c913243d90563e53a20e873f58fce0abcfcd3a30e8d3a181863a0cd27177896a1664b0916e45b8249c9261604b0b25b05dd087c34b else 0x911241c901e3ed45e919642810ab5b84f983e896763e7cf9e927a47991764439018d495d497532c916d6266966e5fa166c5b486335ce5664598d6cf5b3960810617380d6435857c56895a0160e04515f504495f0043d5e591b2464916a44f9102418900cc9032451a432e8c9334b4d17) else (if page < 3 then 0x6c29b037a91b0679b9eaa7aadea37a81e9f6bb9af16f15aec7155c56711dc437109bd06f79bcd6f2dafc6c25afe6be5af855cd57461ed57655ed87d55fd880932a4c892fa4a791f647391ae461911d421508d42e931a4bc91ee47191a64454c853284c8132a5fc58ca92ee47a917a454 else (if page < 4 then 0x6c5a2828a796045809ff1553155355355c857295c586615cd571e19b57261f3865dfd07f21fd37f25fce7f6216e7f2a1c37f3e1678831fd285ae1c14fb1f5a4b412d17581d4483bdd427549d5174f61647555d3f753e133858a1636fa1b137139ea67131bd86f6de757d3df4a7d21f47 else 0x89522558d6a35e8d6e35f8eaa3ae887622a8d5a33e867a1a1869a1a2869217a85e63138e5a14c8bf62ce8c61fe37f81fe77f85fe68d45f977e7a2f27e722f18d3df2d7cb1d6b8af5d6e8b95c3c5c6d71f5dfd77e5e3d77b5e2577d5e3978d6fb9bec8a41beb8b45b196c6228b6c5e288))) else (if page < 7 then (if page < 6 then 0x20a870a1c046fb1bb06df1a7468e14e853114a050413cc4e4134c4af125556489fd5d8663998165e59676591947650992863f98f1636183f60a981b60297f35f697a85b91677536147f4de123a42c0e0235689f41fa077c18f84520d7424f89ce27600062788e7a27a8dca3a08eb6253 else 0x49a525d44d112c448511743e10e043490c141a9062416104e410d03a408d0144024ff83ce0f333c88f163c38f053bd4ee83b68ecb300cbf82fd0be12f4cbc82ebcb9d2e3cb7c2dacb572ae8aad2a8ca9a2a2ca7d29bca612948a4128b08ff23ac8e223548cb22bc89a222c8762198853) else (if page < 8 then 0x57dc9f357d15f32c5cb1c4258b1a42493f82620f8b25e935e261cf8a4bf09823e1d2fa51f47761dd4e48493d24c4928e3f1d982a40a0c16c64d5912641d86961618525c316fd5bbd6c85b056b75ab1529547d519544950253b14e44ee93b44ead3a14e613824ab12a44a6128a4a05277 else (if page < 9 then 0x816dd107de5fc381623a98196064818e0627d7df5c8b6df5e8d49f5d8d4234e7ae9eb68ab1eb97ae23378aaa3357a0a2988a5e29676c63388caa326678df90850e23888260f67c621f57c920f586f9f1e83c61bd7999e8687e9e7e87ca053812203b80e9e7077c5b696a41a2363155f9 else 0x3cf95604fc0c14304d8795ecd7322b64906629d80f60397c85b2c02c647965b64a992b558e25953d972b941e50093fe4fe93f24fb93ea4f993e24f793da4f593d24f37b54c7b6965db476cdd9176c154f8c00ca232f62bc4738cfb763d498474550e470d57d80f12e77a6de8e7a75c41)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x7246078668a12a6b1e26f8d5d97e4c88e1f4ce55428135ff76655e5413e226251e1db2321e22d5249e7c5105d906ea19e56649fc426fd6de94119e83d1dafd7b0a16870bd99b8bf9ba15c79b806ebdcf9664d94d422109847711c66e1519994095527a21b396cba33400452ee44e5070 else 0x474d1d40721bfe0bb61e06b01e5d69021568561e9980241cf6e653e37b1e25b856615e88c9a41722dad16b420bd723e34087c61ec7d0a23188da2337b397f67da1c2e8c55fb20c8600c8015ae66ae5ac36aadaa16a96190864e19187a5abd891a2478925c1c7059c2466462b5833d98f) else (if page < 13 then 0x2718e674d0018d5538f4539811a007d47bd274c9d24b99ac48021e837514a646e793507bb62116adc31e87421f989adeb76eb21b886ea1b76cb62016941a4e676dd2d712cc8f6df0c99476cf8d7368b032c65c1a1f8d34e60c14a20f90cfa5e44e0807c81ef4d2832c526549b5e491d8 else (if page < 14 then 0x482204241b11375658d396bdcd46801959534a5edc34d9d0008118f763e188448c604348c10c52b6890741c8f405cd17ca55893f24bc113b3add8474e1d19c74ae04f15a9ed26659d2581a62257ba1fc2817e20e5ed92096b358d42f9a22b81a13232c3cb0c4bf63457ba82f34421159 else 0x73ecc9732097726701b9d7a61aad4709cc939903ed385d7bd07ece953f7de8981d97ba7f5163058c42ea0ba470e64e0c927ef84275dc18a3016974f3cf4c105d1deda1fe5f0b152576f2f94bb55dc597d0e4df743be006c34c5fbf8155ebd819cc05565157748757fa3508d4434cd959))) else (if page < 18 then (if page < 16 then 0x2ae1850447ce1238447ae49fd3244d0831573a10682ef50de3cae18c48e121c4b745e37a281fc6b4890a5451edb145847f2efc82c283081144d94ee43e8f3a5d05f0c73804f6655d55473ad10b44e206074b805c3d609c8468c3ef1ead1a20f884041cb42053f69c954c48f4e4fac977 else (if page < 17 then 0x531216039a9c0388091b15cf57dc63c1cdc0c75ca52c60202463ded00fb03127fccfe755a5fbc7449cd47bfc3f262d56248cc604e3205d0c46ddc060c80cb046e11b95330e9f3e19cfa70a14b03dc53c32590caf0c583e70fb9d861ebcf8e38302cf0c45c27708ce5c1e6cf702fb08e9 else 0x2955fb5469d4c05f90d3771e1d0a46adc0174bdc024db94b752e03d41940f66195117d7f04eea2dfc87d628a04134d0ba052b9d2762e8d0f5b94d0c3460d323470d4310192de74a11445d71874194c078025917f52b188e65307c024ac2d039a531154dd8b774cc11874394cb530940c)) else (if page < 19 then 0x7359ed37afd3e65f857de52397755269fed33d126d452c40106e203d812c612017a0667d8465274893145d7496e7b152da5d115506a91ec3814176b74b0cef4571bca02980597389ce15ddd5075dd206a01757782290077264dbff488dc1d52f9f3e7411d292e7dbe16a98a548145ac9 else (if page < 20 then 0x33483a7600cca051acc8e3e50cc9564ccf34884c8551cdd023259472323119f4bd0c8b335548131d1d305598c9e81120544db559281253184fa09c77fac3bd7dc22045201fec81715975e05d5b7c3de9a7cf5f8d7fa57e31fd51f5608973b48de0595ce921b7ba4d484245fea5209e57 else 0x2511103d5a93564d57356206171e8d5c797dd096ff1bfd7318d3b741ce535518d2b355038c7335c3f74209c57a1cd41356cc6d45f99623de877a45f1f628175e65100d1b24759cca734c39210160525545539194553a1ea90d321552fe3d74f560f943ea0e95ce310083a6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5d1a4dd3c6db5945f24dd3cc55539375bfa6f3d47845c9cdd73e1cdc7331cd54ccc0004df1cd1528903b59fc8935ab420a45c4fcb52794685ab932d073c9bc232dcca73397651e9910a00f55145a69e6845fdcdb540a3097e81ea47e30327511cd054665fb75491bee5c89b9f34ac001 else 0x93764dd9375f8b93764dd93764dd517e4dd9375f4593764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd9375e8d9375bb393764dd93764dd9375f3c93764dd937551393764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd6be24dd) else (if page < 3 then 0x93764dd93764dd6f3a4dd93764dd93764dd93752db93764dd46024dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd937518193764dd93764dd93764dd93764dd else (if page < 4 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd937546493764dd93764dd93764dd51624dd93764dd1e964dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd7ef24dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd))) else (if page < 7 then (if page < 6 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd) else (if page < 8 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd9375cfb93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else (if page < 9 then 0x50fe4dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd9375e7893764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd) else (if page < 13 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else (if page < 14 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd))) else (if page < 18 then (if page < 16 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else (if page < 17 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd)) else (if page < 19 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else (if page < 20 then 0x93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd else 0x24dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd93764dd)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x608104072021c102080e40638204101e80870408203f010e0810407e031fe03f01b80bff80fc07602ffe03f01d80dff01d80dc05ffc08203f017ff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f3b097cec25b3a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c803537097cdc25bfc0ee03f01bcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b7102080c40530406202d014f102080c405fc406202f014c101880bc053c406202f016c101880bc05b880bc05a0299784b65e1299784765e111fc05e02b013e202f015809f580ec05e02bd602f01680aef01680ac017d80bc05a02bfc06e02f013e701b80bc04f9c06e029013de029013801f701780a404f02061020808708104042011c2041010806708084032011c204101080770808403a0118202100e80470808403a0198202100e8066100e8064023840ba02100ee102c808403304062021008c20110078026680b403a00d,0xbff0bd00ba10b720b430b140ae60ab80a8a0a5d0a2f0a0109d309a5097709490933091d08b9085507f107db07c50797073306cf066b063d060f05e105b305850557052904fc04e604d004ba04a40477044a041c03ee03c1039403670339030b02de02b102820254022601f801ca019c016e0140011200e500b70089005b002e0000) else (0x5c42537108edc423371088ff037813c05ffc0e206f017f1036813405bc40da06b016f103681ac09bc40d2049014f903881a4053e40e2069024f9034819c053c40d2067014d8429b610a0d8425f61094d84233840b2051010ff02f815c09f840be05b027e102e813403b840ba05b026f90308164033e40c2059024f903081640af840b2057024f1030814409b840a204f008f1030814409fc40a204f024e1028813c093c40a204f026e1028813c09b4e06701b80bc050027812808d4e06701b80bc050027812801d9e05f028813f6813408a00dba04d02280376817409a045d605b027812ed813c09a04bae04f024811f140aa045002e281940aa045c5026811400b8a055026811714092045002e28154092045a084ee82137a084be8212da084a68211da084668008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c00400104078038018008304102041010e08104062021,0xb830b6d0b570b410b2b0afd0acf0aa10a730a450a1709e909bb098d095f09490933091d090708f108c3089508670839080b07dd07af07810753072506f706c9069b066d063f061105ad0549051a04ec04be049004620434040603d703a80379034a031b02ec02d602c002aa0294027e0268025201ee018a012600c2005e002f0000)) else (if page < 3 then (0xd905c8264113b209904a82276417209904bec826412e089d904c825c12b7e0b704f825f5c16e09f04beb82dc132097d704f826412f6e09f04c825ec412208d044d8824411e089d1048823c11b2208f0468226fc15e09f047e782bc13e08fcf057824411f9e09f048823ebc13e091047d882b412208dcd056827411b9a09d0488236b413a091046d882a4122089c90548264113920a9048822724132091044d48264122089810388184083020790308106040f2071030c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f2061bf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84a7d81ac0b603bfe07b02d80eff81ec0d603bbc85c6f2161bc8506f213bbc84def2129fe07702b80dff81dc0ce037f207702b80dff81e40ee037fe07903b815ff81e40ee067b88586e2141b884bee212d,0x9dc09ad097e094f092008f108c2089308640835080607d707a80779074a071b06ec06bd068e065f0630060105d205a305740545051604e704b80489045a042b03fc03cd039e036f0340032a031402fe02e802d202bc02a60290027a024c021e01f001da01c401ae01980182016c013e011000e200b4008600580042002c00160000) else (if page < 4 then (0x32418e0c5044ec832418e0c5d7067832418faa0cd0628117541920c5022c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820bc05c02c0140040808304162041808304172041c105c82c40830106082e41630106082fc083820bf0588106020c105f82c70417e0b9020c041820bf05ce082fc1720b1ff05f82dc13f7e0b7057827ffc17e0bb04fdf82ec15e09fbf05d82dc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfd02f81780bb05902a8075f60bf05d826fd81700b7059029812c036f605f02dc1640a604b00dbc41820b1048f882c4152091f106082c4153820b10548247c41620ad048e082c415a091b105682a4123e20c105882bf041620af048d882bc152091b105782b4123820b105782b70417e0b1057f782fc1620afed05882b411bd20b10548226fc13e097047df827c1360979f04d825c11fba09d04a82377413a09b046ee8274136095db05d827c137b60bb04e826f6c13e09d04ddd827c13a09b,0xcda0cab0c7c0c4d0c1e0bef0b980b420aeb0a940a640a340a0509d509a509760946091708e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705a10572051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1fe0fb07782fe020ff07782fff41ea0ed06ec041fa0f506efe83ec1da0dd8083f41f60dd8083f41f60f58083fc1fa0fbfd07d836c177fe0fd07d82effc1fa0fb06dff83e41ee0d7f10768344163e20ed07482c6020f107782c7c41de0e9058f883bc1da0b1ff077833c15fe20ef06782bffc1e20ef067c041fa0f1076fe83b419a0adfd07883b419bf20f10748326020e106c8347fc1be0cf04fef835c19e09fff06f836c13fbe0db067827f841be0db04fff83841be0dbfd06e833413bfa0e106e8277f41c20dd066fe83741b609dfd06e836c19bfa0e106e836f841b20c904cec835c192099d10678324123c20d106783274419e0cd048f0834419e0cdee06f034019e0ca063023b781a00cf065031811c04eee06f034019e0c6047013bbc19e08f027ef833c11e04fef06f833c09f9e0c7047813fbc19e0c7027e8833c11e04fef068833c09fbe0d1067813fb419a0c5046e8833418a08ded068833418b9a0cb06282376c19e0cd065f4832418a089d90648314113d20d90648317441920c5044ec83441920c5,0xc3d0c0e0bde0baf0b7f0b500b200af00ac00a910a620a330a0409d509a609760947091808e908ba088b085b082c07fd07ce079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f045003fa03a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0xa304f026003c018fe05181f8027e00a3038004f80146060009e6028c098013c005181000274609e00f004e8c13801c009e7028c12004e00866028c12004c00864028c1200480085d028c12003a00857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c00867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a77c0bfba05ddb02dec81675c0afaa055d1028e68137240937e03fbd01edc80e6c40635a02da3011d080866c0372e0179500ac880463c01f1a00d89004c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9078c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cff83dc1de0bf,0x8c008840855082607f707c80799076a073b06ff06c30687064b060f05d30597055b051f04d604c004aa0494047f046a04550440042b0416040103ec03d703c203ad03980383036e03590344032f031a030502f002db02c602b1029c02870272025d02480233021e020901f401df01af017f014f011f00ef00bf008f005f002f0000) else (0x6002d814604001b5d02d814603a01b7f02b814607e0177c02b81460780177802b81460700177002b81460600176602b814604c0176002b81460400175d02b814603a0175b02b81460360177f02b014607e0167c02b01460780167802b01460700167002b01460600166702b014604e0166602b014604c0166002b01460400165d02b014603a0165b02b01460360165702b014602e0167f02a014607e0147c02a01460780147002a01460600146702a014604e0146602a014604c0146402a01460480146002a01460400145d02a014603a0145b02a01460360145702a014602e0147f028c13c07e00f7c028c13c07800f5182780e601ee005182780c001ece051827809c01ecc051827809801ec0051827808001eba051827807401eb6051827806c01eae051827805c01eac051827805801ea8051827805001ef005182700e001ce005182700c001cce051827009c01ccc051827009801cc8051827009001cc0051827008001cba051827007401cb6051827006c01cae051827005c01cac051827005801ca8051827005001cfe05182600fc018f005182600e0018e005182600c0018ce051826009c018cc0518260098018c00518260080018ba0518260074018b6051826006c018ae051826005c018ac0518260058018a80518260050018,0xef30eb70e7b0e3f0e030dc70d8b0d4f0d130cd70c9b0c5f0c230be70bab0b6f0b330af70abb0a7f0a430a0709cb098f0953091708db089f0863082707eb07af07730744070806cc06900654061805dc05a00564052804ec04b00474043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 8 then (0x1a40ca045f605b00ddd02a8116c815408be80b403b0407a01d8203d016fa03b00efa03b016c101e80efc80e4033e4072029e4052019f204101cc101c8066080e4053e4072037e406e019e406e0298203901bf501efa015e402bc8097a80cfd019f6037019da029012f4032015ac03600bd803c0171c01e007fe05181f80e7fc0f005181f80e1e00a303981c3f81c00a303f0183801460730307803801460700307f033814607e0277803381460700277003381460600277f033014607e0267c03301460780267803301460700267003301460600267f030014607e0207c030014607802060028c0e6040f0060028c0e0040e0060028c0c0040cc060028c098040c8060028c090040f805d028c0f003af005d028c0e003ae005d028c0c003ace05d028c09c03acc05d028c09803ac005d028c08003af805b028c0f0036f005b028c0e0036e005b028c0c0036ce05b028c09c036cc05b028c098036c805b028c090036,0xb0d0aec0acb0aaa0a890a690a480a270a0709e709c609a50984096409430922090108e008c008a0087f086b085808450832081e080b07eb07cb07ac078c076d074c071d06e106b206760647060b05cf05930557051b04df04a30467042b03ef03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (if page < 9 then (0x1e20e106a034418a0a38003841bc0dc06a03141460a0048fe83841ae0cf064827c13bc20df06a028c13faa0c505e02e0147fa0f907af9828fac147ce0a3e5051fd836c137b60cb04dfd836c197be0db04dfd837c1b7ba0db04dfd83741b7be0dd06dfb835c12fae0c704bfb835c18fbe0d704bec835c12fee0d906bec835c18fbe0d906bea831412bea0d5062ee835418bb20d5062f903681ac0d40496d835f6c1abae0d5e406a03301900c50427e82f413bfa0bd056fe830417bfa0bd05dfc82e4153720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82e6e412b7a0b9b3051d5828e9c1474a0a39d04c82568c1274608ba3043d18217b81a40cfd40ca045,0x8cd0884081307bd078107450723070e06f906e406cf06ad068b066906470625060305e105bf059d057b05590537051504f304d104af048d046b0449042703eb03d603c103ac03630341031f02fd02db02b90297027502530231020f01ed01cb01a90160014b01360121010c00f700e200cd00b800960081006c0057004200210000) else (0x5fa2e882a0051978c6a0c002065e31a82e8075748b5209e00f5d02d3827803dc08dda0e00306da35783581a805602a6b0343833809d6a0afe09c00e5a82bf8260031c58dda0e403270236c83680b5bb0d860da02d6d835783500a9ac0d0e0cc026580049022810c084009002800c004eac74107801c3441974190048ed474107901cbab83c80e5c506701038a0ce06071409c040e2830009dc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698affb80c104e826813340038818408203e01e00a4041cc0d6064031c10df20f207083681b2092fd07903841ba0d60497f83c81be0d404f824bfc1e40df06a033c1250006082f81780b70500103f81e00ef075039819d40060020008203e0180082800bf058820008203801071419a0c9b801e40e206e03401840a0030b002000c205e02e0140041e40df06a033c13e092bf01fc0f4076037017807d7004001c40d806802800c3c018008a04302100e0040b802000e206e036013c09a030f8060828c0f0041f8074836418a0a8051ef835c1700b705180db5814609e04c025f7817c0a004f826812dac0b6051826012fe00ef051827c12208f,0xdc70d950d630d310cff0ccd0c9b0c4f0c1d0beb0bb90b870b550b230af10abf0a4c0a1a09e809b60991096e094b0928090508ed08d508bd08a5088d0875085d0845082d081507fd07e507cd07b50779071506d90690064705fe05b5055e051504be0467044403e00389034002e90292023c01d8019c0153010a00ce008500490000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xf006883381980c80487602f01600ad05502933015809c0468228109e00ed07503901980acd80608274132088fd07d03e41b80c18003f41f40ec06e76b08003e81ec0ee06f01faf008003c81c40ce05801bcb009a03c01800b4054024e282dc06f820be05c02c013e09d02067830416e0b0057828ff41c20de06e03401820a0afc0920450218109b00b8050026412c094b604800d8021fa0fa078837019a0c1bf45d1070833413a09902080f7fc1e40e106f83501254003f818408203c01c00c005e0208003f41f40f406683141790007f03d01c40dc06c03401780a003ee283e817c0bb05502578a0bb01df903841be0d404f824bd41b80a004e8233f41ea0cc0640314109900a804c022410c084f106782f815e0aa053027e740ba03d00f807602a00d7140ca04de046b1f107203501a20cf06282125c06e01f00dc06002f01500a7901a80cc06282a41220898003e01c20dc06a03401900a004c6702fc16e0afee05f02bc1540a604768033014009c04882381140880427f03801be0da06b033b701780a004e8268119dc0de067833418c08e0276482c01400910470232f01600ad0550290119720b005682a813a091c806082e411208604276b08083040f8078b802000e206e027813406002dce01e80b7c01d00c005c02b81580a905302900617004001c40dc06802680c37017809d04c8244119d58e2e0ea07301c40de02fdd86aff106082f81780b805001036017009f04e826412dd40da066032c115b40ba04f026c115fc0f807b83981adc80d4066032008802400a00300131b17e416c036c6c5f905700bafd174415802c,0x1278122f11e6119d1154111810dc109f10460fef0f980f750f1f0ed60e800e410df80dc90d800d1a0cd10c600c090b8c0b420b1f0ad60a9a0a510a0809b2095b0938092008ca08660810079f0770072706b7066e062505cf0586053d04f404ab046c040803e60369031202c902700258020201b9017d014101050096006400320000) else (0x5c010007103701a00a0030b802000e206e03601400611801c008003201600a00233c1920b0050026412208e8e017007802000e80500190007c83d81e80c905c5c028013a09904b0223701780a004e82681299c0ae048023c114086fe06002fc1740b60577803bc1d40e606702bbd81bc0d806b831812d0007083781b80d00504600b002000c8058011b80bc050027412808cfd06d82ec14609d01d7c03001720b60540262020fe07c03c01c00c0fe07783a81cc0ce0577f03c01de0ea07302ba000fd07a03b01b80bcce057027811e08a0437802c415c0ac0540243a01700a90530290111d00b00548298148088f006002c415c0ac0547803001620ae0560242000f907b03d01d00d88003e41ec0f407402e2000f907b03d01b00b8fa06f03701b60ca04d7e83e81e80ec06e02f2000fd07d03d01d80bc8003f41f40f406e02f3e01b20d606a03201317804001e40ec06802c7003741b40d40660273b81600af055029811d0007883b81d80e80687f03801be0da06b027a5806c01800b405400c8003841bc0dc06c0282000e106e03601a00a0e806c03401920c60446c028013209604a0223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910460222000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b08003e41e80e806c02e3601700a004c82501110007f83d81dc0de05f4001fe0fa077037817d0007f83e81ec0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec805402401120860427c03c01d20e60720323e01e00e9073039015150098048022410c084,0x129b124411ed1196114010e9109f1056100d0fc40f7b0f320ee90e9f0e550e0c0dc30d7a0d300ce70c9e0c540c0b0bc20b790b300ae70a9e0a540a0a09c00977092e08e4089a0851080707be0775072b06e20698064e060405bb0572052904e00497044e040403ba0370032602dd0293024901ff01b6016d012400db009200490000)) else (if page < 13 then (0x1c509d01e807c03c01d80dc0356c08003f81e80ec06e01f00e006e0320135e010007903b015408a0389b02d80ec03e01c00dc06400780030417c0b005001025804d01e00bc05a02a014cb809e03e01800bc054026a0030010004101d80dc0612801b80c005a0290130022f207602f01600ae04600b5c40f405e02e016c09401ab081e80bc05c02d8128035fc0f805f02e016e0a301b6c030414009904b0223e41c20de06e0340141fa0f907883601920958003c41dc0c90548246e915fc16c09c01b00738419a0bc04e82641197804001e40e606801c6c03241820a904e8267fc1fa0ee06f03041778209f04c82581280889600ec05e02d0148033fc1fa0f907402de000fd07d03b0173fa0f90740360183e40df06e835012fd80bc056828c119fc0f7073035816dfc0f807b839816df00f7073035816db40ba04e026c115fc0fb0750368175ac0b604f025c10dac0b604c025c10da809c04c0254109e20cf057828c123be09804b823e000fe07a037017808203e01e00e0060020d006403141820a004c025c12208e0466002000c205e02e014008203e0180082000f107703a01a00c005702a0120030c004001c40dc050024810407c03c014c001e20c105f02f013e099048d80100071030817809a02000ece817407f02d80f807603200eef03681460a004f827012c08ebc02000f207402b80e002f7804001e40ec07402c00e2fc08003f81e80ec06e02f5f810007f03d01d80dc03e9701b807c030017809801d6004001840bc0580280082c008003081780b80580284a00d003801800a404c0249401a007003001480900112801c00c00520260120022f008003c81d00d005801c5300d805c028013409400cbf02000fe076037017807d7e04001fc0f406e02f00fae008003881b80d80680285c010007103701b00d0030,0x14c9146513db1384132012d6127f122811d1117a112310cc1075101f0fd60f8d0f440efa0eae0e650e1b0dd20d890d400cf60cba0c7d0c410c050bc90b8d0b510b150ad90a9d0a610a2509e909ad097e08f4087707fa077c06ff069b063705d30570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 14 then (0xae054028c120041018fc03c016e0b0054828fe01c00ac05182040fe02cf807002b814608103f80bbf81f00e00518204083c00a304f0240082021f0074828c132091044f0028c13c09c0208087f41c20de06c0340141fc0f0070028c102041a304f02400c2041010ec02dc13e09d04cd182781380900208087f41e20e106c027412328038819407003001480233815c0a303f81c40dfd58e2e0a303f81c40dffc0f0060028c102061ae05602a0146071018fc03c01700b0054828eb81500a304801c40638d816c0ae01b00bac08270039604130018bf00ac0165f805400a357033809db081a8054cb80c002065c05d00eb1a02d806d8d015c02ebf40ac05400b0051c581c80e003201832f030017404001d75638b828c0fe06f017fe833415a0a3048ff03c017c0b0057828ec0028c120010f8070036c1b2098aa808a0430213a01700a9051824781828ffc1fa0f906e02efd01780b70518274133fa0db05f02ec14609fe106d03641920a3fd07d03e01e80f107003701800bbe046af06b81680a95c0ac0518240082031f806402e01520a30445f805c028c11007903881a7c01500a304f01e40d201efe07e83e81f00f407003701800bce806ed051de00f207603a01c40b0037e0051827812002100ed182781200610108077e01500a301c80dff81f00f70730367d01820a304e82663803c01000740340190066b006702b809c02ebf02000fe07602f013c06e02f,0x1074102b0fe20f8c0f360eed0ea40e5b0e120dc90d800d370cfb0cb20c690c120bc90b7d0b340aeb0aa20a590a1a09f509d009ab09860961093c091708f208cd08a80869082a07eb079f0763071a06e806ac067a063e062605ea05a10558051c04ac046d042403db0382032c02bc0297024001f701ae0172013600fa00a300640000) else (0x2000c105f02e016009d048e002000e206e036013c09a04101f00c00418008003881b809e04d02080e006002d01075638b83a81cc071037813f701980bc056028013a0940480213701780a004e8264119f20de06b833c1920b704b6c02e013a0990488222e008003881b80ce06102480c37017809d04d02501232e03881ac07c03b01800bc04d2e03881b807c03701780a401d0007103701b00d003701780a4049c08d0e0ce03f817c0a97e8ba212805602a006e03001300231b174415c0a801b809f1a02b815803b015ef02f817609f04e826412d9a0bc05802b41540a4e046af03f81840be054fa06f03701b60ca05d827f58197438a04c0246ae0e281300911c030813407802000e80500190006102f014009a03c010007402800ce046af009f0235781ce800c003f81040780380180083c419e0c1057828c13f5c0a3027804401ffc0a303881bc09fabc1fc0a303881bc0c9d58e2e580097028c0fe04f01f00c005e0290090038009c08d5e07f02f815009f980c8054028c051980c8051827803dc08d5e06102f815009ff20da06a028c13e09d04cdf02e014609f04e00d8038018f106482a4146099a304801940215c0a303881bc09f4609e032807a8c13c04c024007bab1c5c146071037813fa083f814607eeac6ed2c004b815c0a303881b807603701800bc02400eff05d828c13e09da80518130090028b000a3027804802200f0025182701300900208087fc19e0af051827fd817c0b805b828fd01780b80518270131c4051fc03c01c00a304f020403df00f0070028c102041f8078028c102061020f802b01500a302080c7811abc0f206102d0167801760a304d8260082021e00518278130041010f0028c1300900208087a083e0146078,0x13e2138b13011277121e11ae1165110f10c6106210190fb50f510ee10e950e220dd60d970d410cf80cac0c560c170be50b810b040adf0aba0a560a0d09d10995094908950849080d07d10785072f06cc06900661062505f605ba056e053c0488044c041003b7036e033202f602ad0297024101f801af0166011a00c4007b00320000)))) else (if page < 18 then (if page < 16 then (0x5d22aa83c01380920380072aa83c81e00e004901c00c18d8aaa0f005702480e002e9401a006e03001780a40492802480dc06002f01480938a13603b010407603700b6362aa833016c09202600daf008003f81e40e805801bde00f207403881840920389601b008202f0168090019fa0cd0500274134091aaa0fe05602480fc02caaa0c804f024809001eaaa0c0057024808002ebf45a707802a00e0028f907883b81c20c90587803001580a805180c6b81580a80518104063fe0b7051827c132036e0060028c138021008e4831418209d04c825a5003701780b4052008f906482a414c0a40444700b804100e8068033d041e00c003801032416e09f04e82672f03001200400085d204c0240030010b4e0c804f012003d55413c09800f0062e9027813801e00e5d204e0260038018aaa0fe05701f805d5541980c00260102aa833015c04c01755507f02a00fc028a304801c40a204ff906a82f0146099b0054828c132091ba00ae04800b8021aa0c105e028c0f1980c8060028c081fa0d504e82681235c0a302a80bb5415c0a30177083501a20cf051f083501a20a3048cb815c072037019007c03701800bc05a0120070012e20d0056028012208e03601a007803801800b4053b408003f81d80bc05c02d813c09a03e01d806b0010007f03b01b80bc04101f00f0070030c004001b808203e01e00e006002f015003ad810007f03b01b80bc03e01c00dc064016c004001c40dc06c028010407c03c01c00c2000e206e034013407c030017809801d0007f038819c0bc05001f00c005e00e8003f8170082037018008003a01a00a5e025008003c81d80d00300148022000fe07103581780a003e01800af5019e0c105f027c12c092048df80fe07903881b80bc03e01bee03600ec06e02f01680a76c17c0bc05d82c815403a9401c409203801800b4052019,0x151f14c6146d141413bd1366130f12b6125f120811b11168111c10d0108410380fef0fa60f5d0f140ecb0e820e380def0da50d660d2a0ceb0cac0c6d0c2e0bef0bb00b710b320af30ab40a780a3c0a0009c109850949090d08de08af08730837079206ed065605cc054204b8042e03b1033402b7024601d60173010f00ba00640000) else (if page < 17 then (0x32f02e816c0ae02080ffc41d80e8068033c1600af9b02d80fe07901f00ec07003701372035019e0cc06483141600a9050024411dfc0fb0778368175fc0ec07103701b00c205002780f8061ac0cba1c5030814409fac0cba1c502ac001fa0ec07203701980c506082ec1600ac052024411a06df506c0324140099048ee01f00f006e02f01680a805200c8003f41c20de0648304124091a002000c204101f00e006001dc004001a008203e01d80dc05e02900471507f03c019c0ae037819005ff00e006c8320131978ba20ba05b02b815806801c00c005e02900765e2e882e815808002080bc0520200067f83f41820be05c02c01419701740ae05600af2014609f048823c098041fd07d83e41e00e006a03201820a8051827fe41e20c105f02f01700a0048fc03341820bc051828013a099048e082dc14609f04cdfa2e884b81c80d406603141820a404881b807c02f015003a7c12208f032e7028c09c04c0246b032e87141ab9e0be05802bc14700071037014009a04101f00e006002d0104001820be05c02b413e091eac6ed0b8028c100071036018409e0450186c832418a0b0050024411d2c03600f006002d0148032fe08003881b80c205e0268114060020b802000e206502801140617004001c40dc06502280c31a02d815c04101fe3405b02b8150027e8213607903c016c0ae03800f8070037014c001820be05c02bc13a091d906b82f814009f04763605b02b80fe04101fd0416c07f038819c07c03801b80c0053c507c83c81a80be05e02ec16e0ae056027c12408a01d702357858010006102f014009a02000cd0410007103701840bc04d02280c00410007103701b00a003c01800b404800cae03400ec07003701800bc05a0290075702a00fe07903880f806e02f014803bc81a80cf05f02bc14009f04d024ae20b604001e40ec05801f00dc02d8007903881b80a004101f00f00532903580f807803001780b404c024dc03e01d80c005e02d01200380190004101d80e005e02d0120080019e40db067830417c09f04e823bc81a80cf05f028013e09a0477c02000f207603280c00520269b02d808203b01b809802d7004001c40ce05001780a6aa83c81e009e04901c003d748aaa0f004c02480e0018,0x1976192a18d4186317d9179d172116d516a315e4159b152c14c8146413e71381134512ab122b11d51196114010b610530fe30fa70ee60eb70e7b0e490e0d0d830d2c0c9f0c490bf20b740b1d0ac60a870a4809bb0964091b08cf0851079f071f06a1062405a7052a04ba044903d9036802f90289022601c30160010900b200590000) else (0x5702a014609c02080c40390007083701a80d0051828013ffc0ce06602e816c0ae05602a014606802600e0061fc0ba05b028c08203fcba0db051815b8014609c0480104043f00e006a03201820a8051828013e09904a0243fc1e20d4067830414609f048e5c0a082e815c0ac05181e80dc04101f00f0061fe0f106a033c1820b0051828012208ef106a03441460918003c41dc0d406802c01460a0048823ae883c41600a302080e70416e0ae051827808203fba057028c13c04101fdb02b81580a3040010407803001600a404000eb0012e096028c0dc04f01f00f006002f01680a80480129703e014607802780f806002f014e5d2c0030014608002080f807003001780b402597414606f02780bffc1ae0be05b828c13ffc0ae054028c08203f0147802b014609e02080c403de00ac051826008203100c6af06082c015e0a303881bc0c9f00f006082bc1520a3b500a304c0240082021fe07803781460a004701c008203f00f634051827c13207f02080ffe01e00c1054828c12397414606a0337002b014609802080b0043abc1bc0d0067833414608e02d015009dc00a80518260082028010db028c13809002080d80434609e04c0240082021e005d028c13004101d00878014609c04c01040430007b03881b80d605001f00c005e00ec680be051827c132036f907402a4146091b8038014608003881b80d804f01800bf8014607f02f813e000f9070835019e0a30500183a004b814604f01f00c005e029009580051813c05e0120078012c004b814606e02780f806002f0150048009d0014606f02780bfc01820ae05181c008203fd5e0a303501980c9dac1d80dc06081f00f18d016c0ae05402000fe07902f013c02d0006102f014009a02d00e8067700f807603001780b405200e0064d816c07601f00ec0700370134001fc0f207603a01b80d005e01f00de000c105e02a41400910206b032e87140cbfa0f105e02b41540a4048eb032e871400bc20de06e036019e09f048e362fc82d815c04101fef02e816c0ae02080ff041740b6057010407e03b,0x178f173916d5163115e815b6156d14d6147313d9135c132012a21256120011b71120106c0ffb0f610f220ed90e830e2d0dd70d710d280cdc0c5f0c060bbd0b8b0b350ab50a5f0a0909c0096a092108a40858081c079e076206fe068b063205a50566051004d10485040503a2033302cf025201fb01c90173014100eb009f00560000))) else (if page < 19 then (0xe106a033c14609d04c8247841b80bc04e8268133fc0f806c82f816e0a304f0263fc17c0bc05d828c075bb038a05a02b7c028c0f005a02b65d0bf028c10007f03c817809e03ecba0a303f81bc09f9742fc0a304001fc0f206e02f00fa000e106f03641920a305065d0b003e0146080030817809e020e106082fc1740ae051827813209102080daf01500a3048810406202fcba5d109703041700a303700f8076030017803ad404401820ba0518278132050018004401c008c105c02b41520a3f106082b4147d58e825f805180c405e011d5e580097028c0dc06401f00ec06002f0090038009f80a3c105f02ec14609e04e65d2c005c414607902780f806002f014804bfc19e0af054828c123fe0c0051827c13a04001f80dff81c00a302f813f8014609e04e0084033fc0f806b030416e0a304c7f830417c0b70518278130036f005182400a204f8003fc1820bc05b8280081a00c104882381180888003fc1f20f407803801a80c805c02a0146098ff06783041600af051dc015c0a8051824010007103701b009ffe0cf06082bc146091b002000c205c02c013c041800a304c810007e03b017e403041700a304e824411b2e05702b0146098038819009e03e01b80bc030004ae03f81c80dc06402480dc05e02d014804801c004f1054828c132091c1054828c132091f0057028c0de04ffe05182440de040ae05181fc0de04fe280a3ae04001c80e206e032014009a03e01b80bc05a01200700138a83f81e00a3037813f0414609f04c01bc080018ae051824009e02f009003c0096004001840bc05c02800674019a0b004f827412208ec680ae0540104063bc0dd06d835019e0a3050027c13008efe05d02b814604101ffd02f01760a304d77034019e0c905802b41460a004f8247e41e20a90518246d815c0ac054028c13c09804801b809e03e00f7883301820b10518237c41a00c10500244118088ac054028c1380410188073fc1e20c1057828f5c1920b8050027c132088,0x1698164215f91596154d151b14df146c142d13ba136312f012661210117610dc10a0107110180f710f5c0f130e860e3d0dda0d9e0d550cff0c9c0c600c090bc00b280adf0a610a1809c1096b0915087007cc07900754071806dc06a0068805ca057e052804c5046e041803d9035c031302d7025a021e0187013e00e8009200560000) else (if page < 20 then (0x65d07c028c0fe07903701840bc04f01f0083e01740b605702b01500a304c01a003000ee0064028c1300790308166fc05001820a805182440e206102080f8060020e0060828c12206002080f7801820a304882000e206c034018009a04101f00f007003001064830414609c03881a4082029f007003301820ac054028c0c004101f00f0041e00e006082b01500a304081072e85801e20c9060828c10006102f013c0417e01580a802080c6800f005702a014606102080f807802e0107f830414609102080f7fc1f20c9060828c13c091a083f81980c105d02a0146080030817808203e01d00c0041820ba051824408203da083f81e00cc05182000dc06102f00f807603701800835785041fc0f005182000dc05e01f00ec06e030cba13a09b02e816c0a303780f807803b01c00df241820ba05b028c122080030817808203e01b00c0041fe0c906082dc14609e04882000c205e02080832e85f82000c9060828c10007f037017808203e80030817809a04502080f806002d0148083901a80cc06283041520a605202475798d01fc0c105182440e206f02401075799741fc0c9060828c0e206102f010407c0300106483041600a9051c001fc0f907882f01740b805b028ed81500a302080e6000f007002f01700ac054028c1020418003e81e80f005e02b0147bb42f00f5070030414606102b810406ffe0c105d828c0753a05b02b81580a303d00f807803b00d65d07083781a00c10518283f81e00b605702a014609c03c80f803800e8003841be0bc05d028c14009e04eff03ec1d40df05d65d0bf028c0fe07902f013c08203e8003841bc0d0064828c1410007c03c41dc0d40678320147bb41f00e0051820408300070833c1460a0027ff83781a00cf065031815e0918003fc1f20da06a028c133f20f606f035c19e0c904b5f02f01760a304d4001fa0f4078833417809df907083001460a0cba0d6051815af014609802080c405801c00c7803301500a304e01840ba041018f8033014609c03801840bbe00cc05181840a204fff07803001500a304880c7f81f20f106682f01740a3f0064028c0c2051027f802b014609902080c7d01700a304e8267e41c00a304f0104043d58e2e0c005182000e204d02080f807002dff07083001460a0ba20d9060028c10007f03c81d80e205e02080fb5c1700b70518280132094,0x1ab71a2a19a0194a18b0185a178f172c1695163215a5156614db1492143c137d1334128211e8114e109d10060f6c0ee20e720df20d4b0d0f0c9e0c620be40b8d0b0d0ad10a5309fa097008ff08c3085007f90795074906ff069c064505ef05b3055c052004ee048b041b03c5037c032602d00287023e020201b9012c00f000560000) else (0x7563a09c08d606af32f07142020fe07e83d81c20de06d03641ae0d006683201800a3050026012c08003c808403c012f6078030015c0a304b024010007f03881b80bc0400076803341900a3050027c13a0980488107841b00a304c0087841a20ce0518244043c20da051826412c021e106f833c147b00c8051828013e09d04c8258121ab8146021fd06d82f014009f04e8253c41de0c005f82e816c0a304f82473c1920a305002701320910476e836c1a80cf05182801320910477e83d41c00d606a028013209604a0247801b60a304f8240082021c105f02bc14609f048f5638b82d814608003f81e40ec06e01f00ec06e030014809bfc1fa0c105c028013e040ba00db0518184082021ba00db06082bc146061010dd008804041ae0c105181840a0030010804401df00d4060828c14009d04c82581230007f83781b40c1058828c13e09b04c825812208ff1057828c13e091e281e80bc05c02d812807c03c01d80dc0350007f03681ae0b8051828013e09d04c825a000fe07a03801b40a304d826012a041010dd008003801b60c105b828c0434601feac71705181bc09e02ffe078038014608103cdc010007903881b80a0030014f0028c1380980300057f815c0a3037813c05f0007a03c01c00d406602f01580a304e4001fe0f8078835019e0c8051fc8304146094cba0a303f81e40e205e02780f806002f0075c01800a305001e40e204001865d0b8028c10007903881b80a0030fd066828013a094048ff83e01bc0d706483001460a004f0274132091cba580097028c0dc04f01f00c005e029009003b2e828c10007f03881b80bc05001f00c005e00e8083f81820b7058828ffc1fa0c105b8280081f20c1058028c122040cba58005181e40e206e030813c07c03001780b4052012e1060828c122040b603f81e40e206e02f00f8070037019005bfc1820ae05180e805d7005e02c014609804001c40dc05002780c0052018cba17e05182000fe071037017807c03b01be5d0b8028c100071037014009e03001680a72e84bc14607101d80dc06002d014dd02b01500a303d01b807c03701800bc05000ee0056028c0f2071037013c07c03701800bc05200ef807002a014609803881b809e03e01b80bc03000e8003e41e00da060828c132091e005b02a014607f03d01c40dc06102f013c07c030017803bf81f00f0054028c13003e01b80bc03000e,0x1b1f19a818f7187a183e17f517ac177d170d16e81692162215bf154f14d2147c14331372131c12d0127711dd116d10c8108c10010f760eeb0e850e700e240ddb0d770d2e0ce50c670c030bd40b470ae30a700a27099008f6085c081207c9078006cc0690060605bd0518048b03fe038b02f4025001ac0148008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1341 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9489 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000200000000000000040000000000000000000180000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000026040000246812101000000090140000102000000000000000000000240040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9490 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9490 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9490 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9490 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9490 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9490 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9490 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9490 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9490 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9490 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9490 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9490 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9490 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9490 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9490 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9490 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9490 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9490 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9490 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9490 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 61, refAt (1280+i.val)<9490 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1341) : refAt i<9490 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9490, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1341) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9490, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1341
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7010060c1424018307250060c137c018309210060c030402ef094700bbc0ad402ef023500bbc05e402ef017b00bbc10ec02ef069b00bbc05dc056f04f7015bc18ec056f06e7015bc1f1c056f032d015bc156c056f0717015bc0abc0c5101778115805de049e01778202805de08da0177821f805de0e260177816d805de047a01778151805de12b20177811b805de048a01778536805de0cc6017782b2805de130a01778534805de0a2601778349805de0e0201778392805de08e601778355805de0e960177826c805de0bce01778147805de09be01778060805de056a0177811a805de087601778105805de02f6017780bc805de0d36017780bb80ade09a202b784a380ade124a02b7849080ade05ae02b7814f80ade057602b7820a80ade081e02b780b680ade070202b7845d80ade021a02b7803580ade090e02b7820f80ade055a02b7821b80ade131a02b68243c2564090f07130243c0b2c090f02730243c1a44090f07570243c045c090f047f0243c1fd4090f081501a440e06046e0381821c80e060306097c815ac1104056b02a3015ac2564056b0713015ac120c056b08b9015ac1c6c056b056b015ac05d4056b0439015ac299c056b04190333403060e2600c184ac80306046e00c18536803060aca00c1826880306124a00c184c2803060bce00c1814780306124200c1823780306088200c18331803060a1200c1816b80306087e00c1816d80306081200c1820280306056a00c180ae8030601820381824180e060b76038180ba80e06093a0381810380e060b12038180c1814c20183043f0060c1104018309590060c08dc01830a6d0060c1594018306630060c179c018302d70060c11bc018309850060c1424018307130060c1344018309250060c0a3c018309210060c0ad40183015d0060c0f94018302db0060c11b4018304070060c1014018302350060c05e40183017b0060c25fc0183016d0060c12bc0183043b0060c1a6c018305a30060c082c018306b70060c1c2c018305cd0060c08a4018301990060c1a94018308f90060c11fc018300890060c0adc0183012f0060c0304070300b501c0c1e1c0701047f81fa811fe07da031e815bc0f94056f0089015bc2054056f0105015bc0d34056f00e902ff40ad60e2602b5826880ad6148202b5835580ad60a7e02b5826680ad6099202b5826280ad6098202b5825e80ad6081202b5820380ad6080a02b5820580ad60ac602b5825a80ad60c7602b5824380ad6084a02b5838b80ad6046a02b580bc80ad612fe02b5815780ad60f8e02b5834d80ad60f8602b5806080ad6065a02b581fa818a2049f02450127c08f4049f09590127c08ac049f02370127c1104049f043f0127c0a8c049f07130127c11bc049f04070127c1354049f04350127c0a4c049f05650127c23f4049f04630127c090c049f04650127c18ec049f04870127c15d4049f06890127c12cc049f09110127c15ac049f04250127c1c5c049f06e70127c14d412d10245814f80916047a0245815d8091612b20245811580916046e0245822080916087e024583558091614d2024583a58091608e602458289809160d260245826d8091609b2024581518091605a6024583898091605b60245816c80916056a02458127809160f4a0245823f809160f46024581008091609aa0245826f809160afe0245821a809160106024580408091600f20245810880916041e024582b9809161136024582eb8091605a20245813580916059e02458165809160a9602458392809160b76024583738091602da0245845d80916021a024583f880916102e0245809b80916106e024583a081862047b0959011ec08ac047b0237011ec10fc047b02a3011ec1c4c047b0a73011ec08bc047b04d5011ec135c047b0293011ec16b4047b05ab011ec0914047b0465011ec1e8c047b04b30373408be12b2022f8536808be0f4a06ee8115c0a8c045709590115c1c4c0457023d0115c12b4045705370115c0adc045704d70115c134c04570a6d0115c26ac045706ef0115c0a4c0457022b0117c08bc0f590537811e814de095a05378151814de12b205378239814de08160537829b8221e0886088783d18221e08aa06ee829bc0a8c0a6f0959029bc1c4c0a6f02db029bc111c0a6f03cd029bc13540a6f0a71029bc0a4c0b5503cd838980f3605b603cd816c80f3603f203cd852080f3603ee03cd839c80f36088e03cd85368221a056f023d015bc12b4056f0a73015bc0a7c056f0473015bc1aac056f0a69015bc1d2c056f04d9015bc144c056f0693015bc0a8c056f0a41015bc2564056f0925015bc14fc056f0713015bc14dc056f04d1015bc1354056f0985015bc267c056f0a6d015bc26ac056f0725015bc1c04056f06ef015bc0b5c056f028f015bc0f94056f07a5015bc08ac056f022f015bc137c056f0921015bc0adc079b084701e6c1ce4079b073d01e6c130c079b016d01e6c231c079b04bf01e6c1b0c079b078701e6c12ec079b0a1701e6c04bc079b04b901e6c0f3414df04b70537c022414df00050359414de047a05378256814de14e605378151814de12b205378389814de05b605378239814de08160537821a814de052605378215814de08ee05378221814de02de0537822a814de0dce0537811f816b2095b07130256c0b6c095b04730256c102c095b04450256c114c0885023d8151808f612b2023d8389808f605b6023d8236808f6080a023d8537808f614e6023d8222808f60d46023d821d808f6047a04ad8256814de049e053783d2814de0f4605378108814de041e0537826a814de09ae0537838d814de0a960537821a8175a095b09590256c1014095b046d0256c1c4c095b02db0256c29bc095b0a730256c1114095b06a30256c10ec095b023d0256c11cc095b040b0256c110c095b044d0256c1144095b0a690256c144c095b06930256c12b40a6f0701029bc1aac0a6f074b029bc13640a6f074d029bc0a8c0a6f0a41029bc14fc0a6f04cd029bc13240a6f0537053cc159414f302d7053cc0a1c14f1) (ReplayFast.packedGroup 3 0xa670005c0c840017000b00bbc1f2c02ef015d0298402a60d5600a9829f802a6099a00a98264802a609fa00a9825f802a60e2600a98269802a6053e00a9815d802a6046a00a980bc802a602f600a981cc802a60d3200a98054805de0cda05b88060c08f4018309590060c08ac018302370060c11040183043f0060c11cc018306ab0060c29a40183074b0060c1364018305130060c1a4c018302a30060c2904018309250060c14fc018304cd0060c1324018304c50060c1304018304090060c101c018304050060c102c018305630060c12d4018307130060c0b6c0183046f0060c11b4018302450060c093c01830a6d0060c1594018305e70060c198c018304d10060c2614018302d70060c0a3c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4050005c0304001704d70005c134c00170a6d0005c1e94001709ab0005c1594001706630005c0b5c001702870005c0a3c001706c70005c1f3c001703a50005c0cdc001707010005c21c4001708f70005c1cf40017010b0005c02a4001704830005c16ec0017030b0005c15ac001701750005c1274001702070005c199c001704170005c10640017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22b0005c08dc001704410005c10fc00170a690005c144c001706930005c0a8c00170a410005c1aac0017053f0005c1334001704c90005c1c4c001702db0005c10240017) (ReplayFast.packedGroup 0 0x17023d0005c25640017))))))
def a0 : List (Nat × Nat) := [(5,0x70828c12e021), (277,0x708368146021), (279,0x1c20d806a033c1460a0), (286,0x708360146021), (448,0x1fa0e106d827c13a099), (486,0x1c20d806a833c146091), (575,0xba051827008203d), (598,0x6d0364146097)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11852580046036600118475800460a02001182ed800460a06001182cd8004611d2001180148004604a60011814c82132001706ab0005c14fc001707130005c29a4001705130005c0014001704f50005c21cc0017074b0005c11cc001706930005c136c001704d90005c2564001702d30005c0b640017083f0005c28ac001702c5044d400160546000584ac800160e260005816d8001608da0005820480016080e000582028001604560005821f80016046e0005811e800160016000580028004605260011800680046002200a5823c8029611fa00a584b68029608fa00a5821d80296041e00a582b98029608d600a582c580296090a00a580b1817ba002302a30008c08ac0023043f0008c2564002302370008c00140023000d0008c02a40023007f0008c01e4002300830008c0a4c002304350008c08f4002302bb0008c29a4002305130008c1a4c00230a410008c1024002304070008c10140023040b0008c158c002304b50008c13dc002304bb0008c12fc002304c30008c23dc0023033b0008c0044014b02c10052c118c014b02430052c15d4014b05bd0052c1c94014b07010052c0b2c014b09730052c042c014b0137030e4004612b2001180028004605260011821a8004601520011811e8004604560011811b80046087e00118151800460e260011816d8004608da00118202800460aca001184b68004608fa0011821d80046117200118373800460422065a8006c2564001b0a6d0006c1e940ac9000580548001600160005811e80016045600058239800160d5600058534800160e960005826c800160a2600058349800160546000585208001612b20005820480016080e00058202800160816000582b180016096a0005829f800160e260005823780016082a000582088001609a20005826a80016130a000584cf80016135600058392800160d12000583808001605ae000581478001609be000580028003609ee000d825d80036097e000d82618003610e2000d847b800360e7a000d8085800361306000d81578003600d6000d80da80cca000b07130002c1344000b09250002c0a8c000b09850002c2564000b04d50002c26ac000b028f0002c2484000b0a690002c144c000b06930002c11cc000b06ab0002c1d2c000b04d90002c137c000b02d70002c267c000b07010002c1c94000b00a90002c08f4000b022b0002c14fc000b04cd0002c1324000b04c50002c0014001b02990006c0574001b01610006c251c001b000d0008c02940023010b0008c0044014f04b90053c12ec014f09830053c01b40a0500118054800460456001184ac8004608120011820380046080a00118205800460ac60011825b8004611960011835980046070200118008813ba014b04410052c10fc014b06ab0052c1d34014b07130052c0b6c014b02d90052c133c014b08f70052c13cc014b04c30052c029c014b00a5005ac1ea4016b04bf005ac011c016b006d005ac1e44016b04bb005ac2274016b04b9005ac22cc016b078b005ac12dc016b0605005ac04a41145000d83898003609aa000d80028003602ba000d8534800360a26000d8349800360546000d84c2800360e4a000d8268800360152000d811e800360456000d84ac8003605b6000d816c800360d56000d806b800360e7a000d847b80036013a000d826180036097e000d825d800360972000d825b800361196000d835980036046a000d81c080036002203228002c1c4c000b04d10002c2494000b02a30002c2614000b09590002c1354000b09ab0002c0a3c000b09210002c29a4000b05130002c1a4c000b04730002c1aac000b074b0002c1364000b04df0002c02a4000b099f0002c1c04000b03e50002c0b5c000b023d0002c11bc000b06890002c1c94000b0a6d0002c002c000b022b0002c0b6c000b02d90002c1024000b04070002c1014000b040b0002c158c000b058b0002c1634000b01830002c061c000b02af0002c11fc000b00c10002c0014001b00d70006c02d4001b073d0006c23dc001b08150006c0284001b009d0006c19ec001b04c30006c1c7c001b011b0006c12fc001b00890006c12ec001b02a90006c12e4001b06d90006c13bc001b042f0006c003409d900c181578030607ca00c183898030609a200c1822080306087e00c18355803060e9a00c1816d8030605b200c1826780306082a00c1820880306021a00c1808580306021200c1847b8030609e600c18261803060d8a00c1805380306014a00c1825f803060d8600c1844e80306097600c180db80306084600c180eb80306097200c1836080306122e00c1825b80306114a00c1801781e62000b07130002c1344000b09250002c0a8c000b09850002c2564000b04d50002c26ac000b028f0002c2484000b0a690002c144c000b06930002c11cc000b06ab0002c1d2c000b04d90002c137c000b00a90002c267c000b07010002c0f94000b02d70002c1c94000b022b0002c10fc000b07a50002c08f4000b02bb0002c0b6c000b04090002c101c000b04050002c102c000b05630002c260c000b079b0002c181c000b04b90002c0aa4000b00050060c012c018301370060c12dc018304ef0060c1acc018305b90060c00340183083d0060c168c018300e90060c13b40183014901a6402a6001600a9811e802a6057600a984ac802a6045600a9811b802a6088200a9821f802a614d200a98289802a60d2600a98151802a6148200a98492802a60e2600a9816d802a60d5600a9829f802a608de00a98208802a6081e00a9826b802a609a600a98536802a60f4a00a984d5802a60aca00a98331802a605ae00a98143802a6051e00a98363802a60f9e00a981d2802a6066e00a98380802a60a1200a98490802a610e200a9847b802a60e7a00a98085802a6015200c182c680306055e00c1830380306026a00c1809b80306145a00c182dc80306055200c181618030601d600c1807480306069600c181cc80306040e05ce8054c2904015303370054c1c4c015304d70054c0a640153015d0054c058414ed) (ReplayFast.packedGroup 3 0x7010052c1074014b0a670052c22d4014b084f0052c297c014b031d0052c0a7c014b010f0052c2704014b01370052c045c014b09730052c1fd4014b07250052c26fc09f500118355800460a7e00118534800460a26001180028004609ea001183898004609ae0011852a8004609760011825f800460986001182638004609e200118438800460e6e0011852e8004600f20011804080046003a0011821f8004608e6001183a58004609b200118349800460546001184ac80046099a0011826480046098a001182608004605b6001182388004608de0011823680046081e001181688004604de001181358004609f6001183928004612e2001183028004602520011809a8004600160011826f8004612be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4410008c10fc002309590008c10d4002306ab0008c29a4002305130008c0014002304f50008c1a4c002302a30008c14fc002304cd0008c1324002307130008c135c002300150008c007400230a550008c01e400230a5d0008c12ec002304bf0008c130c002304c70008c21c4002308f70008c13c4002307370008c0044014b05750052c16f4014b) (ReplayFast.packedGroup 0 0x23))))
def a1 : List (Nat × Nat) := [(2,0x384146021), (5,0x19742e00dc060828c100071037013c060021), (6,0x3841b80d406783041460a0), (8,0x8003701b60ce060828c13e021)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16382028058e0b02016380b1805de09be017782e9805de107e0177812a805de09c601778055805de01a2066a80b1c26bc02c7026700b1c09940b51010f84ac8043e0812010f82038043e04da010f831f8043e0b12010f82428043e0446010f831c8043e08b60592806bc256401af0435006bc1aac01af0a69006bc144c01af0005006bc13d401af02a3006bc1c4c01af00b5006bc035c021f01cf0087c03a4021f02d10087c043c02c7068700b1c175c02c702c500b1c058c02ef041900bbc10a402ef042100bbc178c02ef05f100bbc0a5c02ef00c100bbc0a8402ef067700bbc006402ef008100bbc01e402ef007b00bbc1c0c02ef08b700bbc22f402ef030700bbc054c02ef067f00bbc0c0c02ef005f041d4058e039e016380028058e0546016384ac8058e0e260163816d8058e08e2016382368058e14ae0163842d8058e0e06016384208058e0366016382bc8058e093a01638107829d2021f02a30087c035c021f01cf0087c03a4021f02d10087c02d4021f09590087c10d4021f06ab0087c29a4021f05130087c0014021f04f50087c11cc021f074b0087c1364021f06930087c1c4c021f02db0087c102c021f041b0087c1074021f02cb0087c1124021f04750087c152c021f0a570087c216c021f05f10087c110c021f07010087c006c021f00790087c01ec021f007f0087c0a84021f08d70087c043c02c7049d00b1c28a402c702eb00b1c1c0c02c7055f00b1c0ba402c708f300b1c19fc02c701af00b1c046402c707ef026f4043e016a010f83898043e05b6010f82368043e080a010f821d8043e021e016380b781f5a021f007b0087c01e4021f06ab0087c29a4021f05130087c0014021f04f50087c0064021f02970087c1c4c021f02db0087c11b4021f04110087c103c021f07030087c22dc021f03070087c054c021f09d10087c20b4021f067f0087c0c0c021f08bd0087c0c14021f005f0328403a612b200e9821a803a60b7a00e982b9803a6083600e982a5803a60182085a806bc02d401af0959006bc10d401af06ab006bc29a401af0513006bc001401af04f5006bc11cc01af074b006bc136401af0693006bc0a8c01af0713006bc0b6c01af0471006bc11b401af040b006bc101401af0725006bc18f401af0575006bc16f401af0573006bc1c0401af041b006bc107401af0449006bc152c01af0213006bc04e401af05f1006bc110c01af043b006bc030401af01ef006bc07d401af09cb006bc006401af0081006bc01e401af01c7006bc072c01af0191006bc291c01af08b7006bc0c3401af08bd006bc0c1c01af0305006bc150401af010d006bc007c01af04eb006bc1ae414b100c183898030605b600c181098030608e200c1823680306032e00c18484815e2016b0959005ac10d4016b01c1005ac0604134500a5800280296054600a584ac8029608e600a5820380296088200a5800880296014a00b5805a8030605a200c181378030608d600c180608035e14ba00d780538035e02ba00d782598035e0b1600d784068035e038e06388060c2564018304350060c0a8c018307130060c0b6c018304710060c11b4018300c1006bc299c01af052d006bc106401af041d006bc07bc01af05d7006bc065c01af0213006bc24240af100c18002803060e2600c1826980306129e00c18534803060a2600c18349803060e4a00c182208030612b200c1821a803060d5600c1827a803060e9600c182398030609b600c1826c80306054600c181698030608de00c180608035e059e00d7823a8035e085a00d7844d8035e0e2a00d780f88035e058a00d784278035e055e00d780e58035e0c8a00d784e48035e124e00d782fa8035e0b8e00d7826f8035e131e00d781618035e027a05528060c0014018307130060c134c0183094f0060c29a4018305130060c1a4c018307250060c1104018302bd0060c1aac018304f50060c1d340183053f0060c1c04018307090060c04e4018300c1006bc222401af08f7006bc21cc01af0971006bc042c01af061b006bc04ac01af012d006bc04cc01af0137006bc184c01af0009006bc035c01d3084f04a54035e063e00d783698035e0e2600d782058035e081200d782038035e080a00d7818e8035e07be00d780388035e079600d783f88035e0cf200d781eb8035e09c200d7833f8035e078a005a8060c1aac01830a690060c144c018300050060c13d4018301390060c1c4c018304d30060c2564018304350060c0a8c018304090060c101c018304050060c102c018305630060c130c018306c50060c12fc018304bb0060c12e401830a530060c290c018304b70060c13bc018309270060c1b04018306c30060c004c018300750060c0f7c0183010d0060c0f2c018306b30060c19f40183088f0418402d614d200b58289802d60d2600b58052802d60e4a00b58008802d6057a00b584ac802d6086a00b58355802d6000a00b5827a802d6054600b58389802d60aea00b582de802d60e0200b5820d802d6083a00b58165802d60e1200b5809c802d614ce00b58053802d609a600b580f8802d6129e00b58157802d6038e00b580e5802d6124e00b58054802d6098600b58361802d6021a00b583f8802d6026e06068054c1aac01530a690054c144c015300050054c13d4015301390054c14fc015304cd0054c1324015304c50054c1304015304bd0054c1024015304070054c10140153040b0054c158c015307130054c25cc015308730054c04cc015301370054c184c015307f10054c00240cb900a7815e8029e087e00a783558029e14d200a782898029e000a00a7827a8029e054600a783898029e05b600a7816c8029e0a7e00a782368029e080a00a7852a8029e14ba00a7816e8029e116a00a7825d8029e02ba00a7825f8029e14c600a782618029e087600a784388029e045a08be8052c1104014b09590052c10d4014b00050052c0a8c014b046f0052c09ac014b01cf0052c15d4014b05bd0052c163c014b041b0052c1074014b06410052c07c4014b0a670052c213c1169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58100b1c058c02f302c700bcc097c02f3021700bcc137c02f3058300bcc251c02f305a900bcc20fc02f309fb00bcc04d402f3010700bcc184c02f3061b00bcc181402f3000900bcc014c06390163821e8058e0d56016385348058e0a26016380028058e09ea016383498058e0e020163809c8058e0a7e016383898058e0826016382088058e0a660163844c8058e0986016382638058e10e2016380b181a7a02ef00c100bbc1c4c02ef02db00bbc11c402ef046d00bbc06cc02ef01a900bbc15e402ef049d00bbc083c0c5d016381548058e058a016383558058e14d2016382898058e000a0163827a8058e08e6016383a58058e09b2016383498058e12b2016383898058e05b20163829f8058e080e) (ReplayFast.packedGroup 2 0x2c702a100b1c1aac02c70a6900b1c144c02c7000500b1c13d402c7069300b1c1c0402c7013900b1c0a8c02c708b500b1c19dc02c702a900b1c1c4c02c704d300b1c135c02c702c500b1c11cc02c7074b00b1c136402c702d900b1c11bc02c7046d00b1c101c02c7040500b1c0a7c02c704ad00b1c063c02c7045900b1c05dc02c7))))
def a2 : List (Nat × Nat) := [(82,0x8003781b80db060828c13e021), (83,0xde06d833c1820a304f8270082021), (84,0x32e82d814609c03f81e40e805e02c013c07c021), (90,0xc105d828c13e09d), (96,0xed06082c414608d), (107,0x8003701b40c1051827c13a021), (116,0x10007f83e81b80c105f028c14009d), (135,0x2000ff07d83781b40cf05f02d81460a004f827013004f), (177,0x4001f00ed06d035c1820be05b02a014609f04e026c13009703f81e80bc021), (187,0xed06082c41460a004c025c12208e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28d0001c2334000706ab0001c0014000704f50001c11cc0007074b0001c1364000704df0001c030c000707430001c253c000702d30001c136c000705210001c0b5c000704150001c104c0007040b0001c04d4000700f90001c03fc0007011f0001c05a40007061b0001c12fc000702d10001c12ec000706cd0001c06ec00070a530001c03ac0007078d0001c0ba4000704430001c000c14a1019383558064e14d2019382898064e000a0193827a8064e0a7e019382668064e0992019382628064e08e6019382058064e0a0a019382af8064e09760193800b8064e14a6019381838064e02de044280b4c0abc02d306ab00b4c14fc02d304cd00b4c132402d3041500b4c104c02d3007100b4c014c02d304fb00b4c186c02d302d100dd4045e0d56011785348045e0a26011780028045e09ea011783498045e08e6011783a58045e09b2011784ac8045e05220117826f8045e0186011781448045e0e86011784a78045e0e4a011781698045e09b6011782908045e051a0117816b8045e022e016980e5805a6119a0169835a805a60552016980b1805a60986016984b9805a6026a0a2a80b1c12fc02c706c300b1c1b3402c7078700b1c04d41475011784ac8045e0512011785348045e0a26011783498045e08e6011783558045e0e960117826c8045e05220117826f8045e0e86011780028045e129e0117814f8045e0e4a011781698045e09b6011782908045e051a0117816b8045e086a011783898045e05b6011782388045e08de0117820a8045e0826011782058045e0bb2011780548045e0986011780c78045e1132011782a78045e0382011780dd8045e016a011782148045e0f06011781398045e08ee011782218045e02de07148054c29a4015305130054c1a4c015304730054c1aac0153074b0054c1364015304df0054c2564015304350054c0a8c0153053f0054c1c4c015308470054c25cc015301350054c002c015302a90054c0204015304d70054c029401530429036c40296055200a583898029605b600a5823680296082600a5820780296080a00a5836b802960db600a583ad80296087600a581188243a002709590009c10d4002706ab0009c29a4002705130009c0014002704f50009c1a4c002702a30009c14fc002704cd0009c1324002704c50009c1304002704bd0009c1c4c002702db0009c11cc002704710009c11bc0027040b0009c0294002700d70009c058c002702af0009c073c002701c70009c0704002701cb0009c1c940027063d0009c15d4002705bd0009c15cc002707010009c190c0027041b0009c0b2c002704490009c04e4002704430009c05a4002708b50009c135c002704d30009c07bc0027094f0009c249c002701170009c05ec0027029f0009c064c002701770009c063c002700a90009c001c002707c10009c004c0f91018f82618063e0d8a018f83618063e0796018f81ef8063e021a079680bdc188402f7021d02f44045e0e26011780028045e116a011782698045e0d56011785348045e0a260117827a8045e0d26011783808045e02720117816d8045e0822011782078045e0576011784308045e0152011781038045e040a011782618045e0d8a011782e88045e0d86011784188045e0d16011783f88045e022e087a80b4c11cc02d3040b00b4c029402d3071300b4c0b6c02d3095900b4c10d402d3016300b4c073c02d3047100b4c070402d3063d00b4c16f402d3044900b4c110c02d3057300b4c0b1402d302cb00b4c107402d3041b00b4c29a402d3051300b4c1a4c02d3057500b4c1c0402d3072500b4c071c02d302af00b4c035c02d306ab00b4c001402d304f500b4c1d2c02d304d900b4c0a8c02d3092500b4c11b402d3040500b4c05bc02d3056100b4c188402d302bb00b4c08cc02d3043b00b4c0acc02d3055d00b4c137c02d3016900bdc135c02f704d300bdc07bc02f7015d00bdc248402f7094700bdc253c02f702a900bdc21d402f700a900bdc043402f704c30361405a6000a0169842b823d202c700a500b1c035c02c7095900b1c10d402c7000500b1c0a8c02c7071300b1c0b6c02c7047300b1c102c02c7016300b4c106c02d3041d00b4c112402d301f100b4c07d402d3044300b4c23d402d308b500b4c05bc02d3065300b4c05a40b19016380528058e01ae016384ac8058e086a016383558058e14d2016382898058e000a0163827a8058e08e6016383a58058e09b2016383498058e0546016384928058e0e260163816d8058e0816016382eb8058e0b7a016381688058e02c6017b823b805ee0e2a017b80f8805ee03ea017b8221805ee109e017b80b7805ee002a017b8040805ee00f2017b847a805ee090a017b82c6805ee14b6017b80d6805ee0366017b83c4805ee0532017b8425805ee149a017b818d805ee09be017b8193805ee10c6017b8392805ee129e0a0280b1c0b4402c7095900b1c10d402c706ab00b1c29a402c7051300b1c001402c704f500b1c1a4c02c702a300b1c14fc02c7071300b1c11cc02c7047100b1c11bc02c7040b00b1c10ac02c7042900b1c108402c7042d00b1c22d402c7070100b1c135c02c704d300b1c19dc02c702a900b1c043c02c7072500b1c18f402c7064300b1c253c02c7013900b1c268c02c7016300bdc110c02f7048300bdc211c02f7058d00bdc130c02f7029900bdc058402f706c300bdc1b0402f7083100bdc249c02f7010d00bdc01d402f7068100bdc04a40c2d016381508058e0d56016385348058e0a26016380028058e09ea016383498058e0e020163809c8058e05460163845a8058e0cee016381548058e0e26016382698058e09ae016380b1805ee0b1a017b814c805ee02c2017b810e805ee124e017b82f4805ee0576017b8430805ee0562017b80bc805ee0986017b8361805ee0d82017b8418805ee021a017b803a805ee0d02017b80948185a02f306ab00bcc29a402f3051300bcc001402f304f500bcc14fc02f3071300bcc21c402f3087300bcc1d5402f3069f00bcc02ac02f300d100bcc19a40c25) (ReplayFast.packedGroup 4 0x1c1aac00070a690001c144c000700050001c13d4000706930001c11cc0007074b0001c1364000709590001c0a44000704df0001c030c000702890001c1d0c0007094f0001c1c94000702d30001c136c000705210001c0a34000702d70001c10d4000702a30001c14fc000704cd0001c1324000704c50001c1304000704bd0001c1024000704070001c10140007040b0001c158c000707130001c11c40007046f0001c045c000702af0001c01e4000704d70001c000c01f305d9007cc014c01f304c3007cc211c01f300a5007cc28ac01f30135007cc05a401f306d5007cc01cc01f3037d007cc02d401f306a5007cc197401f30443007cc003c01f3016f01834029612b200a5821a80296055200a58052803e6085206d88029c1b0c00a7007503604000e022e000381578000e0d56000385348000e0a26000380028000e09ea000383498000e08e6000383a58000e09b2000384ac8000e05220003826f8000e0186000381448000e0e86000381698000e09b6000382908000e051a0003816b8000e086a000383898000e05b6000384668000e14b60003835a8000e0552000380f38000e08ee000380c98000e0006005380058014e1476005382618014e097e06cc8001c29a4000705130001c1a4c000709590001c0a24000707250001c014c000700710001c10d4000707130001c0b6c000702af0001c0a44000706b50001c079c000704770001c0aa40007))
def a3 : List (Nat × Nat) := [(1,0x10106e030416c0a304f825c09e021), (9,0x4001bc0dc060828c13e021), (41,0x63405b02b80fe03f), (82,0x7c03c01dc0d4067830415c0a3050027c0e2031), (84,0x65d07c03c01dc0dc06082b814609f04001fc0f206e02f013c07c021), (177,0x31a02d815008003f81e40e206e02f014007c030), (180,0xc6a17e05e028c10007f037017807e037), (188,0x19741ae0a304001e80bc058027812004201a), (189,0x7b03781b40d806b833c1460a004f827012c04f), (199,0xcb80ba05b02000fe079037017807c016), (201,0x1a80c105b02bc14609f04b824006c021)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7835a8029e09a600a7809a8029e0552000a8011c2904004703330011c0434004706ab0011c14fc004707130011c1024004704070011c10140047040b0011c158c004704b50011c13dc004704bb0011c12fc004704c30011c21c400470a690011c144c004700050011c13d4004707590011c0f7c004707870011c22440047012b0011c04d4004701370011c0f3c004705b90011c013c004700cd0011c0364004700230053c1ca4014f06030053c03bc1185001384ac8004e086a001383558004e14d2001383a58004e08e6001382898004e0d260013826d8004e09b2001381518004e05a6001383898004e05b60013816c8004e0a7e001380098029e052200a781448029e051a00a782908029e09be00a783928029e01f200a78053802a60152011780fb8045e03f2011784238045e08ee011782618045e0852011780f38045e03ba011783618045e0e760117835a8045e0b1a011783d38045e00a60117814c8206a015309590054c004c015302890054c29a4015305130054c1a4c015304730054c1aac0153074b0054c1364015302910054c137c015307130054c045c015304d30054c1d0c015300050054c253c015304d70054c029c0153046f0054c0a34015300f90054c190c015307250054c0b4c015304db0054c1484015302d70054c10d4015302a30054c11c4015304150054c104c0153040b0054c047c0153042b0054c10a4015301e70054c0774015306b50054c12140153058d0054c1e24015305d90054c0a84015301970054c1b5c0153054f0054c06ec015300b50054c1a94015300a900bec0b4402fb044300bec014c02fb017b00bec130c02fb02bb00bec218402fb02b100bc4047e0d56011f85348047e0a26011f80028047e09ea011f83498047e08e6011f83a58047e09b2011f84ac8047e0026011f81488047e09be011f83898047e022e011f82698047e0186011f81448047e0e86011f84a78047e09ae011f80538047e08de011f81468047e01f2011f83218047e0e4a011f81698047e09b6011f82908047e05ae011f821a8047e0546011f820a8047e0826011f82078047e0816011f808f805f6036a017d82c6805f603e6017d80b0805f60446017d80cb805f60552017d82a7805f60376017d8352805f604e6017d8221805f6083e017d838a805f602f6017d80be80786046601e1815d807860d3601e180548078600a601e1826180786145601e1809a80786020e01e180b4807860c2601e1800480c72015306ab0054c29a4015305130054c0014015304f50054c1a4c015304730054c1d2c015304d90054c137c015300c30054c02a403c304c300b1406d60d5601b58534806d60a2601b58002806d609ea01b58349806d608e601b583a5806d609b201b584ac806d6052201b5826f806d6018601b58144806d60e8601b584a7806d6051a01b5807c806d60e4a01b58169806d609b601b58290806d605ae01b58151806d608e201b58237806d6055e01b580e5806d603c201b582ec806d60db201b58052806d6015201b582618058a023f0959008fc004c023f0289008fc29a4023f0513008fc1a4c023f0473008fc1aac023f074b008fc1364023f0291008fc137c023f0713008fc045c023f04d3008fc1d0c023f0005008fc253c023f04d7008fc029c023f028d008fc03e4023f0725008fc0b4c023f04db008fc1484023f02d7008fc0a8c023f0471008fc11bc023f00b5008fc065c023f058d008fc072c023f01e1008fc1764023f00a5008f4065e14d2019782898065e0d26019782398065e0d56019783a58065e09b20197826f8065e05460197829f8065e099a019782648065e0532019780b08065e0446019780528065e032e01b58029806d609f601b58039806d600e2036c80cbc29a4032f051300cbc1a4c032f047300cbc1aac032f074b00cbc1364032f04df00cbc1d34032f00a900cbc130c032f06c500cbc12fc032f06c300cbc1b04032f04bb00cbc1e1c032f04b900cbc04a4032f04b703914047e0d56011f85348047e0a26011f80028047e09ea011f83498047e08e6011f83a58047e09b2011f826f8047e0e26011f82698047e0186011f836c8047e0ad2011f81578047e0152011f82618058a022f00a7008bc2564022f0013008bc0a24022f028d008bc03e4022f0a69008bc144c022f0693008bc1c94022f0473008bc1aac022f074b008bc1364022f0291008bc137c022f02d3008bc136c022f0521008bc10d4022f0005008bc13d4022f02a3008bc1c4c022f02db008bc0b64022f001b008bc0064022f0015008bc01e4022f01e5008bc07ac022f01ed008bc1634022f0477008bc1ad4022f06d9008bc0a64022f09b9008bc047c022f02dd008bc0574022f011700cbc0b9c032f081b01714047e0532011f80028047e0546011f82048047e080e011f82f78047e0dc2011f85278047e060e011f81828047e140e030e8053c2564014f00130053c0a24014f028d0053c03e4014f04350053c1aac014f0a690053c144c014f00050053c13d4014f07130053c0b6c014f04730053c102c014f00030053c134c014f00190053c0054014f01eb0053c11dc014f00a7008fc0c9c023f030f008fc12cc023f016f008fc060c088500a782388029e12b200a780098029e052200a781448029e08de00a783898029e051a00a7807c8029e000600a782698029e03ca00a780f68029e0d6a00a782ec8029e086a00a7816d8029e03d600a7823b8029e000a00a782368029e080e00a782028029e014e011f831c8047e0e06011f822c8047e02ba011f81128047e0a56011f8118810ea014f09590053c10d4014f07130053c0b6c014f00130053c0a24014f028d0053c03e4014f00030053c134c014f01eb0053c11dc014f01ed0053c0014014f02a30053c11cc014f040b0053c05bc014f04430053c2974014f00a7008fc0574023f0517008fc17e41269011784ac8045e086a011781c28045e0abe011781838045e063a011780ae8045e0a2e011782fc824d201f30713007cc15ac01f30421007cc071c0ccd) (ReplayFast.packedGroup 3 0xa9836c802a60dd600a98170802a6065e00a98154802a609a600a983a281e8200470a690011c144c004706930011c11cc004706ab0011c1d2c004704d90011c137c00470a410011c0cb40047069700114029e0d5600a7829f8029e0e2600a785208029e081200a782038029e080a00a782058029e0ac600a7825a8029e09ee00a7825d8029e097e00a782618029e10e200a785348029e0a2600a780028029e09ea00a783498029e12b200a781448029e0e4a00a783ac8029e0e5600a782398029e0e9600a7826c8029e052200a7826f8029e0e8200a781698029e09b600a782908029e051a00a7816b8029e066600a7821a8029e119a00a781968029e0d2e00a780118029e055e00a7803c8029e02d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa784448029e0e5600a785348029e0a2600a780028029e09ea00a783a58029e08e600a783498029e09b600a7826c8029e0e9a00a784ac8029e05a600a7816b8029e052200a781448029e051a00a782908029e09be00a783928029e0e8200a783ac8029e014e00a98198802a600ea00a983c3802a6025200a98011802a6085200a98462802a612c2) (ReplayFast.packedGroup 1 0xa785208029e066600a783558029e0a7e00a783898029e081200a782038029e080a00a782058029e0ac600a7825a8029e09ee00a7825d8029e097e00a782618029e10e2))))
def a4 : List (Nat × Nat) := [(9,0x1bc0dc060828c13e021), (17,0x3c016c0a8051827810007f03c81b807c021), (83,0x4041b80c105b028c13c021), (124,0x1fc0f806082dc14609f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b70054c10d40153074b0054c11cc015304db0054c13640153074d0054c0b4c015301ef0054c07cc015305670054c0a440153028d0054c1484015302af0054c0cc4015304df0054c1bf4015308a50054c28bc0153004501964029e001600a782108029e0e2600a782b58029e0d5600a7829f8029e148200a782048029e080e00a782028029e081600a782b18029e096a00a7827b8029e097600a7825f8029e098600a784238029e12b200a7821a8029e000a00a781518029e05b600a782398029e0e0a00a7837a8029e0de200a780408029e00f200a784c48029e0d4e00a782598029e125a00a784288029e0a2e00a785278029e0a9200a781968029e052e00a780a98029e02e200a784368029e088600a782458029e040200a780c28029e08d600a7819a8029e014e00a9841e802a6053200a98054803be051200ef80f28199a01530a410054c0cbc015304210054c2564015304350054c11c40153046d0054c15cc015301f50054c15e4015301c50054c1664015303310054c0b1c112900a784ac8029e03da00a78060815ca001700050005c002c014f098900be4002e1482000b82058002e080e000b82048002e080a000b83578002e08e6000b80058029e100600a784af8029e065e00a78053802a6066600a98355802a60a7e00a98389802a60ac600a9825a802a609ee00a9825d802a6097e00a98261802a6111200a98534802a60a2600a98236802a60e5600a98275802a612b200a9821a802a6000a00a983a5802a609b200a983a6802a6054600a98266802a6099200a98262802a6098200a9825e802a609a600a98054803be055200ef808f803be034a00ef80d9803be035e00ef8288803be066200ef8347803be123a00ef8196803be055e00ef851f803be0f4200ef83e1803be079200ef8485803be007200ef8206803be0eee00ef83fb803be093a07e68054c2564015304350054c0014015302a30054c2904015304090054c19dc015301ef0054c10640153041b0054c10ac015305bd0054c0bfc0153094d0054c17c40153046b0054c06e40a15000b80538002e1482000b82048002e080e000b82028002e0816000b82b18002e096a000b827b8002e0976000b825f8002e0986000b83558002e0a7e000b82668002e0992000b82628002e0982000b825e8002e09f2000b825b8002e14d2000b82898002e08da000b83958002e09d6000b84ac8002e086a000b80028002e09ea000b82398002e0e96000b826c8002e0d26000b83a68002e0546000b83898002e0152000b83928002e01de000b81678002e0286000b80058065e02fa0197826b8065e09a60197833b8065e03de0197849f8065e0186019783938065e055e019782148065e0662019781968065e008a019784aa828ea02fb071300bec1aac02fb053f00bec290402fb040900bec101c02fb040500bec102c02fb056300bec12d402fb04f700bec12ec02fb04bf00bec130c02fb084700bec256402fb043500bec001402fb02a300bec1c1402fb06f500bec1bc402fb085100bec1a1c02fb0a4f00bec1ce402fb063b00bec114c10d9000b80028002e0546000b84ac8002e0812000b8005805f60e0a017d8378805f603c6017d8259805f601d2017d8235805f604da050a8005c047c001702a90005c1aac00170a690005c144c001700050005c13d4001700ef0005c050c00170a410005c1024001704070005c10140017040b0005c158c001704b50005c13dc001704bb0005c12fc001704c30005c11b40017072b0005c13ac001709590005c10d4001704730005c1d2c001704d90005c0a8c001707130005c134c001701f10005c1c9c0017000b00bec040c022d011f84ac8047e086a011f80028047e0546011f85208047e0832011f820d8047e0856011f82eb8047e05fe011f80608047e0bc6094c808bc0aa4022f06ab008bc14fc022f0713008bc2904022f0409008bc101c022f0405008bc102c022f0563008bc12d4022f04f7008bc12ec022f04bf008bc130c022f0889008bc1334022f04c9008bc1314022f04c1008bc12f4022f04f9008bc12dc022f072b008bc1d34022f02af008bc066c022f01c3008bc0cc4022f0335008bc229412b500ef8389803be0d5600ef829f803be148200ef8204803be080e00ef8202803be081600ef82b1803be096a00ef827b803be097600ef825f803be098600ef8423803be12b200ef821a803be000a00ef8534803be0e9600ef8239803be0a2600ef8349803be09b600ef8151803be05a600ef8380803be113600ef8216803be131200ef8518803be0aea00ef8354803be03de00ef8135803be0a1600ef8060803be134e00ef8296818da015300a70054c2904015303330054c1aac0153053f0054c1c4c015304090054c101c015304050054c102c015305630054c12d4015304f70054c12ec015304bf0054c130c015308710054c29a4015305130054c11b40153072b0054c13ac015309590054c10d4015300050054c13d4015304730054c1d2c015304d90054c1a4c015302a30054c1d640153013d0054c1b7c015300a90077c008c01df07010077c10b401df09890077c15d401df01ef0077c134c01df02d10077c0aa401df06050077c04d4001500a98355802a614d200a98289802a6000a00a9827a802a6027a00a9829f802a60e2600a98261802a610e200a983ac802a612b200a9821a802a6054600a98157802a600f200a980b4802a609a600a9833b802a6026a00a981548002a004702cf0011c29a4004705130011c11b400470a410011c1cac004704eb0011c11cc004706ab0011c1d2c004704d90011c1b7c004700050011c13d40047013d0011c14fc004707130011c1024004704070011c10140047040b0011c158c004704b50011c13dc004704bb0011c12fc004704c30011c21c4004707590011c0b24004703330011c22240047074d0011c1e1c004700230054c04a4015304290054c2314015309610054c2334015306d90054c1bac015302e10054c0cbc015303310054c0aa4015304d30054c1d140f41) (ReplayFast.packedGroup 3 0x737008fc1c94023f0971008fc02a4023f02a9008fc2884023f04a5008fc0abc023f019b008fc06f4023f0331008fc0cd4023f08a5008fc256c023f0129008fc03bc023f0701008fc226c023f0475008fc15d4023f02d1008fc1814023f0495008fc04f4023f02cd008fc200c023f026502e3403be0272096e8054c29a4015305130054c1a4c015309590054c0a8c01530a1f0054c1c94015306ab0054c14fc015307130054c2904015304090054c101c015304050054c102c015305630054c12d4015304f70054c12ec015304bf0054c130c015308710054c0014015304f50054c134c015307370054c135c015304210054c2224015304cd0054c1324015304c50054c1304015304bd0054c13e40153))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a30009c2904002702d30009c14fc002704cd0009c1324002704c50009c1304002704bd0009c1024002704070009c10140027040b0009c158c002704b50009c1abc002707130009c004c023f04f7008fc1cac023f04f9008fc12ec023f04b7008fc12fc023f04c3008fc2224023f0871008fc002c023f0421008fc029c023f04d3008fc287c023f) (ReplayFast.packedGroup 1 0x2709590009c10d4002706ab0009c29a4002705130009c0014002704f50009c1d2c002704730009c1a4c002704db0009c1d340027))))
def a5 : List (Nat × Nat) := [(5,0x1b80c105b028c13c021), (9,0xde06e0304146021), (17,0xc105b028c13c07f03c81c407c021), (83,0x1b80c10518278082021), (84,0x30416e0b00518278080021), (119,0x65d0bf028c0fe07903701840bc03e), (139,0xd5e12e07f830417e0b105182780dc04f), (190,0x3e01820b60518278082021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a3006cc256401b30435006cc07d401b3007f006cc01ec01b30079006cc020401b306ab006cc29a401b30513006cc001401b304f5006cc007401b30015006cc006401b30693006cc062401b30701006cc004c01b30473006cc1d2c01b304d9006cc14fc01b304cd006cc132401b304c5006cc102401b30407006cc101401b3040b006cc158c01b30a5b006cc210401b301ad006cc06cc01b304df006cc06d401b304ef006cc1ccc01b30319006cc0c6c01b30317006cc12e401b30761006cc0f2401b300eb006cc12ec01b30611006cc12fc01b300ff006cc045401b30813006cc130c01b308c3006cc201401b300d902b7406d60e2601b5816d806d6088e01b584ac806d6080a01b58343806d6047601b58120806d6149e01b582a4806d6095a086c80d7c0a8c035f095900d7c10d4035f01f500d7c01ec035f008100d7c1aac035f0a6900d7c144c035f000500d7c13d4035f001d00d7c0064035f069300d7c0624035f070100d7c004c035f047300d7c1d2c035f04d900d7c14fc035f04cd00d7c1324035f04c500d7c1304035f040900d7c101c035f040500d7c102c035f056300d7c22d4035f070300d7c13b4035f00b500d7c0904035f082d00d7c2104035f01ad00d7c06cc035f04b900d7c22dc035f030d00d7c0c14035f050100d7c13fc035f04df00d7c00a4035f00c700d7c03cc035f00eb00d7c19d4035f01010249406260e260189816d806260026018982238062612b20189821a80626000a018981518062608e60189820580626051a0189823a80626085a0189851880626005e018980fa8062603e2018984c480626022e0189842080626035a018980d98062613860189842a8062608be018982fa806260886018985028062608b60189813480626148a0484808bc0014022f0989008bc2974022f08f5008bc1cd40e050111825d80446097e01118261804460e260111816d80446088e01118355804460a7e01118266804460992011182628044608e6011182058044608120111827d8044601060111840c804460b120111828180446053209648041c118401070189031f400be085a002f84ac800be051a002f8389800be05b6002f8223800be086a002f8355800be14d2002f8289800be000a002f827a800be08e6002f83a5800be09b2002f8349800be0a7e002f8266800be0992002f8262800be055e002f8041800be09a6002f800e800be0102002f803d800be00fe002f84c4800be039e002f80e3800be0382002f80e5800be0e4a002f84e4800be09be002f8027800be0976002f825f800be0a06002f8282800be09f6002f8261800be01ea002f8438800be0eb2002f8508800be0252002f8095800be025a002e8027c0014009f09890027c1aac009f0a690027c144c009f04f50027c0054009f00190027c1024009f04070027c1014009f040b0027c158c009f04b90027c2954009f04ed0027c1cd409dd002f8355800be0a7e002f8266800be0992002f8262800be0a06002f8282800be0796002f8027800be004a002f8461800be0242002f80178016a009f03cb0027c1dac009f004f0088c04441185008382168020e12b20083823a8020e051a0083821a8020e000a008382398020e0d56008385348020e0e960083826c8020e0a26008383498020e0546008385208020e0812008382038020e080a008382058020e0ac60083825a8020e08da008380418045e0e4a011780e78045e0392011780e68045e03860117827b8045e0e56011784c48045e06620117808f8045e06660117819a8045e0976011782758045e03de0117851f8045e111e011780d98045e03520117825f8045e05520117808b806be065a01af826f806be065e01af85068130a010702af0041c10b4010709590041c11d40107028d0041c1c4c010702db0041c111c010702bf0041c10d4010706ab0041c29a4010705130041c0014010704f50041c11cc0107074b0041c1364010706930041c2904010704090041c101c010704050041c102c010705630041c12d4010702d90041c11bc010702d50041c22ac0107008300d7c06bc036b04c300dac12fc036b04bb00dac12e4036b04f700dac071c036b01c100dac072c036b06c300dac1b14036b09c900dac24ac036b03cb00dac137c036b01a500dac030c036b012d00dac04cc036b091b00dac184c036b04ed00dac0aec036b03f900dac262c036b05c500dac13bc036b064500dac188c0d3d01af8041806be000a01af8455806be05aa01af8157806be146201af8216806be12b201af823a806be051a01af8389806be05b601af8223806be057e01af821a806be0d5601af8534806be0a2601af827a806be054601af8520806be0a7e01af8203806be081201af8202806be0d5e01af8239806be08e201af8205806be10e601af84b8806be034a01af8099806be026a01af848d806be0c2601af815d806be0c9601af82e2806be058601af80d7806d608be01b58221806d60c7a01b5822d806d6038201b584c4806d6023e01b583e2806d603de01b580d9806d60de605a480d7c2564035f047500d7c11cc035f06ab00d7c1d2c035f04d900d7c144c035f069300d7c1c4c035f02db00d7c11b4035f040500d7c1554035f05bf00d7c10ec035f02c500d7c1984035f0603026f4069612b201a5823a806960e2601a5816d8069608da01a58202806960c0a01a583038069605a201a58166806960aaa01a582fa810ea032f012900cbc037c032f060700cbc184c032f02cd00cbc0aec0b890083816a8020e085a008384ac8020e08ea008381468020e086a008383558020e14d2008382898020e000a0083827a8020e08e6008383a58020e09b2008383498020e0546008380418065e027a019780f78065e09be019780d98065e023e019780e38065e038209c8808fc1aac023f0a69008fc144c023f0005008fc13d4023f0a41008fc14fc023f04cd008fc1324023f04c5008fc1304023f04bd008fc101c023f0409008fc1014023f06af008fc0b84023f068f008fc005c023f07c3008fc1a1c0f89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d006cc006401b30693006cc062401b30701006cc1c4c01b302db006cc004c01b30447006cc11cc01b3074b006cc136401b30959006cc14fc01b304cd006cc132401b304c5006cc130401b30409006cc101c01b30405006cc102c01b30563006cc11b401b30411006cc103c01b300d9007fc073c01ff01c7007fc070401ff01cb007fc1c9401ff00ff008ac22d4022b0703008ac13b4022b0307008ac22dc022b0305008ac0904022b04b9008ac0434022b09d1008ac0c34022b04ff008ac1d84022b0541008ac13ac022b06b9052c403fe14d200ff8289803fe0d2600ff806c803fe039e00ff8392803fe039600ff80e0803fe038e00ff803c803fe010200ff8355803fe000a00ff827a803fe003a00ff800a803fe031200ff8380803fe0e2600ff816d803fe002600ff8223803fe08e600ff83a5803fe09b200ff8151803fe0a7e00ff8266803fe099200ff8262803fe081200ff8203803fe080a00ff8205803fe0ac600ff8236803fe01fe0115849680456036a0115827780456063a0115818d80456062e0115818f80456097201158086804560ec2011584048045609d60115835c8296201ff0005007fc0a8c01ff0473007fc102c01ff0a5d007fc23d401ff0443007fc05bc148d00d983898036605b600d9800980366088e00d980028036612b200d9823980366081600d9820280366035e00d9806c803fe14ba00ff847a803fe088600ff8343803fe048200ff80b7803fe0fae0548806cc06bc01b3) (ReplayFast.packedGroup 0 0x6cc01e401b30081006cc1aac01b30a69006cc144c01b30005006cc13d401b3))))
def a6 : List (Nat × Nat) := [(23,0x1f20dd06082fc146021), (39,0xba00f906a028c082021), (65,0xdd05d026c12a08a), (108,0x8003781820b8051827c082021), (136,0x2e884b81bc0dd067830417c0ba05c028c14009f04a81b807c030), (139,0x1f20d40518240082021), (143,0x1e80c10518278120021), (196,0xf906f0304146021), (203,0x12f08003e41e80b804001fc0dc06102f01700a003e), (210,0xbf04001f20d405e02e014608003f81b80bc03e), (218,0x7c03741820a30500274132091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x693002fc062400bf0701002fc0b6c00bf0447002fc0afc00bf06ab002fc001400bf04f5002fc11cc00bf074b002fc136400bf074d002fc14fc00bf04cd002fc132400bf04c5002fc0b6400bf0407002fc102400bf0405002fc1abc00bf040b002fc017c00ff06c3003fc141400ff0347003fc0c1c00ff07f3003fc130c00ff04bb003fc005c00ff00a3003fc028400ff00bb003fc12e400ff055f003fc1cdc00ff04b7003fc229400ff007f0062c246c018b01430062c04e4018b04df0062c23c40e49007f8389801fe00aa007f8269801fe11b2007f8534801fe0a26007f8349801fe0312007f8380801fe0d56007f8002801fe09ea007f83a6801fe0546007f84ac801fe0266007f806f801fe01de007f8512801fe0e4a007f8154801fe0512007f80e7819da00bf0405002fc11b400bf0713002fc0b6c00bf0013002fc111c00bf0959002fc090400bf043b002fc015400bf04d7002fc11cc00bf040b002fc08ec00bf0443002fc07ec00bf00b5002fc108400bf0429002fc0aac00bf04d3002fc29a400bf0513002fc1a4c00bf0189002fc1c0400bf02bf002fc1aac00bf0005002fc13d400bf02a3002fc14fc00bf04cd002fc132400bf0471002fc11bc00bf005f003fc077400ff01db003fc073c00ff0725003fc190c00ff063d003fc253c00ff0a37003fc04e400ff010d003fc193400ff0607003fc04cc00ff0135003fc01fc018b053d0062c0364018b029f0062c17a4018b02bb0062c122c018b06130062c1664018b00c5007fc02ec01ff0223007fc20f405d900d98086803660f2e00d9844c80366079604fa803fc0b1400ff0473003fc1aac00ff074b003fc136400ff0513003fc1a4c00ff0471003fc11b400ff0413003fc137c00ff0579003fc14941279005f84ac8017e0026005f81208017e0e26005f802a8017e09a6005f85348017e0a26005f83498017e0312005f83808017e057e005f83558017e000a005f827a8017e08e6005f83a58017e09b2005f81518017e00be007f8003801fe00fe00d9833b8036605ae00d9814880366051200d9826f80366125600d984ca803660e4a00d984a7803660c2600d9809981e1a00ff06ab003fc29a400ff0513003fc001400ff04f5003fc017c00ff0017003fc256400ff0013003fc090400ff00b5003fc10a400ff041b003fc1c4c00ff0055003fc134c00ff0435003fc1d3400ff053f003fc133400ff04c9003fc131400ff04c1003fc0b6c00ff02d9003fc0aa400ff01e7003fc01fc01b304ff006cc0b8c01b3034f006cc12e401b301b3006cc06a401b300a3006cc12dc01b309c3006cc24ac01b308a5006cc0b441415007f8154801fe0d56007f8534801fe0a26007f8002801fe09ea007f802f801fe002e007f805a801fe0e26007f802a801fe09a6007f8349801fe0312007f8380801fe08e6007f83a5801fe09b2007f83a6801fe0a7e007f8266801fe0992007f803f8036609f600d98174803660d8a00d9825f80366036600d980d48036611b200d9825d803660d9e00d9826f80366097200d9825b8286a00ff001f003fc1aac00ff0a69003fc144c00ff0005003fc13d400ff005f003fc005c00ff0959003fc004c00ff0241003fc02d400ff0713003fc015400ff04d3003fc135c00ff02db003fc111c00ff0473003fc1d2c00ff04d9003fc11b400ff03cb003fc02cc00ff0541003fc01fc01b30a3f0275402ce055200b38202802ce08da00b38389802ce05b600b3821d802ce056200b38210802ce055600b38355802ce0a7e00b38205802ce05da00b383aa802ce0f1200b380d4802ce10b200b3814f802ce0ce600b3802b8014200ff001f003fc0aa400ff0713003fc015400ff04d3003fc29a400ff0513003fc1a4c00ff0189003fc1c0400ff06ab003fc001400ff04f5003fc11cc00ff074b003fc136400ff074d003fc0b6c00ff02d9003fc028c00ff007b003fc01fc0167095f0059c06a4016704df0059c2474016701430059c03ac0f25007f8154801fe0e26007f802a801fe09a6007f8534801fe0a26007f8349801fe0312007f8380801fe0d56007f8002801fe09ea007f8239801fe0e96007f826c801fe0e9a007f829f801fe099a007f8264801fe098a007f8260801fe0a02007f8367801fe05ca007f825c801fe097e007f80d9801fe096e007f8261801fe09be007f84aa801fe0286007f80758146200f703ef003dc00a400f70785003dc02cc10d5005f84ac8017e0026005f81208017e016a005f82148017e0856005f83898017e00aa005f82698017e0312005f80028017e08e6005f83558017e14d2005f83a58017e09b2005f82898017e0d26005f83a68017e0546005f816d8017e05b2005f848f8017e0da2005f81808017e0612005f81868017e0146005f84528017e140e005f826f8017e0522005f84af8017e0cee005f81818017e0552005f81e48017e0f0a005f80598204200ab0013002ac1aac00ab0a69002ac144c00ab0005002ac13d400ab0959002ac102400ab0407002ac101400ab040b002ac158c00ab0413002ac006400ab0081002ac01e400ab007b002ac01fc00ab00ff002ac036400ab042b002ac10a400ab01df002ac108400ab01e9002ac22d400ab0703002ac13b400ab0307002ac0c0400ab00b5002ac090400ab0a5b002ac149400ab04b9002ac22dc00ab030d002ac0c1400ab0303002ac12ec00ab0029002ac12fc00ab0675002ac130c00ab003b002ac015400bf005f008ac276c0a7500d9807f8036600f200d983558036614d200d9828980366000a00d9827a80366002a00d9800c803660d2600d980c4803660e0200d980098036612b200d9821a80366054600d9838980366082a00d9820980366081e00d982048036601b2011581488045605120115813c8045604ea011580f28045603da0115836c8045601f20115820f804560aa20115835a804560106011582c4804560532011584dc804560d0e011581838045614020304807fc062401ff0013007fc001401ff02a3007fc1c1401ff06f5007fc06d40de1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6130062c06cc018b01a90062c041c018b04df0062c283c06b9007f8157801fe0842007f8214801fe0856007f8389801fe00aa007f826b801fe14d2007f8289801fe0d26007f80c4801fe0e02007f816d801fe0026007f8223801fe0d56007f8002801fe09ea007f8239801fe0e96007f826c801fe0546007f84ac801fe08da007f8202801fe05ae007f80a1801fe0272007f833b801fe09be007f8392801fe12be007f829e801fe0366007f812c801fe0b22007f8114801fe04ee007f814c801fe0b66007f8161801fe13fa007f800b801fe0abe007f803780ba200bf0959002fc004c00bf0241002fc108400bf0429002fc10ac00bf0713002fc015400bf04d3002fc135c00bf0a69002fc144c00bf) (ReplayFast.packedGroup 2 0x18b02a90062c10a4018b042b0062c1c4c018b00550062c134c018b00130062c0afc018b06ab0062c29a4018b05130062c0014018b04f50062c11cc018b074b0062c1364018b06930062c14fc018b03090062c1b14018b03490062c005c018b00070062c21c4018b08730062c2364018b02e90062c1cdc018b))))
def a7 : List (Nat × Nat) := [(42,0xde060828c082021), (47,0x1bc0c105c82b814609f04e80f805e021), (61,0x6e026811407c03b01b80bc05a029), (63,0x6f032818c0c105d02e415c0a304080fc05e021), (89,0x35019e0cc06082f81740b905882b814609f027813007c03701900bc04c010), (98,0x1bc0c105d02e41620a304000e805e021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f826f801fe0e22007f834b801fe0792007f807981d9a00bf0421002fc10ac00bf041b002fc1c4c00bf0055002fc134c00bf04d7002fc0b6c00bf0013002fc111c00bf0959002fc10d400bf0005002fc0a8c00bf005f003fc01fc014b02890052c073c014b00c50052c16dc014b010f02aa401fe00fe00a5802f80296084200a5821480296085600a5820d802960e2600a5802a8029609a600a5826b8029614d200a58289802960d2600a580c4802960e0200a5816d80296002600a5822380296057e00a584ac80296086a00a5835580296000a00a5827a80296054600a5829f8029608e600a5823780296081600a58392802960c8600a584a780296027200a5849380296014a00ad8148802b6018600ad8221802b60b6e00ad824e802b60aaa00ad8430802b6135e00ad84fd802b605a200ad843b802b602f600ad80e0802b6134600ad814f802b6054200ad844c802b6098600ad8438802b610e600ad834f802b60c2600ad8099802b60cd200ad830d802b6015a00d980848230a018707130061c0154018704d70061c11b4018702db0061c004c018704470061c10140187053d0061c257c018709590061c0a440187007f0061c017c018704210061c10a40187042b0061c134c018701890061c10d4018706ab0061c29a4018705130061c0014018704f50061c0a8c018709150061c11840187045f0061c0314018702990061c088c0187015d0061c2444018701db0061c1664018702c30061c27f40187000f0061c005c05bd00a5803f8029600be00a5821080296085200a58215802960e2600a5802a8029609a600a5826b80296031200a5816d80296002600a5822380296000a00a58239802960d5600a58534802960e9600a5826c802960a2600a5834980296054600a584ac8029608e200a582378029608da00a5820380296080a00a5826f802960b0600a582ec80296014a00c3806180366122a00d9811c803660d6200d980ae80366043200d9810e80366087600d982c0816a2018706ab0061c29a4018705130061c0014018704f50061c030c01b30693006cc1c9401b30927006cc1c0401b30139006cc253c01b3046f006cc190c01b30713006cc0b6c01b30447006cc0afc01b302a3006cc11cc01b3040b006cc110c01b305b7006cc127401b30861006cc27ec01b3017b006cc184c01b3029f006cc041c01b30899006cc28ac098500c582208031608c200c582418121200ff0421003fc10a400ff042b003fc106c00ff0713003fc015400ff04d3003fc135c00ff0a69003fc144c00ff0693003fc062400ff0701003fc0b6c00ff0013003fc111c00ff02bf003fc256400ff0435003fc1aac00ff0005003fc13d400ff0473003fc1d2c00ff04d9003fc0a8c00ff0925003fc11bc00ff046d003fc104c00ff0411003fc101c00ff0405003fc1c6400ff01cb003fc151400ff0161003fc14cc00ff0845003fc296c00ff0725003fc253c00ff0921003fc163400ff04df003fc160c00ff0a3d003fc245400ff021b003fc085c00ff01e7003fc067400ff07b7003fc160400ff0193003fc043400ff04ad003fc270c00ff05a9003fc0b4400ff09fb003fc186c00ff013303094017e0836005f83898017e00aa005f826b8017e0026005f84ac8017e086a005f82388017e0826005f82088017e016a005f811d8017e00be007f838c801fe0396007f82a2801fe108a007f831e801fe03ce007f80ce8270a00bf0959002fc004c00bf0241002fc02d400bf0421002fc10a400bf042b002fc1c4c00bf0055002fc134c00bf04d7002fc29a400bf0513002fc1a4c00bf0189002fc1c0400bf02db002fc111c00bf06ab002fc001400bf04f5002fc11cc00bf074b002fc136400bf053f002fc133400bf04c9002fc131400bf005f003fc1ea400ff036d003fc1b0400ff0503003fc0d1400ff0305003fc0dbc00ff0373003fc1cdc00ff04c3003fc12ec00ff0017003fc001c00ff07b1003fc01fc018b01430062c04e4018b04df0062c23c40e49007f8389801fe00aa007f826b801fe02ba007f8202801fe08da007f816d801fe0026007f8223801fe12b2007f8120801fe0876007f8239801fe0816007f811d801fe0886007f80fd801fe0812007f8238801fe0a1a007f8118801fe0452007f8163801fe09a6007f8355801fe14d2007f8289801fe000a007f827a801fe0176007f8349801fe0312007f8380801fe057e007f83a5801fe09b2007f8151801fe0c26007f8099801fe020e007f803f8031601de00c5839280316051200c580e78031611e200c5833b8031609be00c581548031601d60518803fc1c4c00ff0055003fc135c00ff015d003fc101400ff046d003fc0b6c00ff0013003fc111c00ff0959003fc090400ff043b003fc0ac400ff0473003fc102c00ff023b003fc110c00ff04d3003fc29a400ff0513003fc1a4c00ff02a3003fc0abc00ff0071003fc1e2400ff0589003fc1c9400ff045b003fc0a8400ff0289003fc163c00ff02d100bc4017e080a005f82368017e0e26005f816d8017e0026005f82238017e12b2005f81208017e0876005f802a8017e09ae005f82398017e0816005f811d8017e0886005f80fd8017e0812005f82388017e0a1a005f805a8017e0842005f85348017e0a26005f83498017e0546005f83558017e0a7e005f82668017e0992005f802f801fe055e007f803f80316018a00d9833b80366051200d983928036600a600d98039813ea018b04210062c10a4018b042b0062c1c4c018b00550062c134c018b00130062c0afc018b06ab0062c29a4018b05130062c0014018b04f50062c11cc018b074b0062c1364018b06930062c14fc018b04cd0062c1324018b04c50062c0b6c018b02d90062c101c018b04090062c1014018b06af0062c102c018b02a90062c031401b3006f006cc1b0c01b30505006cc0d1c01b30307006cc1fcc01b304c3006cc005c01b30007006cc028401b300bb006cc236401b3055f006cc1cdc01b30613006cc06cc01b301a9006cc041c01b304df006cc283c0d9d) (ReplayFast.packedGroup 4 0x5f83898017e00aa005f82698017e14d2005f82898017e0d26005f80c48017e0e02005f80098017e057e005f84ac8017e086a005f83558017e000a005f827a8017e0546005f85208017e0812005f82038017e080a005f82058017e0ac6005f825a8017e05b6005f816c8017e0d5e005f820c8017e0836005f82158017e0842005f802f8029609ee00a583e280296023e00a5819980296097600a584a680296000e00a5851480296097e00a5819c80296098600a5805080296017600a5839b80296014a00ad8392802b6125200ad809c802b60c2600ad8099802b602d200ee8052c106c014b005f0052c047c014b07130052c0154014b04d70052c1014014b046d0052c0b6c014b00130052c111c014b09590052c0a8c014b00050052c10ac014b04070052c1024014b06af0052c2904014b07c50052c2534014b04190052c28a4014b043b0052c08c4014b04730052c102c014b023b0052c110c014b01fb0052c11c4014b050d0052c0ce4014b0a690052c144c014b072b0052c13ac014b04210052c0ccc014b04290052c0cb4014b04d30052c0624014b06ab0052c1d2c014b04d90052c0b64014b04130052c0a24014b09a90052c0cc4014b0a3f0052c01fc014b06770052c1494014b02af0052c070c014b032f0052c01ec0669007f8520801fe065a007f8534801fe0a26007f8349801fe0e02007f8002801fe08e6007f8355801fe0e96007f826c801fe0352007f80d9801fe065e))
def a8 : List (Nat × Nat) := [(47,0xde06082e4146021), (63,0x7c03041620a8051827812206e02680dc05e021), (98,0xde06e836c17c0b6051828013e098)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a30012c017c004b0a570012c03e4004b06430012c253c004b07250012c04e4004b007f0012c01cc004b02af0012c0704004b004d0012c0a7c004b010d0012c181c004b01330012c030c004b04c30012c12fc004b01370012c04b4004b012b0012c0f7c004b00ad0012c0b64004b03cb0012c21ec004b0025002dc20c400b70961002dc1b3c00b7075f002dc0fbc00b7005b0065c048c019701210065c1c240197089d0065c10040fe100c383558030e0a7e00c382668030e0e2600c384398030e0c2600c3815d8030e019600c380668030e133a00c3826e8030e03f605e88026c04e4009b06ab0026c14fc009b04cd0026c1c4c009b018f0026c21cc009b09730026c04ac009b01330026c246c009b06130026c0aec009b00cb0026c0334009b099d0026c1374009b01fb0026c17a4009b016f0026c0c1c009b03090026c0f7c009b010d0026c0f2c009900738151801ce00260073802a801ce00be0073801a801ce015a00738389801ce09ae00738269801ce12b20073852b801ce14d200738289801ce0d2600738392801ce00fe00738355801ce000a0073827a801ce031200738380801ce0272007384a7801ce01f20073821a801ce08e6007383a5801ce09b20073820a801ce082600738207801ce0812007380f8801ce03e600738288801ce04f20073813a801ce05520073826f801ce083e007382a8801ce010600738242801ce0b120073814f801ce053200738061801ce01b200738039803fe00ea037c806cc28bc031d00c381b68030e06de00c381ef8030e021a00c381e58030e00e207968056c1c4c015b04d70056c0b6c015b04470056c2564015b04350056c11cc015b04150056c104c015b040f0056c102c015b04090056c072c015b08190056c07c4015b02790056c09d4015b041f0056c15440105007f8492801fe1242007f83a38249a006b0713001ac0154006b04d3001ac11cc006b06ab001ac29a4006b074b001ac1364006b0513001ac1a4c006b0a41001ac1024006b0407001ac1014006b040b001ac158c006b04b5001ac11c4006b046f001ac11b4006b04f7001ac1cac006b04bb001ac13ac006b04bf001ac130c006b0035003fc25c400ff0779003fc28fc00ff0725003fc137c00ff09030198400d60e260035802a800d609a600358355800d614d200358289800d6000a0035827a800d60a7e00358520800d6081200358203800d6080a00358205800d60ac60035825a800d609ee0035825d800d6097e00358261800d610e20035839b800d610e600358444800d6099a00358264800d6098a00358260800d6097a0035827c800d6096e0035802f800d60d26003580c4800d60e020035816d800d6002600358223800d612b20035821a800d60e9a00358151800d608e600358236800d600fe0035808f800d605c200358347800d6083a0035813c800d6002e0035838e800d609de003580f7800d603e20035817f800d6047600358120800d6055200358157800d6033600358221800d6087600358198800d6130200358119800d60666003582bb800d60cae003583b0800d6052a0035830b800d602520035801a802b601de00ad84b1802b60e4a00ad82a7826fa00ff0a41003fc102400ff0407003fc101400ff040b003fc158c00ff04b5003fc13dc00ff04bb003fc12fc00ff04c3003fc1aac00ff053f003fc133400ff04c9003fc131400ff04c1003fc12f400ff04f9003fc12dc00ff005f003fc1c4c00ff0055003fc134c00ff0a69003fc144c00ff0693003fc062400ff0701003fc001400ff04f5003fc11cc00ff074b003fc136400ff074d003fc0a8c00ff0959003fc01fc015b03330056c02a4015b0a1f0056c0aa4015b01ad0056c068c015b01a90056c06cc015b06670056c0cb4015b03310056c0cbc015b04df0056c0abc1435007f8389801fe00aa007f8269801fe0d56007f8534801fe0a26007f8002801fe09ea007f829f801fe1482007f8204801fe080e007f8202801fe0816007f82b1801fe096a007f827b801fe0976007f825f801fe0986007f8438801fe0e6e007f8439801fe099a007f8264801fe098a007f8260801fe097a007f827c801fe096e007f802f801fe09ae007f8349801fe0312007f8380801fe05b6007f8009801fe088e007f815f801fe12b2007f821a801fe08e6007f83a5801fe09b2007f83a6801fe0546007f803f802b6067200ad8394802b6093a00ad8120802b60d6e00ad8066802b6129a00ad8197802b6014a00ad817f802b60e4a00ad8496802b6051200ad849d802b6146600ad8196802b603de00ad80f8802b6066200ad826f802b6055200ad81578286a00ff0713003fc15ac00ff0055003fc134c00ff06ab003fc29a400ff0513003fc001400ff04f5003fc14fc00ff0a41003fc102400ff0407003fc101400ff040b003fc158c00ff04b5003fc13dc00ff04bb003fc12fc00ff04c3003fc21c400ff0737003fc21cc00ff04d7003fc1a4c00ff0189003fc1c0400ff02db003fc004c00ff0447003fc0afc00ff0959003fc10d400ff074b003fc11cc00ff04db003fc0a8c00ff046f003fc0acc00ff007f0056c2534015b05b70056c0bfc015b02bd0056c1104015b045f0056c2984015b07090056c1904015b02230056c0294015b05710056c0a240e49007f8389801fe00aa007f826b801fe080a007f8236801fe05b6007f8009801fe088e007f8159801fe0876007f8118801fe0822007f8207801fe13a2007f8269801fe0d56007f8534801fe0a26007f8002801fe09ea007f829f801fe1482007f8204801fe080e007f8205801fe0ac6007f825a801fe09ee007f825d801fe097e007f8261801fe10e2007f839b801fe10e6007f802f801fe0d26007f80c4801fe0e02007f815f801fe12b2007f821a801fe0546007f8357801fe08e6007f8238801fe0476007f80da801fe0886007f8286801fe0f8a007f80fd801fe000e007f8052801fe0e4a007f8144801fe1352007f80f7801fe00fe03308052c130c014b01390052c184c014b01330052c05a401dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c10012c0134004b029f0012c016c004b04c30012c1b0c004b002503604016e0272005b84b98016e026600c28012c1aac004b0a690012c144c004b00050012c13d4004b00130012c0afc004b06930012c0624004b07010012c1c4c004b00550012c135c004b04d30012c00d4004b09590012c0a8c004b005f0012c295c004b07250012c03e4004b046f0012c190c004b094f0012c01fc004b00730012c0abc004b01c10012c0134004b029f0012c04e4004b010d0012c181c004b01330012c030c004b06c50012c1aac004b0a690012c144c004b00050012c13d4004b00130012c0afc004b06930012c0624004b07010012c1c4c004b00550012c135c004b04d30012c11bc004b00350012c2564004b) (ReplayFast.packedGroup 2 0x2706ab0009c29a4002705130009c0014002704f50009c1a4c002702a30009c2564002707130009c11bc002700130012c0afc004b01890012c1c04004b00550012c135c004b04d30012c017c004b00350012c295c004b07250012c03e4004b06430012c253c004b007f0012c02b4004b00730012c0abc004b))))
def a9 : List (Nat × Nat) := [(9,0x6f0304146021), (38,0x7b037819e0ba05b028c13e07f03c81b80c205e02e013c07c016), (63,0x7f033c1820a304f81fc0de04f), (82,0x31a82f014607f03c81b80c205e02e01600a0037), (86,0x6e83041700af051828013e040), (97,0x65d0b003d81bc0cf051825810007903081780b804f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5584208015603ea00558429801560a02005580d68015609be0055827f8015600aa005b824b813c200ab06ab002ac14fc00ab0713002ac21cc00ab0971002ac069400ab01350507400be14d2002f8289800be0d26002f8001800be0e02002f8002800be0046002f84c4800be05aa002f8009800be12b2002f8238800be005e005580e080156136a05748011c29a4004705130011c1a4c004700030011c1c040047042d0011c2564004702d30011c1aac0047074b0011c11cc004704db0011c1484004704350011c1ebc004702d50011c004c004702a30011c1c4c004704710011c102c004704d70011c07c4004704970011c00bc0047000b0011c15d4004701bd04da400460546001181578004600f201f08001c0b54000700130001c2904000707130001c104c000704110001c0b3c000700110001c000c004702af0011c01e4004704d70011c087c004702210011c14cc00470023002ac0cc400ab0075002ac0ccc00ab042103334008e05aa002383558008e0a7e002383898008e08e6002382058008e01f20023824b8008e00a6002384238130a002300130008c1aac00230a690008c144c002300050008c13d4002302a30008c1c4c002304d30008c006c002300190008c0054002300110011c00d40047017d0011c008c00ab043d002ac092c00ab0327002ac0bbc00ab0a4f01874008e0026002383898008e05b6002382398008e08160023801180156088e0055822e8110a004706ab0011c29a4004705130011c0014004704f50011c1c4c004704d30011c0054004700190011c004c004709590011c10d4004702db0011c11cc0047040b0011c008c00ab0443002ac11dc00ab042b002ac07ac00ab00d7045a4008e08ca002381238008e064e0023825980c3a002306ab0008c29a4002305130008c0014002304f50008c1c4c002304d30008c0054002300130008c2564002304350008c0b6c002304730008c102c002304550008c00940023042b0008c11dc002306490008c110c002300a70008c1194002302470008c12cc064d000381678000e05aa000380098000e12b20003821a8000e0d56000385348000e0a26000380028000e09ea000382398000e0e960003826c8000e0d26000383a68000e14820003829f8000e099a000382648000e098a000382608000e097a000382048000e080e000382028000e0816000382b18000e096a000383898000e05b6000380118000e08aa000380128000e08560003823b8000e0c92000382218000e08ca000382598000e0006001182b580046109e001183338004609ee0011827c80046014e001183e180046038a0011825d80046096e00118054800460d1a0011819880046124e0011825f800460552001180d6800460366001180d4800460986001181968004609be0011850d80cba000700130001c1154000704070001c18ec000702470001c000c00210025820380096129606388011c1aac00470a690011c144c004700050011c13d4004701390011c0b3c004702d50011c004c004702c10011c11cc0047074b0011c1364004706930011c0a8c004709590011c14fc004704cd0011c1324004704c50011c1304004707130011c00d4004700230012c135c004b00810012c05f4004b0025002ac015400b704bb002dc12fc00b70505002dc130c00b70873002dc26cc00b70971002dc049c00b70135002dc28ac00b704df002dc0a4400b7095f002dc004400b7052f002dc035c00b7044d002dc22d400b708f5002dc199400b7092f002dc292c00b70295002dc1d840ec5005583558015614d20055828980156000a0055827a801560e260055826b80156002a0055800c801560036005580098015605460055820480156080e00558202801560816005582b18015609720055852a80156096e005582768015609de00558297801560d660055821e8293a004b00130012c0b54004b02cf0012c00d4004b07130012c008c004b04d70012c05f4004b06ab0012c29a4004b05130012c0014004b04f50012c0054004b00190012c0b6c004b04090012c101c004b04050012c102c004b05630012c11cc004b04470012c1174004b04430012c1134004b0025002ac12ec00ab04b9002ac13b400ab04ef002ac10ac0a1d00258239800960816002583898009605b6002582238009600260025822e8009608860025815f8009605aa0025816780096006a002580118009609ae002580be800960d5600258534800960a26002580028009609ea0025800c800960272002581608009612b20025821a800960e9a0025829f80096099a0025826480096098a0025820480096080e0025820280096097e0025828280096098600258086800961112002584388009610e6002584d98009612e20025834f8009602620025805280096019a0025826e800960eaa0025824e800960156002582db80096016e0025805c80096016a002583eb8009607820025845b800960da200258270800960786079c8011c004c004702d50011c0b3c004700350011c1aac00470a690011c144c004700050011c13d4004701390011c0b04004704730011c1d2c004704d90011c1a4c00470a410011c2564004707130011c0b6c0047053f0011c102c004702150011c087c004702210011c0094004704bb0011c12fc004704c30011c211c004708730011c25cc004704970011c04cc0047000b0011c008c00ab02bf002ac117400ab04df002ac246c00ab0291002ac26bc00ab02ff002ac127400ab07d702db400d60e2600358237800d6082a00358208800d60ad600358210800d6036e0035824481422004b00130012c2564004b04350012c1aac004b0a690012c144c004b00050012c13d4004b02a30012c2904004b04090012c101c004b04050012c102c004b05630012c12d4004b07130012c0b6c004b02d90012c11cc004b04b90012c13dc004b04b70012c091c004b04970012c07dc004b04470012c112c004b04770012c148c004b06530012c13b4004b000f0012c005c004b04ef0012c1acc004b00d70012c079c0b45) (ReplayFast.packedGroup 3 0x238011800be000a002f8151800be014e002f8382800be0dea002f80da81bc200470a690011c144c004706930011c000c004707250011c004c004709590011c10d4004700050011c1c4c004704730011c102c004702cf0011c1ebc004704a70011c12a400470989026b4000e0026000381608000e12b20003821a8000e0d56000385348000e0a26000380028000e09ea000383a58000e08e6000383498000e09b60003826c8000e0546000381698000e0a7e000382668000e0992000382628000e0982000382058000e0006002383d78008e0e02002382908008e085a002380088008e0046002f800e800be0102002f84c4800be009e002f808b800be0976002f825f800be0986002f8263800be005e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380098000e0006000b83928002e0512000b80118002e09ae000b84a28002e049a000b82538002e088e000a8011c256400470a690011c144c004706930011c000c004707250011c0a24004700130011c10d4004700050011c1c4c004702db0011c11cc0047040b0011c008c005f02490017c12a4005f04470017c11dc005f00d70017c10ac1169) (ReplayFast.packedGroup 1 0x385348000e0a26000383498000e0546000384ac8000e0e260003816d8000e08e6000382058000e086a))))
def a10 : List (Nat × Nat) := [(1,0x304146021), (8,0x2000c105e02e007e021), (18,0x3f81f00d6060828c130097), (26,0x3f81f00df06082dc146096)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5980ae801660972005985318016609760059821d8016606460059825f80166045a0059835b80166013a005982618016606320059839b8016607e60059802a801660886005984ce80166095e00598105801660452005981638016600b2005f80b68017e0a0a005f81ec8017e00b6005f802f801ce0a06003f801f8236a00bf03d9002fc1aac00bf0a69002fc144c00bf0005002fc13d400bf001d002fc1c4c00bf0003002fc135400bf0693002fc1c6400bf0a4b002fc1c9400bf098d002fc044c0f35005b83558016e0a7e005b82668016e0992005b82628016e0a0a005b83898016e0006005b826a8016e14d2005b82898016e0d26005b80358016e110a005b838c81c9200b30013002cc1c4c00b30003002cc135400b30005002cc23d400b30405002cc11b400b30023002cc0b6c00b302a3002cc057400b30a63002cc10ec00b3022d002cc11cc00b3040b002cc015400b30443002cc082c00b3046f002cc101c00b304af002cc08a400b302c7002cc1aac00b30a69002cc144c00b304f5002cc005400b30959002cc1adc00b30319002cc0fcc00b30409002cc158c00b304ef002cc12e400b304bb002cc12fc00b304c3002cc134400b30323002cc02fc00b302d9002cc027c00b306d3002cc007400b3074b002cc136400b30693002cc1d3400b3053f002cc133400b304c9002cc131400b3058b002cc163400b30187002cc0abc00b3031f002cc016400b70149002dc0c5c00b70905002dc0f8400b70629002dc236c00b704df002dc18d40a050059815780166058e0059825f801660986005983558016614d20059828980166000a0059827a80166003a0059838980166000600598268801660e9a00598151801660a7e0059826680166099200598262801660b46005982d0801660552005980cc80166052e005982818016611b6005984528016607a20810802ac004c00ab02a3002ac110400ab016f03104013e0046004f83558013e14d2004f82898013e000a004f827a8013e0036004f81518013e12b2004f83898013e05b6004f82398013e08e2004f82368013e0816004f82028013e0872004f82068013e0bc6004f82f88013e14ce004f81508013e0302004f82218013e02de004f80178013e05d2004f8027801560876005581098015600aa005982f9801660836005982eb801660b8200598138818f200ab06ab002ac29a400ab0513002ac001400ab04f5002ac1a4c00ab0023002ac256400ab02a3002ac10e400ab040d002ac299c00ab0735002ac1c0400ab001b002ac11cc00ab040b002ac110c00ab016f002ac00bc00ab06b3002ac12dc00ab04b9002ac12ec00ab04bf002ac130c00ab053f002ac133400ab05f1002ac0a8400ab0181002ac0ba400ab004f002ac137400ab00cd002ac178c00ab0405002ac11b400ab0713002ac0b6c00ab043b002ac055c00ab0211002ac084c00ab0a6b002ac21c400ab069f002ac0fb400ab03e5002ac007400ab0003002ac135400ab0407002ac05fc00ab0587002ac262c00ab0981002ac0b2c00ab055f002ac0f2c00ab0063002ac015400b30059002dc026c00b70119002dc022400b7060b002dc0aa400b7069d002dc263400b702c3043e401560e26005580018015609aa00558534801560a26005583498015612b200558168801560246005582b9801560e4a00558142801560e32005582e581b62009f06ab0027c11cc009f040b0027c008c009f09590027c0a8c009f04390027c1034009f0a670027c110c009f0a690027c14fc009f07130027c144c009f00050027c13d4009f001b0027c05bc009f002f0027c1acc009f04b70027c12e4009f04bb0027c12fc009f04c30027c21c4009f069f0027c000c009f04d10027c1cdc009f03ed0027c1a4c009f07350027c1c04009f001d0027c004c009f04d50027c1334009f04c90027c1314009f046f0027c0ac4009f01fb0027c1f34009f02330027c1d54009f055f0027c17a4009f05a70027c02ac009f00d10027c018c009f06430027c0a54009f014f0027c2924009f07190027c0b8c009f01250027c140c009f08c30027c039c10c9002f8206800be12b2002f8389800be05b6002f8236800be080a002f8514800be0876002f80a5800be046605a68011c1aac00470a690011c144c004700050011c13d40047001d0011c0054004700190011c006c004700030011c0a8c00470a410011c2564004707130011c0b6c004702d90011c14fc004704090011c101c004704050011c102c004705630011c07dc004701f90011c111c004704450011c112c004704490011c211c004707390011c130c004704bf0011c12ec004704b90011c12dc004704ed0011c13bc004706b30011c10e4004707ab0011c178c004706e90011c262c004702a10011c0604004702970011c054c004706c30011c10bc004706c50011c27ac004706cf0011c19c4004703cb0011c1b34004700630011c0fb4004700950011c026c0047083b0011c0164004702c50011c0b440b81001383898004e00060013826a8004e0d56001385348004e0a26001380028004e09ea001385208004e12b20013816d8004e05b20013829f8004e0812001382038004e080a001382058004e0ac6001382388004e00160013800d8004e00320013800a8004e0026002380fb8008e03f2002382238008e0892002384238008e0e72002382618008e049a0023825f8008e09760023825c8008e096e002382768008e09de002383598008e0872002383d58008e0f6a002380c08008e136a06948009c000c0027000b0009c1c4c002704d50009c0014002702a30009c2564002702db0009c11cc0027046d0009c102c002704050009c129c002704970009c1c14002706f50009c1bc4002704390009c103400270a290009c10ec0027014b0009c004c004705f10011c1194004705b10011c11340047045502d34004e08ba001383248004e0b62001382268169a001707130005c135400170a410005c1aac0017053f0005c11cc0017040b0005c1b1c001703370005c211c092d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c5002cc130400b304bd002cc006c00b307c9002cc1b4400b3001d002cc135400b30473002cc1d2c00b304d9002cc1a4c00b3074d002cc249400b302a7002cc0fcc00b3003f002cc140c00b30719002cc292c00b304df002cc248400b308d1002cc261c00b30795002cc022400b30755002cc03c400b30105002cc1dbc1185004f80118013e0d56004f85348013e0a26004f80028013e09ea004f800e8013e002a004f80098013e0e26004f80018013e09aa004f82688013e0e9a004f81518013e12b2004f829f8013e099a004f82648013e098a004f816d8013e05b2004f82048013e080e004f82028013e0816004f82b18013e08e6004f82378013e08da004f80278016611ea00598277801660da6) (ReplayFast.packedGroup 2 0xb30a69002cc144c00b3046d002cc1aac00b3053f002cc1c4c00b30005002cc13d400b30019002cc102400b30407002cc101400b3040b002cc158c00b304ed002cc12e400b304bb002cc12fc00b304c3002cc223400b304eb002cc000c00b304d1002cc21cc00b304cd002cc132400b3))))
def a11 : List (Nat × Nat) := [(5,0x6f8300146040), (9,0x37c146021), (17,0x6a828c082021), (23,0x6b83501460a004e826412c091), (31,0x1974b000c0051820008203e01c00bc05a012), (39,0x1b80a304f8264082021), (42,0x35c14609f04e026411c021), (44,0x51827c13004101f00e005a021), (45,0x17e416c0a304f810407e021)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b000ec17c4003b0185000ec006c003b08e3000ec0abc003b0469000ec1bd4003b0713000ec000c003b04d5000ec1014003b046d000ec0b6c003b0a29000ec10ec003b0231000ec052c003b0989000ec004c003b056b000ec1094003b0771000ec07f4003b09a903334006e1482001b800a8006e000a001b83788006e0dea001b83828006e12b2001b821c8006e0546001b82398006e0816001b80118006e0032001b82218006e0476001b83ba8006e02a6001b81978006e081a001b85148006e0672001b82048006e080e001b82028006e0ac6001b825a8006e09ee001b825d8006e097e001b82618006e14d2001b82898006e0d26001b84c48006e0e02001b81f28006e0d56001b829f8006e099a001b82648006e098a001b82608006e097a001b827c8006e096e001b82368006e0e56001b82758006e09ea001b800e8006e0e26001b80018006e09aa001b83a58006e09b2001b83a68006e007e001b84c38006e0a06001b831a8137a00330713000cc000c003304d1000cc1aac00330a69000cc144c00330005000cc13d40033053f000cc290400330409000cc101c00330405000cc102c00330563000cc12d400330015000cc13dc003304bb000cc12fc003304c3000cc21c400330737000cc1bd4003304d5000cc11b400330023000cc0b6c00330959000cc0a8c003306f1000cc1c140033040d000cc28a40033043b000cc08c40033014b000cc1a4c00330989000cc1c04003303e5000cc007400330013000cc00bc00330a27000cc07ec00330233000cc0a7c00330171000cc1c94003305a9000cc0ccc00330971000cc0434003302c3000cc01ac00330797000cc0f3c112100158011800560d5600158534800560a26001580028005609ea0015800d800560026001583898005600060015826a8005609a200158239800560e960015826c800560d26001583a6800560546001584ac800560a7e00158266800560992001582628005605b60015816c8005608de001582368005608160015820280056009e0015800a8006614ba0019847a800660e060019808b800660d6600198397800660886001982068006604820019838080066096e001982758006602de0019821d8006605da001981f2800660972001983e68006603f6001981198006601460019825d800660abe0019802d800660b4e001982f480066097e001980a780066059a00198321800660e3200198390800660a060019837f800660ec20019827d80066147e0019848e8006611260019802b8185a002b004f000ac008c002b0713000ac000c002b04d5000ac0a8c002b0473000ac102c002b015d000ac005400330a61000cc110c0033016f000cc00bc00a9001583898005600060015826a8005602ba00158027800560046001583558005614d20015828980056000a0015827a80056003a0015800a800660032005980098016609a200598239801660e960059826c801660d26005981518016612b20059829f80166099a0059826480166098a005982608016608120059820380166080a00598205801660ac6005982388016608de0059820980166081e0059845a8016609da0059848a8016600e60059821c8016604820059825c801660886005982868016604620059803a80166061a0059825d8016603f60059845e8016601760059825f801660452005981f080166058e0059802f8016600b200798280801e6133600798445801e602a60079826f801e60c8e00798293801e6058a007980cf801e60f2a007982ec801e607da00798390813ea00bf06ab002fc29a400bf0513002fc001400bf04f5002fc006400bf0409002fc101c00bf0405002fc102c00bf0563002fc13b400bf04b9002fc12ec00bf0473002fc008c00bf0713002fc000c00bf04d5002fc0a8c00bf004f002fc004c00bf0915002fc110c00bf02af002fc016c00bf017302c64013e0046004f83558013e14d2004f82898013e000a004f827a8013e0032004f800d8013e0026004f83898013e0006004f826a8013e0546004f829f8013e099a004f82648013e098a004f82608013e097a004f82048013e080e004f82028013e0816004f82b18013e08e6004f80278017e116a005f82768017e0f92005f825c8017e02ba005f825d8017e00e6005f803a8017e117a005f81f08017e00be00798157801e600b6007982c6801e60b12007980b9801e603060442803ac1c4c00eb049d003ac1aac00eb0a69003ac144c00eb0005003ac13d400eb0019003ac102400eb0407003ac101400eb040b003ac158c00eb04ed003ac12e400eb04bb003ac12fc00eb04c3003ac256400eb08b5003ac10e400eb053f003ac133400eb04c9003ac131400eb04c1003ac12f400eb001b003ac1f2400eb06d1003ac008c00eb001d003ac000c00eb04d5003ac1a4c00eb074d003ac0a8c00eb02db003ac11b400eb0411003ac103c00eb014d003ac21e400eb07d3003ac069c00eb01a1003ac1c0400eb08c1003ac140c00eb03e5003ac00fc00eb02af003ac01b400eb0065003ac1c9400eb0979027d401ce0d560073829f801ce099a00738264801ce098a00738260801ce097a00738534801ce0a2600738002801ce09ea0073800d801ce0032007383e4801ce116a00738011801ce0e2600738001801ce09aa00738151801ce05b600738236801ce080a0073821d801ce045a0a74802fc29a400bf0513002fc11b400bf06ab002fc14fc00bf0713002fc001400bf04f5002fc006400bf0409002fc101c00bf0405002fc102c00bf0563002fc013c00bf04ed002fc12e400bf04bb002fc12fc00bf04c3002fc223400bf04eb002fc000c00bf04d1002fc21cc00bf0959002fc22d400bf0439002fc133400bf04c9002fc131400bf04c1002fc12f400bf001b002fc1f2400bf001d002fc005400bf0473002fc1d2c00bf04d9002fc1a4c00bf02a3002fc104c00bf040f002fc016400bf0501002fc266c00bf088b002fc054c00bf04df002fc14b400bf0647002fc1c9c00bf0707002fc0b1400bf08b7002fc0fb40f29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2383a68008e06e2002384528008e00260023826a8008e08de002382038008e0546002384ac8008e14820023819b8008e08e6002382058008e108e002382218008e0032002380028008e0fb2002383e58008e02ba002385318008e095e002382028008e08da0023816d8008e0876002381058008e045a002381148008e058e0023835b8008e06be002381cc8008e111a002382898008e0d26002383a58008e08e2002383928008e0bb2002384988008e125e034a800ec1c4c003b0003000ec1344003b06ab000ec29a4003b0513000ec0014003b04f5000ec14fc003b0015000ec1b1c003b0871000ec1cdc003b0873000ec2904003b0337000ec1354003b0473000ec1d2c003b04d9000ec1a4c003b0719000ec292c003b0725000ec137c003b06dd000ec2844003b013303094006e1482001b80018006e002a001b819b8006e0e26001b826a8006e12b2001b82038006e0812001b82028006e0d5e001b82058006e055e001b83528006e071a001b849b8006e00e2001b83f28006e0e3203a4800cc10e40033040d053340056000a00158151800561482001584ac8005608e6001582058005600460015800a800660e0a0019837880066087200198206800660032001b82218006e0476001b82f88006e030a001b819a8006e0036001d800e8013e00c60332800ec11cc003b040b000ec008c003b0019000ec110c003b0005000ec0054003b06f1000ec0a8c003b0705000ec1034003b0959000ec10e4003b) (ReplayFast.packedGroup 1 0x2383898008e0006002382688008e0d560023829f8008e002a002383638008e1112002382668008e09920023827e8008e097e0023825d8008e09720023825b8008e14d2))))
def a12 : List (Nat × Nat) := [(10,0x28c082021), (12,0x1fa0db050027c13a099), (13,0x1b60a304c80fc06e021), (14,0x15e0a304881b80b805801f00ec06e021), (17,0x3f81ac0ae051826406e021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30b0011c005c004707cb0011c05740047000f0011c0c84004706c70011c211c004700130011c1a4c004702a30011c2564004704730011c11c40047046f0011c102c004704090011c0e34004707210011c0604004705e10011c162c004705890011c1fac004704430011c1164004704530011c116c004701d30011c1eb40047050d0011c08c4004702290011c1764004700230020c1c04008304750020c09440083028b02e44008e14d2002383898008e0d560023829f8008e00060023800a8008e0d8e002384238008e10e2002382728008e12b2002382898008e000a0023827a8008e0012002381858008e001e002381908008e071a002382f08008e09d2002382668008e09920023800b8008e0f96002381518008e14820023819b8008e0302002383f58008e0736002380688008e00260023826a8008e02ba002382c48008e055e002383908008e1252002383498008e0e4a002382688008e0e6e002384398008e0272002380778008e0266091a8004c1c4c001300030004c1344001306ab0004c29a4001305130004c0014001304f50004c14fc001300150004c1b1c001308710004c1cdc001308470004c2904001303370004c004c001304d50004c1a4c001302a30004c2564001304cd0004c13240013046f0004c0024004704410011c05bc004700230020c1f2c008307d90020c10e40083040d0020c1cd4008307010020c0104009f038d0027c1c84009f01810027c1d74009f07250027c17c4009f02af0027c0744009f09710027c04e4009f00ef0027c0afc009f06430027c04cc018500418534801060a260041834980106001200418220801060e2600418355801060a7e0041800180106002a0041836380106108e0041852080106066e0041800280106099a00418264801060046004183e5801060fb20041839a801060e0200418206801060e9a0041827e80106097e0041825d8010609720041825b80106111200418268801060e3a004180b78010609ea00418438801060e6e0041823680106111a004182758010609aa00418239801060e960041826c801060546004184ac8010605b60041820480106080e00418202801060a9e004180208013e0446004f80b08013e0432004f81b88013e147e004f849b8013e12ba004f84ad8013e0252004f80818013e01de004f85168013e074a004f82488013e050a004f84d78013e0466004f83988013e0b4e004f8104818aa008300030020c0014008306ab0020c14fc008304cd0020c1324008300150020c008c008307cb0020c1f64008300090020c1104008309590020c11c4008304090020c0104009f02410027c1eb4009f050d00274010612b20041800180106000a00418355801060a7e004182668010609920041800a801060046004183e5801060fb20041821c80106001200418220801060546004183898010605b600418238801060812004183ba8010600820055810681432008309590020c000c008300050020c1aac0083053f0020c1334008304c90020c0054008300230020c1f2c008307d90020c10e4008302a30020c1dd400830a410020c0cdc008300130020c00240083016f0020c1634008304410020c1c4c008306c70020c211c008304d50020c0b6c008304710020c11b4008304050020c013c0083043b0020c29ac008302110020c010400ab044f002ac08a400ab027f031e4013e0546004f85208013e0006004f800a8013e066e004f80098013e0012004f80b78013e0b1a004f82208013e0e26004f83558013e0a7e004f83638013e108e004f80028013e099a004f82648013e0046004f83e58013e0fb2004f839a8013e081a004f826a8013e05b6004f82378013e0f9a004f80fd8013e0466004f82d38013e0bd2004f81018013e0c86004f8140808a2008309590020c000c008300050020c1aac0083053f0020c1334008304c90020c0054008300230020c1f2c008307d90020c10e4008302a30020c1dd400830a410020c0cdc008300130020c00240083016f0020c1634008304410020c1c4c008306c70020c211c008307350020c1034008304d50020c0b6c0083049d0020c084c008302110020c29ac008305c10020c15cc0083044f0020c106c008302290020c26040083027d0020c17b40083025b02ee4008e1482002380018008e002a0023819b8008e0012002380b78008e0e26002383558008e0a7e002383638008e108e0023826a8008e0546002380ae8008e005e00548004c1c4c001306ab0004c14fc001300030004c0054001306c70004c211c00130a410004c0cdc001304cd0004c1324001304fd0004c004c001304d50004c0014001302a30004c2564001302db0004c11cc001304710004c11bc0013046d0004c1054001304110004c102c001304070004c1014001304430004c0064001307d90004c1f2c0013015d0004c298400130a630004c10ec001304af0004c08b40013020b0004c08a40013001b0004c0e34001300090011c0dfc004708b10011c1f6c004704250011c05b4004701b70011c075c004705d90011c162c004705090011c094c0047028b0011c11ac0ae5001b813781d5a001304730004c102c001307130004c1aac0013053f0004c000c001300150004c1b1c001308470004c110c0013001b0004c1024001304070004c1014001305630004c1334001304c90004c13f4001304bf0004c12ec001304b90004c2564001302a30004c2904001303370004c0064001304ef0004c0014001307d90004c1f2c0013046d0004c0b6c001304d50004c057400130a630004c10ec001306b70004c0d7c001303f70004c004c0013046f0004c12bc0013020b0004c08b4001302290004c0b1c00130a690004c144c001304f50004c2674001303990004c032400130a610004c0024004704b70011c2224004704d10011c1d2c004704d90011c1a4c0047074d0011c153c004703cb0011c0074004703710011c1d7c004708a50011c008c0083026b0020c0964008305c30020c137c008302a10020c0104009f07230027c018400b9) (ReplayFast.packedGroup 3 0x74b0020c136400830a4b0020c2114008304df0020c1b74008302a90020c067c008301a10020c2844008301790020c0d7c0083034b0020c049c0f01001d8011800760006001d800a8007606fe001d8534800760a26001d8349800760e4a001d8038800760d56001d829f80076099a001d826480076000a001d827a800760012001d818580076002e001d83e5800761252001d8389800760a9e001d8007800760642001d8003800761482001d819b800760546001d84ac800760322001d82f6800760fd6001d800e8010601a2039a8011c2904004700030011c0054004703370011c1c4c004704d50011c1aac0047053f0011c1334004704c90011c29a4004705130011c0014004704f50011c00240047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3370020c1c4c008304d50020c1aac0083053f0020c1334008304c90020c29a4008305130020c0014008304f50020c00240083030b0020c005c008307cb0020c0574008305890020c0a84008300230020c1a4c008307250020c01c4008306c70020c21c40083069f0020c048c008309290020c0f74008300070020c1344008307370020c11cc0083) (ReplayFast.packedGroup 0 0x20c004c008302a30020c2904008300030020c00540083))))
def a13 : List (Nat × Nat) := [(4,0x28c132021), (13,0x3f41bc0dc06d832817609f), (14,0x3f817e0b6051825c0b6021), (17,0x28c074021), (32,0x3f81ae0be057828c06e021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f800a8013e1482004f819b8013e02e6004f81bf8013e0a7e004f83898013e0d8e004f84388013e0d3e004f80118013e0012004f81858013e000e004f82688013e0e6e004f84398013e0eaa004f80bc8013e01a2004f80928013e1236004f84618013e023a056e800ec000c003b0015000ec2904003b0337000ec0104003b0173000ec0dfc003b0459000ec29a4003b0513000ec1a4c003b0031000ec1c04003b06ab000ec14fc003b0713000ec1b1c003b0871000ec1a7c003b0441000ec008c003b054f000ec1354003b04cd000ec1324003b0005000ec13d4003b0009000ec0c2c003b0017000ec1f2c003b015d000ec2564003b000f000ec0c84003b0439000ec13f4003b04bf000ec12ec003b04b9000ec12dc003b04d1000ec1cdc003b0873000ec2234003b0889000ec004c003b0473000ec1d2c003b04d9000ec1d34003b02a3000ec11c4003b0413000ec103c003b0409000ec1624003b07eb000ec0abc003b001d0027c1eb4009f039b0027c1434009f07190027c08c4009f00d10027c08a4009f03710027c0b1c009f0a650027c2294009f04df0027c050c009f09230027c246c009f035f0027c041c009f01530027c149c009f02a905164010614820041800180106002a0041819b801060e260041826a801060d560041829f80106099a004182648010614d20041828980106000a0041827a8010600120041818580106002e004183e58010602ba004180078010606420041836380106108e004180098010605460041823980106081600418221801060306004182c5801060b12004180ba8120a006309590018c11d4006307130018c008c0063054f0018c2904006300030018c0054006303370018c1354006306ab0018c14fc006304cd0018c132400630a690018c144c006300050018c13d4006300090018c0c2c006300170018c1f2c0063015d0018c003c006303210018c10e4006300070018c1344006306c70018c21c4006307370018c21cc006300130018c11cc0063074b0018c1364006306930018c0a8c006304710018c11040063069f0018c00c40083058d0020c162c008302af0020c0a84008300410027c1c94009f09290027c18f4009f01230027c013c00a3034b0028c014400ab05bd002ac170400ab02d7002ac0a2c00ab02c5002ac05e400ab04df002ac03b40aa5005180208014614820051800180146002a0051819b80146054600518009801460e260051826a801460d560051829f80146099a005182648014614d20051828980146000a0051827a8014600120051818580146002e005183e58014602ba00518018801460b16005182c680146088200518011801460a9e00518007801460642005184ac8014608e200518204801460482005180c5801460f5a00518286801460462005180fd801460ee600518294801460452005180cc817b2009f00230027c1aac009f053f0027c1c4c009f00030027c0054009f06c70027c21c4009f0a690027c1a7c009f05130027c1a4c009f00410027c1c94009f01230027c153c009f04710027c1104009f063d0027c1334009f04c90027c0014009f04f50027c0024009f030b0027c005c009f07cb0027c24a4009f02a30027c2904009f03370027c004c009f04d50027c0574009f00310027c1634009f02af0027c162c009f09590027c11d4009f000f0027c0c84009f04390027c1344009f07370027c21cc009f04730027c1d2c009f04d90027c1054009f040f0027c1024009f090d0027c10c4009f08af0027c137c009f06dd0027c107c009f02c30027c020c009f05530027c0b140b81004180188010612b20041823a8010614820041800180106002a0041819b801060e260041826a801060d560041829f80106099a004182648010614d20041828980106000a0041827a8010600120041818580106002e004183e58010602ba004180078010606420041821c801060d8e00418423801060026004181518010605b60041823680106080a004181418010604d2004184d28010608760041851480106045a004180aa8010613420041820c801061232004182d0801061282004180ca8171a006309590018c11d4006300230018c2904006300030018c0054006303370018c1c4c006304d50018c1aac0063053f0018c1334006304c90018c29a4006305130018c0014006304f50018c00240063030b0018c005c006307cb0018c05740063000f0018c0c840063046d0018c1b1c0063088d0018c13ac006304d10018c11cc0063074b0018c1364006302a30018c0b6c006302d90018c05cc006304530018c116c0063037f0018c00c4008309510020c1c64008302830020c0dc4008305c50020c172400830a3f0020c1064008304310020c28a40083034b0020c1eb40083039b0020c01ec008302310020c08240083035f0020c054c0b4100318001800c6002a00318520800c6066e003180b9800c606fe0031814f800c60d560031829f800c60e2600318363800c610e200318534800c60d3e00318011800c60a9e0031826a800c6099a00318264800c60a2600318002800c609ea00318004800c606160031800b800c60f96003180ae800c612b200318007800c606420031821c800c6002600318349800c605460031816c800c6082600318207800c60e4a00318494800c6024600318038800c6003a003182c4800c6054200318020800c606e2003180188013e1116004f84c88013e121a004f81af8013e0736004f803d80d2a006307130018c000c006304d10018c1aac0063053f0018c0054006306c70018c2224006304cd0018c1324006304fd0018c12fc006304bb0018c12e4006304b70018c29a40063074d0018c2294006300230018c0dfc006305130018c1a4c006307250018c01c4006300050018c13d4006300090018c0c2c006300170018c1f2c006309290018c0f74006303cb0018c153c006308710018c1cdc006308730018c11cc0063074b0018c1364006304df0018c1b7400630a110018c288c0063012b0018c04b4006300510018c00c40a85) (ReplayFast.packedGroup 3 0x4f838c8013e009e0051812c80146050a05928027c0104009f00310027c2904009f00030027c0054009f03370027c1c4c009f04d50027c1aac009f053f0027c1334009f04c90027c29a4009f05130027c0014009f04f50027c0024009f030b0027c005c009f07cb0027c0574009f000f0027c0c84009f06c70027c211c009f04730027c1d2c009f04d90027c1a4c009f02a30027c2564009f02db0027c11bc009f046d0027c1014009f04df0027c013c00a302b10028c10ec00a305850028c28a400a3022d0028c1adc00a304190028c246400a306ad02e64013e14d2004f82898013e0d26004f80208013e0062004f83808013e0d56004f80028013e09ea004f80a18013e003a004f81508013e0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f5000ec005c003b07cb000ec1c4c003b04d1000ec1b1c003b0871000ec1cdc003b0a41000ec0cdc003b029f000ec05cc003b037f000ec0f2c003b001d0027c1c94009f09290027c01c4009f01390027c04340f2d001d8520800760006001d800a80076066e001d800e8013e0322004f80208013e08b6004f80098013e0e26004f826a8013e12b2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3000ec0024003b030b000ec29a4003b0513000ec1a4c003b0041000ec00c4003b0701000ec0fac003b0023000ec1aac003b053f000ec1334003b04c9000ec0014003b) (ReplayFast.packedGroup 0 0xec0054003b))))))
def a14 : List (Nat × Nat) := [(14,0x28c12e021), (24,0x7c835c146021), (32,0x358146021)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cd000ac0abc002b0003000ac2564002b046f000ac18d4002b0015000bc095c002f05bd000bc11d4002f0643000bc071c002f0013000bc1bdc002f07dd000bc1284002f0097000bc04bc002f0607000bc1c94002f02fd000bc0dec002f08a701ab40056129e001580018005612b2001582e0800560ae60015823a8005605ae00158148800560026001583ee8005609420015804b80056025e00158303800560e4a0015817e8005606f60015845380d5a0027094f0009c000c0027039d0009c1b1c002703a50009c27fc0745000783898001e05b20007816d8001e03ee0007824e8001e12b2000782398001e0816000782048001e080a000780ac8001e0af6000780038004e0032001382218004e02de002e8003c1024000f04050003c1c4c000f049d0003c0564000f057b0003c05ac000f015d0003c102c000f04730003c0b64000f02db0003c07dc000f04970003c08c4000f09590003c11c4000f00090003c1104000f01fb0003c1434000f02290003c001c00270013000ac0984002b025f000ac098c002b05a9000ac114c002b058b000ac0604002b018b000ac21dc0ae5001381188004e02ba001380ac8004e02d6001380038004e0816001382398004e0e260013816c8004e05b6001380fb8004e092e001382048004e080a0013824e8004e0af6001380048004e03f6001382388004e0882001382868004e0452001384ac8004e0872001382378004e08da001382ec8004e0af2001380d08004e0332001382c48004e1056001380c08004e0316001382d48004e10ee001382c18004e08ea05c08003c102c000f04730003c1c4c000f02d90003c0b6c000f01f70003c125c000f04090003c1014000f049d0003c15ec000f00090003c07ec000f04710003c1104000f050d0003c08a4000f02270003c2564000f047b0003c10e4000f02970003c11b4000f07210003c0964000f05790003c001c002702dd0009c0a24002701cf0009c295c002705890009c106c0027018b02eb4001e0816000782398001e0e260007816c8001e05b6000780fb8001e092e000780fd8001e0812000782388001e093a000782208001e0a1a000781148001e04b20007838c8001e0822000782078001e0b9a000783e98001e000e001383878004e073a001381cf8004e028603a28003c102c000f04730003c1c4c000f02d90003c0b6c000f01f70003c125c000f01fb0003c1024000f04710003c1274000f04410003c1434000f02290003c0964000f07190003c0b1c000f02270003c0ae4000f02a90003c0ac4000f00030003c003c000f09950003c001c002706930009c144c002709770009c132c002707530009c0354002700d10009c131c002704c30009c1b1c002706c50009c1b040027006503164001e081e000782088001e0e32000782058001e08e6000783898001e05b20007816d8001e03ee0007824b8001e03f6000782048001e08e20007824e8001e0882000782868001e04520007812c8001e0b9a000783e98001e000e07008007c000c001f03a70007c0d94001f03110007c0e74001f03b50007c0f8c0ef50009823980026081600098221800260306000982c5800260b12000980ba8120a000f07130003c1344000f07190003c0aa4000f040b0003c11cc000f02d90003c0b6c000f01f70003c125c000f049d0003c000c000f04710003c1024000f04410003c07ec000f050d0003c08a4000f02c70003c0964000f05cd0003c001c001302c30004c0024001f038d0007c0d74001f038f0007c0e54001f03e503bd400260e260009826880026132a000980018002608e6000980028002607ca000981f680026010a000980828002602360009832c8002609360009826c8137a000f04110003c103c000f05a90003c146c000f082b0003c106c000f027d0003c09fc1385000583898001609a200058355800160a7e000582668001609920005827e800160736000581af80016073e000583af800160a3e0005807980016020205ae8001c2904000706ab0001c14fc000704cd0001c1324000707130001c0b6c000704730001c11c40007046d0001c1024000702a30001c29a4000705130001c1d2c0007074d0001c1a4c000704d90001c0014000704f50001c000c000f04d10003c1354000f00130003c0054000f06c70003c13f4000f03370003c2224000f088d0003c21cc000f04bf0003c13ac000f04bb0003c12e4000f04b70003c0024000f030b0003c005c000f07cb0003c0574000f00230003c153c000f00410003c1104000f00310003c1c04000f001d0003c1634000f02af0003c001c001f07190007c0764001f03710007c0dfc001f0a3f0007c2294001f000f0027c0ac4009f049d0027c08c4009f01fb0027c1d54009f050d0027c08a4009f02810027c2994009f05e90027c137c009f02070027c20f4009f01430027c248c009f05a10027c056406bd000f85208003e0006000f800a8003e066e000f83898003e09aa000f83558003e0a7e000f82668003e0992000f85348003e0a26000f80028003e09ea000f80048003e0616000f800b8003e0f96000f80ae8003e001e004f81908013e0d8e004f84238013e0546004f816d8013e08da004f82038013e080a004f821d8013e045a004f80aa8013e1232004f82d08013e02a205468003c2904000f00030003c0054000f03370003c0a8c000f00130003c1c4c000f04d50003c1aac000f053f0003c1334000f04c90003c29a4000f05130003c0014000f04f50003c0024000f030b0003c005c000f07cb0003c0574000f001d0003c162c000f02a10003c1634000f02af0003c1a4c000f00410003c00c4000f07010003c1b1c000f08710003c1a7c000f04410003c008c000f054f0003c2564000f000f0003c0c84000f04390003c001c009f04d10027c1cdc009f08730027c211c009f02db0027c11c4009f046d0027c1014009f07250027c24a4009f063d0027c048c009f01390027c03bc009f01790027c04cc009f02b10027c184c009f043b0027c0afc009f01550027c152c0d29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1782368005e0bb2001782bc8005e108a001780e98005e055e001780c88005e03960017843b8005e0fbe0017800b800761386001d82e08007605ae001d815f80076001e001d84ca800760932001d8316800760266001d836380076071a001d81cf80076074a001d850880dfa002f094f000bc2564002f0439000bc000c002f041d000bc11d4002f076d000bc004c002f02bf000bc1bdc002f000f000bc26540c5900158163800560882001584ac80056081200158202800560af60015821c8005602ba001582388005608de00158236800560b1a001582c5800560bd2001580c0800560316001581408005610ee0015800a8005e0bb2001782bc8005e03ae001782e08005e08ea0642800ac253c002b) (ReplayFast.packedGroup 2 0xc6000600318017800c601be0031824c800c612d60031805d800c60986003181d5800c6113203ac8017c008c005f004d0017c1c94005f02fd0017c0dec005f08a701ab4008e06aa0023846e80de2003b028b02e44005e129e001781638005e12b20017821c8005e0006001782388005e08de))))
def a15 : List (Nat × Nat) := [(1,0x146021), (2,0x7803301800ae056028c10006e02000ec06000c), (3,0x6783241620a3050027c12208d), (4,0xde06b03501460a004f827413008e), (7,0x7803801980c0056028c130080037018009e030), (9,0xfe07c03801800a3037013c08003e), (10,0xef07003781b00d7067833018c0ac054028c14009f04b024411a04f), (11,0x1fc0f007783801b40cf06602d81600ac054028c13e09d04c025c12204f), (14,0x3f41f20f607a03c41d00d8), (17,0x12e07c02b81500a303c013c07c030), (23,0x9703f81f00f606f033c1740b605702a014609f03701840bc05c02780f8060016), (24,0xfe07c03d81bc0cf06602e816c0ae054028c13e08003701840bc05c02780f8060016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x713000ac1344002b0471000ac11bc002b05d9000ac0b1c002b02d9000ac0b6c002b01f7000ac1274002b0003000ac2564002b06ab000ac14fc002b04cd000ac1324002b04c5000ac1304002b0409000ac101c002b0405000ac102c002b0563000ac12d4002b0473000ac271c002b0483000ac022c002b0441000ac025c002b0099000ac0414002b05b7000ac18fc002b002f000ac1624002b027d000ac09fc002b05bd000ac11d4002b070f000ac123c002b02fb000ac1f8c002b0389000ac20bc002b08a701bb400160e260005816d8001602ba0005811880016000e000582d18001603fe0005814a8001605b2000580fb80016107a0005811780016093a000582368001610f2000582fc8001608160005823980016092e0005814b800160006000584ac8001608e20005820480016080a000582bd80016087200058004800160882000582868001604520005811380016058e0005800a80016053e000580b980016002e0005838c800160e420005812c800160af2000580028015600aa005982c480166055e005980e78016604fe005980208016600b6005983ef8016613860059832680166132a005984e28016608ea005980268128200ab0297002ac256400ab0409002ac101400ab057b002ac10e400ab029f002ac1c8400ab0005002ac11c400ab046d002ac15e400ab0003002ac064400ab018b002ac175c00ab041b002ac11d400ab085b002ac1f7c00ab0059002ac010400ab0055002ec016c00bb070d02504016e0e26005b816c8016e0736005b81af8016e06e2005b81c68016e0696005b803d80dfa00b30721002cc220c00b3095101bf40156012e00558047801560fbe005580018015600820055801180156132a0055801d80156009a0055838780c2a000b00030002c2564000b06ab0002c14fc000b04cd0002c1324000b02d70002c0a24000b02830002c1f7c000b000f0002c2654000b0005002ac21fc00ab004d025040016000a038c8026c000c009b008f0026c025c009b01050026c008c009b003b0026c0c04009b0a130189400ee019e05e48018c11cc00630a3b0018c0bec006303890018c20bc114d002f8203800be0812002f8202800be0d5e002f81c1800be0f76002f81c7800be069e002f800f8201a002f0713000bc0b64002f02db000bc07dc002f040b000bc11cc002f0497000bc0574002f0007000bc17e4002f0409000bc1014002f049d000bc15ec002f0009000bc20f4002f046d000bc21e4002f022f000bc08c4002f05a3000bc07fc002f0471000bc1104002f050d000bc08a4002f0227000bc0054002f045b000bc05cc002f029f000bc0b1c002f0959000bc10e4002f0209000bc005c005f06350017c00bc006305890018c06040063018b0018c21dc00630031001dc17040077025702de400c6129e00318205800c608e600318389800c605b20031816d800c603ee0031824b800c6093a00318001800c612b20031823a800c6009a0031816b800c605220031802a800c6008200318009800c60fba00318250800c60062003b804b800ee01c2003b81fd800ee0046003b84b5800ee0d92003b80c7800ee007603ac802ac1aac00ab053f002ac133400ab04c9002ac220c00ab04fd002ac014c0749004d84ac8013608ea004d820d801360e26004d816c8013605b6004d80fb80136093a004d8355801360a7e004d8266801360992004d82ce8013603ea004d816280136009e004d8050801360d92004d801d801361106004d827e8013600a603a4801dc253c00770003001dc010400770013001dc02ec007706f7001dc1f74007704a1001dc18b400770097001dc0384007700d1001dc008c0077096b001dc139c0077018f001dc1c940d25002f8389800be093a002f8003800be02ba002f82fc800be05b6002f8236800be05b2002f80fb800be10f2002f841e800be045e002f8204800be080a002f82bd800be0816002f8239800be092e002f8004800be0882002f8118800be0b46002f80ff800be08e2002f8286800be0452002f8113800be002a002f80b9800be002e002f84ac800be0872002f8104800be0322002f8017800ee083a003b83b6800ee04f2003b813d81672005f07130017c1274005f040b0017c11cc005f02d90017c0b6c005f01f70017c125c005f015d0017c001c005f083d0017c11b4005f08790017c08bc005f02310017c168c005f01ff0017c17e4005f04090017c1014005f057b0017c0024005f04710017c1104005f050d0017c08a4005f02270017c0054005f01910017c0abc005f01730017c005c005f06350017c253c005f045b0017c0a7c005f02c70017c0ae4005f09590017c10e4005f02090017c0a54005f00030017c0074005f002f001dc17c40077029d001dc00ec009b01c10026c1a84009b00130026c0b44009b06f70026c271c009b07dd0026c1284009b008f0026c04bc009b05fb0026c18140629003b84ac800ee10ee003b8532800ee052205bc8017c0abc005f094f0017c2564005f04090017c1014005f07130017c1274005f057b0017c10e4005f040b0017c11cc005f02d90017c0b6c005f01f70017c125c005f02970017c101c005f06af0017c1054005f040f0017c0afc005f018d0017c107c005f05df0017c02d4005f01dd0017c1674005f02c50017c0104005f004f0017c0134005f00510017c00ec005f002f002ac1be40f7d003b8203800ee0812003b8202800ee0d5e003b83dc800ee027203548017c00f4005f002f001dc00e40077003b002ac1f5400ab065101be40146080e0051820480146080a005183578014608160051837d81fa2009f04070027c1024009f04050027c1abc009f03830027c1eec009f038f0027c0d3c009f078501b0401360816004d823980136092e004d8001801360e26004d816d8013605b2004d8050801360176004d8364801360932004d8071801360c12004d80558013609ce004d84ba801360d26004d802681c92008307130020c0b64008303a70020c0d94008303750020c0e4c008303530020c01ec070d) (ReplayFast.packedGroup 3 0x3000ac2564002b06ab000ac11fc002b0015000bc1634002f058b000bc1884002f027d000bc09fc002f01d9000bc1184002f02bd000bc16f4002f09c7000bc0b2c002f0475000bc022c002f070f000bc025c002f0099000bc0414002f011b000bc008c002f00170018c187c006308f70018c25dc006304c30018c13d4006304bf0018c1b04006309950018c00c40d990017804c8005e0e1e001783898005e09a2001780018005e002e004d8017801360efa03b4800ac1c4c002b04d1000ac11c4002b046f000ac1764002b02c7000ac1274002b0003000ac2564002b029f000ac0054009b064f0026c1c3c009b04a10026c005c009b03a70026c1df40769001784ca80132002b029f000ac11fc002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fd0018c0e6c0063030b0018c0dc40063038d0018c0bd4006303210018c131c006308890018c2234006304bf0018c0f1c006300d30018c0fc4006304cb0018c12ec006305f70018c12e4006300370018c12dc006308a504ad4005e0e26001782a78005e03aa0978800ac1c4c002b04d1000ac11c4002b046f000ac1764002b02c7000ac1274002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x713000ac1344002b0471000ac11bc002b05d9000ac005c002b02c7000ac1274002b0003000ac1aac002b053f000ac1334002b04c9000ac00540063039d0018c1b1c0063) (ReplayFast.packedGroup 0 0x2b))))))
def a16 : List (Nat × Nat) := [(2,0x6783241580a3050027c12208d), (10,0x1e00ef07403801bc0c906002f01600ae054028c14009f04e026011c06c01f00c0018008), (11,0xff05e02ec14609f), (23,0x26c0cc05d02d815c0a80518130082016), (29,0x4600f2061010006402c008), (32,0x3801980ba05b02b81580a805181b80c003e), (39,0x1980ba05b02b81580a805181b80d804c), (40,0x3f81f00e0056028c10202c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f805a8016200bb0413002ec104400bb01a3002ec056c0b69005983898016609aa0059826b8016613c2005982088016608da0059824e8016605b60059816c8016603ee005982078016613a20059802d801660006005984898016600b209f0802dc0f8c00b703e1002dc271c00b7084f0180401660e260059826b8016612260059826a8016613c2005982388016608da0059824e801660af2005982088016605b60059816c8016603ee005982078016613a200598385801660dda005984ac80166086a0059800180166124a005980468016601c20059800a80166129e0059849080166132a005984f18016613be0059824c8016613b20059815f8016601f2005981468016608ea05d6800ac1c4c002b04d7000ac000c002b06ab000ac14fc002b0363000ac1a0c002b0351000ac0e44002b03c904074001e0e26000780028001e09ae000783768001e08de000782388001e0946000782088001e08da0007824e8001e05b60007816c8001e03ee000782078001e09aa000784e88001e12b20007821a8001e052e000781588001e0006000783558001e0a7e000782098001e0812000782028001e0af6000780d48001e0afa000781628001e00aa0007800a8001e000e0059836580166064e00598424801660d06005981d98016606a2005981d88016607ea005980508016601ea005984b3801660eb2005981f08016610420556800ac1c4c002b04d7000ac1bb4002b0411000ac11b4002b049d000ac0b6c002b02d9000ac07dc002b040f000ac1354002b09d1000ac2564002b0435000ac000c002b03a7000ac0dd4002b03b5000ac0d4c002b03b9000ac27dc002b0967000ac0f84002b09f3000ac01b413e9000784928001e1242000784a78001e0dda000782088001e08da000783898001e093a0007816d8001e05b2000780fb8001e081e000784e88001e0006000782028001e132a0007800a8001e09320007830a8001e132e000784cc8001e0576000782fe8001e01fa000780828001e02060007802c8001e000e005b831b8016e0062005b851881232000f09590003c10d4000f04110003c11b4000f07130003c1274000f02db0003c0b64000f01f70003c103c000f09d10003c016c000f09250003c2484000f06ab0003c14fc000f04cd0003c1324000f04c50003c1304000f04bd0003c1024000f04070003c1014000f040b0003c158c000f014b0003c10ac000f084f0003c1654000f029d0003c001c00bb02f1002ec1b4c00bb0325002ec0c6c00bb065d002ec028c00bb0069002ec22940ed1000780018001e0d560007829f8001e099a000782648001e098a000781fa8001e000e005d83a880176105203ac802dc0c5c00b708d500034016607c6005984e380166109e0036800ac1aac002b053f000ac1334002b04c9000ac1314002b04c1000ac1024002b0407000ac1014002b040b000ac158c002b04b5000ac041c002b0015002cc01f400b303e1002cc17f40fc500558209801560822005580ad816d2002b0107000ac1aac002b053f000ac1334002b04c9000ac1314002b04c1000ac12f4002b0407000ac1024002b0405000ac1abc002b040b000ac005400ab07ff002ac0c6c00ab08ff0456400c600060031801b800c6019e0614800ac2564002b0435000ac0384002b0107000ac001c002b089f000ac01dc0bf9000781fa8001e0006000784338001e12ce09e88002c0a5c000b07130002c0b64000b02db0002c07dc000b049d0002c000c000b09590002c11cc000b046d0002c104c000b040f0002c102c000b02310002c125c000b015d0002c001c000b05f90002c20f4000b05a30002c21e4000b022f0002c0a54000b0005000ac10dc002b088b000ac054c002b090f000ac15f4002b02c7000ac0b14002b00150018c1c64006308450018c074c006301d70018c0abc006301cb0018c13440063094f0018c00c400ab039d002ac1b1c00ab039b002ac0e3400ab039f002ac0e9400ab0321002ac0dfc00ab06dd002ac189400ab01330508400c60e2600318268800c6129e00318001800c60d560031829f800c6099a00318264800c6098a00318260800c6097a00318203800c6081200318202800c60d5e00318205800c60dda0031823f800c6138e00318043800c6011e00318070800c6006e00318018801560542005582c580156053e005582fd801561472005581e380156132a0055848d801560ffe00558192801561332077c8018c0384006300370018c0244006307130018c1344006300030018c00c400ab0685002ac0ca400ab0995002ac2664123500378001800de0d560037829f800de099a00378264800de098a00378260800de097a00378188800de061a00378189800de0c4a07c08018c0244006300030018c1c4c006302d90018c00c4006f0311001bc0c34006f08210189400c60e2600318268800c600060031801b800c60d0a003184ca80ca2002b0713000ac0b6c002b015d000ac08c4002b05a3000ac0824002b01ff000ac0a54002b02d9000ac07dc002b083d000ac08bc002b049d000ac11b4002b0879000ac17e4002b040b000ac11cc002b0497000ac2564002b0471000ac11bc002b0409000ac1764002b0017000ac0054006302890018c073c006306770018c1624006302dd0018c18fc0063046901134005608e200158237800560bb20015800b80056058e0015838980056093a001580018005612b20015820480056080e001582688005613260015800a800c6055e003182c4800c60b1a00318150800c60c7e0031814f800c608820031831c800c60c9e003180188015608fe0055838780156009a005581f180156006e0055804280156132a00558048801560d0a03288026c0c24009b00650182400de000600378355800de0a7e00378266800de099200378262800de09820037825e800de080e00378204800de080a00378357800de0816003781f1800de010a00378048800de020a00378342800de0bfa07fe8018c000c0063039d0018c0c2c0063039f0018c0e8c0063003b0018c03ec1459) (ReplayFast.packedGroup 3 0x9d10003c016c000f02970003c000c000f09590003c11c4000f046f0003c1024000f04050003c001c00bf095f002fc292c00bf0909002fc23ac00bf0291002fc15ec00bf07dd002fc176c00bf00b5002fc23a400bf0599002fc278400bf0913002fc0a6400bf0165002fc0b0c00bf0251002fc081400bf0577002fc1bdc00bf048d002fc03e400bf09fd002fc005400bf008d002fc23ec00bf094f002fc038400bf005f0030c033c00c300bb030a4017e06ea005f81dc8017e01ee0040802ec1c4c00bb02d9002ec0b6c00bb01f7002ec256400bb0473002ec102c00bb054d002ec0a4c10d1000783898001e000a0007826a8001e08de000782388001e09460007802e8001e052e000780038017e02a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d90030c1aac00c302bf0030c0fec00c300e90030c0b4400c308ef0030c131c00c309ed0030c1cdc0995005f84758017e0b26005f84748017e0b32005f81668017e0532005f81618017e0b72005f8067827f2000f07130003c0014000f04d50003c0174000f04d70003c1044000f046d0003c1274000f02db0003c0b64000f01f70003c103c000f) (ReplayFast.packedGroup 0 0xc300e10030c257c00c309590030c0a2400c300030030c1c4c00c3))))
def a17 : List (Nat × Nat) := [(2,0x33c1920a3050027c12208d), (3,0x3f81920a3050027c12208d), (10,0x19c0ba05702b01500a3040013807000c), (24,0xb003c01c00cc051827013008003c81840bc050), (27,0x2c00f0070033014609c04c02000bc018), (38,0x2e815c0a304c010407e018), (42,0x1dc0b0057828c13e091), (44,0x7f03c01c00ce06482e815c0ac051827c12200c), (45,0x1820a8051827c082039), (46,0x1c20c9060828c13e091), (47,0x2f010007f83e01e20ee06f035017c0ba05b02c015c0ac054028c14009804882000f2061), (48,0xa083fc1e20c906082f81740ae051828013a08003701840ba04f02080f8078030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430021c1cac0087046d0021c1024008704070021c10140087040b0021c158c008704b50021c13dc008704bb0021c12fc008704c30021c131c008704cb0021c144c008704eb0021c0cc4008706b90021c1a4c008704db0021c1c4c008702d90021c0b6c008702b10021c1ca4008700a10021c028c008706ab0021c14fc008704cd0021c1324008704c50021c1304008704bd0021c13e4008704b70021c0bcc0087049d0021c2564008702d30021c1abc008704710021c11bc008704d70021c0cec008707650021c176c008700430038c01b400e308a50038c289400e301290038c26cc00e303410038c148400e309d50038c050400e3013f0038c0cf400e308030038c24240fc100698520801a6081200698203801a6080a00698205801a60ac60069825a801a6000a0069827b801a609760069825f801a6098600698263801a6099600698289801a60e260069816c801a605b600698158801a60e5200698050801a603ee0069824e801a6000600698355801a60a7e00698266801a6099200698262801a608da00698208801a6081e00698023801a600be006984e8801a613ca00698030801a612be00698481801a6065a0069819e801a6065e00698198801a6007a00698034801c609ae0071819d801c6135a0071839b801c613a6007184eb8221200d30a410034c001400d304110034c11b400d307130034c127400d302db0034c0b6400d301f70034c103c00d300470034c017c00d309d10034c0cb400d309030034c0cc400d3095f0034c0cbc00d3003d0034c279400d303410034c0fa400d304090034c101400d3057b0034c242400d309590034c0a1400d308eb0034c101c00d3040b0034c158c00d304b50034c13dc00d306ab0034c14fc00d304cd0034c132400d304730034c129c00d302590034c23b400d306550034c166400d302990034c059400d303350034c0b0c00d302050034c217c00d305770034c207400d301c904a44017e12b2005f81428017e1482005f82048017e080e005f82028017e0816005f82b18017e096a005f827b8017e0976005f825f8017e0986005f83898017e05b2005f816d8017e0562005f83948017e0146005f83558017e0a7e005f82668017e0992005f82628017e0982005f825e8017e09f2005f825b8017e05e6005f80fb8017e0006005f82398017e0826005f82078017e09a2005f826a8017e066e005f82538017e04b2005f831a8017e0cbe005f81988017e065a005f846c8017e114a005f80218017e07c2005f802f801a6144a0069804b801a6011600698156801a607e60069844580cba00bf0959002fc0abc00bf08e3002fc09b40b21004785208011e0e56004782368011e0812004782038011e080a004782058011e0ac60047825a8011e09ee0047825d8011e097e004782618011e098e004782658011e0a26004782758011e0e260047816c8011e05b6004781588011e0e52004780508011e08e60047819f8011e09b2004780018011e12b2004783578011e0d56004784018011e00be004782688011e09aa004784c28011e066e004783938011e067a004780a38011e0e6e00478023801a6104200698250801a6055e00698031801a6066200698471801a600ca00698219825e200c704130031c104400c7015f0031c09740a65004783898011e09aa004783558011e0a7e004782668011e0992004782628011e008e006384c98018e12a60502802fc102c00bf0a41002fc101c00bf0409002fc101400bf06af002fc11cc00bf0803002fc158c00bf04b5002fc13dc00bf04bb002fc12fc00bf04c3002fc131c00bf04cb002fc1c4c00bf02d9002fc0b6c00bf02b1002fc1ca400bf00a1002fc1cac00bf01f7002fc127400bf046d002fc104400bf040f002fc274400bf09e5002fc0cb400bf0341002fc03ac00bf0061002fc0cf400bf0711002fc017c00c7093b0031c068c00c708cf0031c135c00c7033b0031c012c00c700070031c041c0a3100618239801860816006183d1801860ab209ba802fc102c00bf0a41002fc101c00bf0409002fc101400bf06af002fc11cc00bf0803002fc0cc400bf0045002fc0cfc00bf04d9002fc11c400bf046f002fc1cac00bf046d002fc158c00bf04b5002fc13dc00bf04bb002fc12fc00bf04c3002fc131c00bf04cb002fc144c00bf04eb002fc145400bf0341002fc03ac00bf0713002fc0b6400bf02db002fc028400bf0003002fc1aac00bf053f002fc133400bf04c9002fc131400bf033d002fc1c4400bf0519002fc041400bf0107002fc001c00bf04d3002fc279c00bf04b1002fc23941109000782638001e0996000780018001e0d560007839b825aa000b07130002c0b64000b02db0002c07dc000b049d0002c2564000b04730002c11c4000b046f0002c11b4000b04110002c103c000b040b0002c0014000f04d50003c2744000f0007002fc12a400bf0289002fc073c00bf0a5b002fc017c00c305eb0030c164c00c305910030c09ac00c304430030c114400c3045b0030c115c00c302690030c163400c305830030c059400c3016702d44017e0e26005f80028017e09aa005f80038017e039e005f852d8017e12b2005f81448017e086a005f800b8017e08e6005f82058017e05b2005f816d8017e03ee005f82548017e00ba005f826b8017e0822005f82368017e093a005f82078017e13a2005f802d8017e052e005f82048017e080a005f84af8017e1212005f83138017e0af6005f842d8017e0842005f84418017e00be006181db80186074e006181ba80186075e006180208018609b2006182a080186147e06bc802fc1c4c00bf04d7002fc135400bf0959002fc216c00bf042d002fc123400bf0421002fc220c00bf0411002fc11b400bf049d002fc0b6c00bf02d9002fc07dc00bf040f002fc274400bf095f002fc1f7400bf09e7002fc0a2400bf0003002fc051400bf0015002fc023400bf0095002fc038400bf011b002fc017c00c302c70030c018400c709390031c033c00c703030031c0c1400c703090031c19440601) (ReplayFast.packedGroup 3 0x32d0039c0cc400e7095f0039c0cbc00e7003d0039c0f2400e704090039c101400e7057b0039c242400e709590039c0a4400e700690039c010c00e704730039c0cfc00e704d90039c0d0c00e7072b0039c101c00e7040b0039c158c00e704b50039c13dc00e704bb0039c12fc00e704c30039c131c00e704cb0039c144c00e704eb0039c1ae400e702b10039c1ca400e700a10039c0a5c00e700030039c1aac00e7053f0039c133400e704c90039c0f8400e703f30039c01c400e7085d0039c023400e700950039c04bc00e707ed0039c275400e702c50039c21bc00e707590039c08fc067900718520801c602820071809d801c6067a0071845480d02008704730021c29040087033f0021c13640087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7382b1801ce096a0073827b801ce09760073825f801ce098600738263801ce099600738289801ce09d600738198801ce0d7200738001801ce00e600758269801d614320075850e801d6129e0075819e801d613fe03408039c290400e700050039c104400e7046d0039c1c4c00e7049d0039c0b6c00e702d90039c07dc00e7040f0039c274400e7) (ReplayFast.packedGroup 1 0x738389801ce093a00738484801ce08e600738520801ce000a0073819f801ce09b200738034801ce068600738395801ce08da00738204801ce080e00738202801ce0816))))
def a18 : List (Nat × Nat) := [(2,0x1920a3050027c12208d), (3,0x32e85801f00a304001840a804f), (33,0xfe06703241820ae051827811a029), (35,0x3fc1e00c9051828013c091), (47,0x3fc1e20c9060028c13c091), (48,0x32e83fc1c20d4060828c140091), (49,0x1fe0cf05f02bc146091), (52,0x1fe0c9051828012208d), (56,0x10006a033c1460a004f02040fe041), (57,0xf1064830415c0a3050024411a03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b003ec0f1c00fb006b003ec1e3c00fb03fd0318401e612b20079821a801e6082600798207801e6035205268034c1aac00d3053f0034c133400d304c90034c131400d302af0034c01b400d305030034c068c0d69004383898010e05b20043816d8010e03ee004383d18010e1482004382048010e080e004382028010e0816004382b18010e096a0043827b8010e09760043825f8010e0986004382638010e0996004381588010e0e52004380508010e000a004384ac8010e0d5e004383558010e08e6004382688010e09aa004384c28010e066e004384cf8010e1356004381178010e0686004381a08010e05ae004381478010e0d46004381038010e0e7a004384018010e11ee004382d08010e0216004380af8010e13060043803680cc2000b07130002c0b64000b02db0002c07dc000b02b10002c2904000b09590002c1024000b04070002c1014000b040b0002c158c000b04b50002c1abc000b06ab0002c11cc000b00050021c13dc008707290021c12ec008700a10021c12fc008704c30021c131c008704cb0021c01a4008703430021c010c00f304d1003cc135400f30337003cc1cf400f3004b003cc0cf400f3099f003cc26ac00f3022f003cc0d0400f302d7003cc0a3c00f306a3003cc08d400f30803003cc23dc00f3010b003cc260c00f302af003cc01ac00f3097b01994012e1482004b82048012e080e004b82028012e0816004b82b18012e096a004b827b8012e0976004b825f8012e0986004b82638012e0996004b83898012e05b2004b816d8012e0142004b83558012e09a2004b839e8012e066e004b829f8012e099a004b82648012e098a004b82608012e097a004b827c8012e052e004b80018012e12b2004b83578012e08e6004b82098012e081e004b80a08012e10e6004b80228012e086e004b84458012e02a6004b80ac8012e1006004b83e18012e07ea004b83128012e0e9e004b80708012e07a6004b81e38012e010a004b82768012e0096007983d980cb2008b06ab0022c14fc008b07130022c2904008b04090022c101c008b04050022c102c008b05630022c12d4008b04f70022c12ec008b04bf0022c130c008b04d10022c21cc008b03370022c0504008b09710022c000c008b06af0022c11cc008b032f0022c0fcc008b003f0022c200c008b08d30022c1dec008b00f30022c0f44103d003f8520800fe066e003f80a0800fe0812003f8203800fe080a003f8205800fe0ac6003f825a800fe09ee003f825d800fe097e003f8261800fe098e003f8265800fe0e26003f816c800fe05b6003f8050800fe0d56003f8268800fe0e7a003f826a800fe0a7e003f8266800fe0992003f8262800fe0982003f825e800fe09f2003f825b800fe05e6003f831a800fe0662003f8036800fe007e004580398011611ce004580d880cb200870a410021c0014008700690021c0d0c008704090021c101c008704050021c102c008705630021c12d4008704f70021c12ec008704bf0021c130c008704c70021c1c4c008702d90021c0b6c008702b10021c1ca4008700a10021c07dc0087049d0021c2564008706ab0021c11b4008704110021c103c008704350021c27440087032d0021c010c008b01a30022c011400f30291003cc257c00f30635003cc0cbc00f3057b003cc135c00f30765003cc01e400fb033d003ec01cc00fb02af003ec01ac00fb01f5003ec1084066500798389801e605b20079816d801e603ee00798475801e612b2007984d8801e60dca007984db801e60d46007982a78178200e700490039c000c00e707130039c0b6400e7014104e9401160086004580d1801161482004580028011600d2004581a18011608120045820380116080a00458205801160ac60045825a8011609ee0045825d80116097e0045826180116098e00458265801160e5600458001801160d5e004583898011608e600458401801160d6a004583a080116055e00458022801ce09a60073850c801ce143a007384a7801ce067a007384ff80d02008b0a410022c0014008b04110022c11b4008b07130022c1274008b02db0022c0b64008b01f70022c103c008b09d10022c0cb4008b00430022c068c008b00690022c1ad4008b01c50022c0ccc008b03db0022c06fc008b03350022c0abc008b072b0022c1024008b04070022c1014008b040b0022c158c008b04b50022c13dc008b04bb0022c12fc008b04c30022c131c008b04cb0022c1abc008b04730022c200c008b07410022c0d0c008b02b10022c1ca4008b00a10022c000c008b013f0022c012c008b01e50022c01dc008b09e10022c0cf4008b008d0022c1e8c008b09b10022c0b0413b9004385208010e000a004382088010e08da004383898010e093a0043816d8010e05b2004380fb8010e081e004384e88010e065a004380348010e0686004382048010e080e004382028010e0816004382b18010e096a0043827b8010e09760043825f8010e0986004381588010e0e52004380508010e12b2004383578010e08e6004381988010e0086004581188011600e60045840180116008a0079803a801e600da0079803b801e6067a00798536801e6052609b0803bc131c00ef04cb003bc000c00ef06ab003bc1d64139900758239801d614820075819f801d609b2007581a1801d60e5600758236801d6081200758203801d6080a00758205801d60ac60075825a801d609ee0075825d801d6097e00758261801d6098e00758265801d60a2600758275801d60d72007584ac801d6086a00758389801d605b20075816d801d6014600758355801d60a7e00758266801d6099200758262801d609820075825e801d609f20075825b801d605e600758001801d609a60075850c801d6129e00758452801d6017a0075819e801d6027a0075841c801d61446007580b4801d6055e00758199801d6084200758252801d6051a06668039c290400e700050039c0cc400e700690039c0d0c00e707130039c127400e709590039c0a4400e709090039c01cc00eb02af003ac01b40ced) (ReplayFast.packedGroup 3 0x1f7001ac103c006b0043001ac2744006b032d001ac2864006b0005001ac01e4006b032f001ac0124006b07a3001ac1024006b0407001ac1014006b040b001ac158c006b04b5001ac13dc006b04bb001ac12fc006b04c3001ac26ec006b0a6d001ac1474006b0061001ac0d0c006b033b001ac25c4006b03e1001ac0b04006b0959001ac0a4c006b04c7001ac132c006b02b1001ac1ca4006b00a1001ac000c006b06ab001ac14fc006b04cd001ac1324006b04c5001ac1304006b04bd001ac1abc006b0473001ac14a4006b059f001ac081c006b014b001ac0824006b05ab001ac1f14006b0633001ac192c006b02bf001ac08fc006b04ab001ac00d400fb0341003ec1f0c00fb069f003ec0ccc00fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358236800d6082200358207800d60f4600358021800d613a200358030800d61432003584dd800d6065a003581a1800d614da003581f0800d60676003584b8800d600f200358197800d600920035801a801f60366007d8401801f600d2007d805e801f6027e0842801ac2904006b0411001ac11b4006b0713001ac1274006b02db001ac0b64006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35825a800d609ee0035825d800d6097e00358261800d6056200358394800d6000a00358389800d605b20035816d800d603ee0035824e800d6000600358357800d608e6) (ReplayFast.packedGroup 0 0x358520800d6081200358203800d6080a00358205800d60ac6))))))
def a19 : List (Nat × Nat) := [(2,0xc9051828012208d), (26,0x1c20c9051828013c091), (31,0xf1060028c13c09103f818409a02d), (34,0xc0056028c13c09103f818409a00c), (37,0x60028c13c09104681fc0c204d), (52,0x5f907f03c01820a304881fc08203f), (57,0xa303f81840bc04d02080f805a029), (58,0x3f81820a30500278122071026810006002f), (59,0x32e83f81920c105181fc0e206102a010407c030), (60,0xc1056828c12208c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c30024c01b4009303c90024c0fcc009304bf0024c12840093079b0024c12ec009300930024c0254009300970024c12e40093060f0024c12dc009303ff0024c100c009308df0024c00b411390043816a8010e0e260043826a8010e05b20043816d8010e03ee004380028010e04620043801a8010e02ba004382d08010e040e004381178010e093a004382368010e0a72004380a58010e052a004382948010e0552004382688010e0562004380018010e124a004383558010e0a7e004382038010e0812004382028010e0d5e004384908010e0086004983de80126074e004983a980126069e004983aa801260752004980a080126007a004984ca8012609860049825f801260092006783678019e0792006781f98019e010a006780498019e020a006783078019e0dc6006782fe8019e01ca0067807882272009304070024c1024009304050024c1abc009307bd0024c0aa4009300030024c2564009304370024c191c0093019f0024c0b14009307bb0024c17f40093006d0024c04140941004383898010e09a2004384928010e05aa004384908010e09aa0043816c8010e05b6004380fb8010e000a004381188010e006a004380ae8010e0b42004381038010e045e004380a58010e0a52004381548010e093a004380018010e12b20043802180126073a004981da801260dda0049800780126086e0049832380126033e004981628012606ea0049803681df2008707130021c1344008709250021c0b54008709210021c1354008702d90021c0b6c008701f70021c0014008702310021c00d40087015d0021c1684008702070021c08bc008708ab0021c12740087046d0021c14e40087014b0021c0a54008705290021c0aa40087040b0021c11cc008704970021c000c00870a410021c1aac0087053f0021c1334008704c90021c1314008704c10021c1024008704070021c1014008705630021c12d4008709950021c1b74008700430024c01140093003d0024c011c009303bb0024c0bec009307e30024c0d9c009308c90024c13640093019f0024c1284009304df0024c0ddc0093009704534011e0552004782058011e08e6004783898011e09aa0047824b8011e0006004783558011e0a7e004782668011e0992004782628011e09820047825e8011e05b2004784108011e010a0047824f8011e07aa004781fa8011e07da004784058011e0b1a0047814f8011e008e004982fd801260f82004980c080c22008f00030023c1c4c008f02d90023c036c008f00fb0023c1264008f00af02fe401160006004584ac801160d56004583638011606be0045818580116073e0045826380116086e004583238011609960045816280116104600458083817f2008702d50021c1b74008707130021c1344008709250021c2484008700030021c1aac008700430022c1b1c008b030b0022c0d2c008b039f0022c131c008b0a0f0022c132c008b010704114010e05aa0043836e8010e0e26004382688010e124a004384908010e0006004385208010e0d560043829f8010e099a004382648010e098a004382608010e0812004382038010e080a004382058010e0ac60043825a8010e007a004383bd8010e0fc600438464801ca007b03e3001ec0f84060100358002800d6056200358001800d6148200358204800d6080e00358202800d60816003582b1800d6096a00358389800d605b60035816c800d60d560035829f800d60d5e00358239800d609ee00358394800d6097600358050800d6097e00358261800d6098e00358265800d6006a003d819e800f6007a004382688010e066e004384398010e0e6e00438021801160686004584b88011602820045801f8011610060045802380116065e004580228012611a600498058801260a3e0049808381262008f0a410023c1024008f04070023c1014008f040b0023c158c008f04b50023c13dc008f04bb0023c12fc008f04c30023c1c4c008f04d10023c25c4008f03370023c000c008f09590023c104c008f040f0023c10dc008f06470023c149c008f02c50023c0aa4008f019f0023c1df4008f006d0198400fe1482003f84ac800fe0826003f8207800fe007e004781978011e086e088a8021c00f40087005f0023400f61482003d801a800f6067a003d8204800f6080e003d8202800f60816003d82b1800f6096a003d827b800f60976003d825f800f60986003d8263800f60996003d8389800f605b2003d816d800f60562003d8394800f60142003d8002800f603ee003d824e800f60006003d84ac800f60d5e003d8355800f608e6003d8236800f60822003d8207800f613a2003d803c800f6065a003d8197800f60086003d8294800f600ce003d81a1800f60eb2003d8024800f609ae003d8269800f61252003d850e800f602be003d81a0800f60662003d84ff800f6007a00758157801d600ea007d833b801f6052208028033c001400cf00430033c14a400cf07130033c0b6400cf02db0033c07dc00cf09590033c102400cf04070033c011c00cf02890033c23ac00cf09030033c241c00cf05d50033c082400cf025902cc4012614820049820480126080e00498202801260816004982b180126096a0049827b8012609760049825f80126098600498263801260996004983898012605b20049816d801260142004984ac801260d560049816a801260eb20049803980126055e004980338012600d60049803480126066a00498199801260522004984ab801260842077e8021c2904008700050021c01e40087032f0021c10440087046d0021c1c4c0087049d0021c0b6c008702d90021c07dc0087040f0021c27440087032d0021c00d40087033d0021c1024008704070021c10140087040b0021c158c008704b50021c13dc008704bb0021c12fc008704c30021c131c008704cb0021c0ac4008707290021c1cac008700030021c1abc008704730021c0aa4008701a30021c06cc008703310021c200c008700470021c01d4008707410021c051c008700c70021c0d0c008703e10021c01b41085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7130014c0b64005302db0014c1354005301f70014c08bc005300490014c028c005305410014c1344005308ab0014c102c005304730014c125c005300030014c1aac0053053f0014c1334005304c90014c101c005304090014c1014005306af0014c11b4005300bb0014c00a400cf06c70033c13f400cf035f0033c0c2c00cf03a10033c0bd400cf034b0033c1f9400cf04c70033c12fc00cf08970033c0f9c00cf04d90033c0f2400cf04cb0033c12ec00cf03210033c144c00cf08230033c12e400cf00090033c13ac00cf00dd0033c037c00cf04b70033c183400cf08a50033c20c400cf073f0033c05cc00cf02af02c6400a60e2600298268800a601760029826a800a605b20029816d800a603ee00298117800a6115600298001800a6007a002980148019e010a006782508019e07e60067803680d62005300030014c2564005307130014c0b64005300950014c0384005306150014c1264005302bf0014c02c4005300d30014c02bc005300290033c0c6400cf03030033c10e400cf05e30033c033c00cf066101b4400a612b2002981f9800a61076002982d7800a6062e002981a2800a600520067821c8019e0a5a006780c080d22009307130024c1344009309270024c22ac0093049d0024c0ac4009300030024c0b64009306ab0024c14fc009304070024c1024009304050024c1abc009307bd0024c0e9c009307530024c0bdc0093034f0024c1d54009307bb0024c0d84009301410024c00f40093) (ReplayFast.packedGroup 0 0x53))))
def a20 : List (Nat × Nat) := [(20,0x1e20d8064830015c0ac054028c14009f04c023811808003f8184060008), (26,0xc9051828013c091), (30,0xa80518260082039), (31,0x78830014609e04881fc0c204d), (33,0x3c01920c0051828012207f), (34,0x1e00c0051826011808003701840bc050026810006002c), (35,0x1a80c0058828c14009f04c023810007103701840bc0500268104070008), (36,0x7003241800ae05602a014609803f8130060008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d806e8001a00eb0471003ac102400eb0407003ac143400eb0469003ac110400eb063902c5401b612b2006d821a801b608e2006d8237801b60812006d80e0801b6002e006d8352801b60bb2006d8286808a2006707130019c134c0067092b0019c135c006709590019c11c40067046f0019c10240067006d0019c1764006700f90019c08a400670033003ac143400eb01c10352401b60e26006d8269801b61256006d84ac801b6086a006d800b801b6143e00338019801b60086006d802b801b600da00758037801d606ea007580a180de200db03870036c050c0715005781c98015e028603968021c0ddc008703950021c01bc071100338355800ce0a7e00338266800ce099200338262800ce098200338204800ce080e00338202800ce0816003382b1800ce096a00338389800ce05b200338020800ce0052003380a1800ce0fc6003381bb800ce072a003381c4800ce00f603668014c1c4c005302d90014c0da4005303550014c0e5c0053038b0014c01ec06f10021801a80086000a002183898008605b20021816d8008603ee0021824e8008612b200218355800860a7e002182668008609920021820380086081200218202800860d5e00218236800860816002182688008609aa002181188008602ba00218294800860b420021815480086052a002181038008602960021829c8008604120021811780086004200298014800ce0066004381ce8010e0d8e0043827e8010e0736004381858010e05ea004381d28010e0696004381cf8010e132a004382638010e1112004384388010e097e004381f38010e0e32004383968010e09960043825d8010e0b9a004383f28010e0e6e0043825c8010e054e0043821b8010e096e004380228010e002e004384528010e05ae004380a18010e0d76004381d18010e08ea004383278010e0b92004381bf8010e1062004381668010e00de004383b48010e00ae08928019c1c4c006704d50019c0b64006702db0019c07dc0067022f0019c0aa40067040b0019c11cc006704970019c13440067049d0019c2564006706ab0019c14fc006704cd0019c13240067003d0019c00cc008707190021c17340087092b0021c10dc008706470021c005c008702c50021c010c00db087f0036c011c00db00670036c0b5c00db070f0036c11d400db05c90036c09a400db04430036c245400db026b02de4019e0e26006782688019e1256006780018019e0d560067829f8019e099a006782648019e098a006782608019e0812006782038019e080a006782058019e0ac60067825a8019e08e6006782508019e0efa0067804b8019e01320067817d8019e0fc6006781bb8019e0712006784178229a008f07130023c1344008f03a70023c0ea4008f038f0023c2654008f01470023c0fb40f29004383898010e09a20043826a8010e0e32004384958010e0816004382398010e05b20043816d8010e03ee0043824b8010e093a004380018010e12b2004383278010e03b2004383878010e10160043846b8010e0542004380048010e08fe004380428010e0122004380828010e0072004382fe8010e091e004384ca80e9a007306ab001cc14fc007304cd001cc1324007304c5001cc1304007304bd001cc101c00730409001cc1014007306af001cc11cc0073040b001cc1ff400730801001cc0cac0073099703e8400ce0e2600338268800ce05b20033816d800ce03ee0033824e800ce124a003381dc800ce129e003381d6800ce1242003381de800ce0dda003384ca8011a005300210014c1c4c005304d50014c0b64005302db0014c07dc005300050014c08c4005300350014c0574005305a10014c081c0053022f0014c12740053046d0014c14e40053014b0014c07fc005302950014c14a4005302a90014c102c005304730014c125c005304d10014c101c005304090014c1014005306af0014c292c005301ab0014c00a4006707250019c0efc006702fd0019c0eb4006703150019c1efc006703570019c0e940067036b0019c1a4c006708a10019c1504006700a30019c0f8c006703c90019c0fcc006705130019c132c006704c70019c130c006704bf0019c12ec006704b90019c12dc006708a50019c00ac0067002d0019c024c006700950019c025c0067060d0019c15b4006700330453400b60006002d84ac800b60e26002d8239800b60816002d8204800b6010a002d8045800b60dee002d8157800b600ca002d8489800b6086608248015c1b0c005708330015c1f540057003903d0400a612b200298238800a6081200298142800a604b200298114800a60a1a00298233800a6088200298234800a60b22002982c5800a603b204828010c1c4c004304d50010c0b64004302db0010c07dc004300050010c08c4004300350010c0574004305a10010c081c0043022f0010c08240043049d0010c11b4004305390010c052c004302950010c14a4004302a90010c1344004309590010c1aac0043053f0010c1334004304c90010c101c004304090010c1014004306af0010c102c004300430010c292c004301ab0010c249c004300490010c028c004300210014c0b5c005300290015c0504005701390015c13f40057035f0015c0bd40057034b0015c1f94005703a30015c12fc005704750015c12ec005705970015c12e4005704270015c12dc0057037f0015c014c005708310015c2294005707d50015c00e40c2d0029816b800a605aa00298001800a612b2002981a9800a6073a002981ba800a606ca002981f0800a60dee002981f9800a608ea002983a4800a60b2e00298049800a6084e002983ea80e1a004307130010c0b64004302db0010c1354004301f70010c08bc004300490010c028c004305410010c1344004309270010c22ac004300030010c0a94004300290010c0be4004303b70010c0d4c0043039d0010c0dd4004303650010c0f84004303c90010c01b4004303f30010c12840043079b0010c024c004300950010c183c0043060d0010c15b4004304030010c00840057002b0016c00b40a0d) (ReplayFast.packedGroup 4 0x2782948009e0346002782d08009e03fe002784ac8009e040e002781048009e0c96002780198009e00da002782698009e1256002780a58009e052a002781548009e0006002783558009e0a7e002782668009e0992002782628009e0982002782388009e08de0027803a8009e0452002782ec8009e14ae002780e78009e0556002783c48009e053e00278013800a6008200298014801f6132a007d8040801f600fa008581b38021606060085835f8021600760085807d828ea00fb092b003ec009c00fb0029003ec1aac00fb053f003ec133400fb04c9003ec131400fb04c1003ec102400fb0407003ec101400fb040b003ec158c00fb04b5003ec1c4c00fb02d9003ec01f4010b07e30042c0e54010b007b01c4401f60e26007d816c801f605b6007d8051801f60a82007d8001801f600fa0085828f8021601f60085808180216007609328040c24ac010306ab0040c14fc010304cd0040c1324010304c50040c101c010304090040c1014010306af0040c102c010307fb0040c2854010303590040c0d14010300eb0040c0fbc0103051f0040c03cc0f3d002783898009e05b20027816d8009e0142002784958009e00860027803e8009e004e008181ba802060d82008181ac8020609860081828f80206020e0006803ec1c4c00fb02d9003ec0b6c00fb00a1003ec0e1c00fb06c3003ec0d6c00fb04c3003ec147c00fb010700034009e00de00278013801f60726007d81ae801f60692007d8362801f60cde))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2782088009e08da0027816d8009e05b2002780fb8009e081e002784e88009e00ba002780028009e00f20027826b8009e0462002782058009e08e60027824b8009e02ba) (ReplayFast.packedGroup 0 0x2783898009e093a0027801a8009e0042))))
def a21 : List (Nat × Nat) := [(16,0xc9060028c140091), (19,0x78032416c0a3050024409a040), (21,0x18d016c0ae03901b80c804101800bc05a0290090038010004), (22,0x5001fc0e006a030016e0ae056028c13e04101e00e006002f), (28,0x2380f0070033014609c04c01c008201a), (33,0x3c01740b6057028c0e003f), (35,0xf007003301800ba05181b80d804c02080f8070030), (43,0x3e01c00ba05182040e203a), (51,0xf006002d815c0a805182000d804d02080f8070030), (54,0x7803781a00cf06603181820bb057028c13e08e), (58,0xde066032c16c0a3050027c13008e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9ef0032c016c00cb09590032c10d400cb00030032c1aac00cb053f0032c133400cb04c90032c11cc00cb046f0032c102c00cb04a90032c0a2400cb09e70032c073c00cb00170032c296c00cb087f0032c023400cb009b0032c01ac00cb058d0032c019400df016f0037c110c00df06410037c09ac0b1d006b8237801ae0532006b8240801ae02ba006b82c8801ae0b26006b8168801ae0c82006b822d801ae090a006b8150801ae137a006b81c8801ae072a006b81a4801ae06de006b81be801ae12560a088032c008400cb00350032c073c00cb0a5b0032c256400cb02890032c11cc00cb040b0032c1c4c00cb02d90032c0b6c00cb01f70032c12a400cb001f0032c127400cb04710032c11bc00cb058d0032c01d400cb04830032c116c00cb04590032c164c00cb05eb0032c08c400cb02dd0113400ce12b200338239800ce08e200338237800ce081600338427800ce038e0033807c800ce14b60033846b800ce095200338144800ce088600338135800ce0b22003382b9800ce0bd60033824082452004f001f0013c0084004f048d0013c0014004f00790013c1044004f046d0013c1c4c004f049d0013c0b6c004f02d90013c07dc004f040f0013c2744004f070b0013c00d4004f005d0013c27bc004f09590013c10d4004f02b10013c000c004f06ab0013c14fc004f04070013c1024004f04050013c1abc004f03a70013c0d3c004f07550013c0ea4004f00eb0013c130c004f04bf0013c009c0067084f0019c1084006701c70019c03e40067030d0019c296c006707170019c005c006700cf0019c1eec006702cd0019c0e3c006705b90019c01940067011b04fc4009e0e26002783558009e0a7e002781588009e0eaa002782618009e097e002780028009e00420027803c8009e093a002781b08009e0822002782368009e05b60027816c8009e03ee002782078009e13a2002781a78009e0792002781d48009e0ea60027801a8009e00ba002781d38009e003e002783858009e13de0027802d8009e0006002781c18009e004e003381d6800ce139e00338035800ce13f200338082800ce104e00338300800ce106a0033807882272004f03830013c0d3c004f09590013c10d4004f00030013c101c004f04090013c1014004f06af0013c073c004f00170013c296c004f038f0013c2204004f07bb0013c27e4004f009303fc4007e0822001f82368007e0e26001f824e8007e05b6001f816c8007e03ee001f82078007e0042001f84e88007e006a001f80028007e0536001f84ac8007e080e001f82048007e080a001f83578007e08e6001f82388007e08de001f82058007e09ae001f82698007e0462001f824b8007e02ba001f82948007e0b42001f80d18007e03fe001f81038007e0296001f81048007e0c96001f80368007e0052001f803a8007e004e001f81148007e069e001f83dd8007e071e001f81c18007e0bb2001f800f800ce079600338037800ce14ae003380e7802ca005309590014c287c01f1) (ReplayFast.packedGroup 2 0x6b800f801ae000a006b803c801ae00ba006b821a801ae093a006b8294801ae1286006b80f6801ae0402006b8436828d200cb07130032c0b6400cb02db0032c07dc00cb00350032c008400cb04710032c11b400cb049d0032c001400cb00790032c15e400cb00330032c007c00cb048d0032c104400cb040f0032c274400cb070b0032c017400cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10037c23840d7d006b84ac801ae006a006b8239801ae0816006b8389801ae05b2006b816d801ae03ee006b80a5801ae0042006b8215801ae1202006b8221801ae0032) (ReplayFast.packedGroup 0 0x3))))
def a22 : List (Nat × Nat) := [(0,0x17e816c0ae05602a01460800268104078030010007401c00d), (15,0x1e00c90518280122040), (19,0x3e01e00c9051828012204c), (20,0x3e01820b7051828013e040), (25,0x1f00f007603501820b7051828013e091), (50,0x3fc1f00f0064828c140091), (53,0x3c01920a3050026412208e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1341 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1341 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1341 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1341 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1341 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1341 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1341 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1341 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1341 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1341 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1341 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1341 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1341 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1341 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1341 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1341 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1341 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1341 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1341 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1341 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1341 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1341 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1341 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1341 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1341 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1341 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1341 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1341 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1341 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1341 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1341 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1341 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1341 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1341 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1341 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1341 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1341 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1341 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1341 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1341 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1341 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1341 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1341 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1341 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1341 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1341 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1341 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1341 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1341 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1341 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1341 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1341 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1341 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1341 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1341 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1341 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1341 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1341 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1341 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1341 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1341 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1341 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1341 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1341 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1341 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1341 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1341 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1341 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1341 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1341 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1341 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1341 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1341 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1341 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1341 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1341 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1341 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1341 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1341 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1341 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1341 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1341 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1341 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1341 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1341 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1341 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1341 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1341 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1341 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1341 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1341 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1341 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1341 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1341 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1341 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1341 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1341 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1341 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1341 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1341 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1341 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1341 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1341 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1341 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1341 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1341 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1341 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1341 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1341 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1341 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1341 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1341 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1341 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1341 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1341 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1341 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1341 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1341 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1341 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1341 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1341 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1341 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1341 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1341 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1341 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1341 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1341 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1341 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1341 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1341 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1341 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1341 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1341 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1341 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1341 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1341 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1341 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1341 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1341 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1341 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1341 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1341 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1341 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1341 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1341 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1341 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1341 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 29, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1341 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9437) : outRef i%2≠0 → outRef i/2<1341 ∧ newAt (outRef i/2)=i := by
  by_cases he0_74 : i<4736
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
    · by_cases he37_55 : i<3520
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
        · by_cases he46_50 : i<3200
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
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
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
      · by_cases he55_64 : i<4096
        · by_cases he55_59 : i<3776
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
              · by_cases he62_63 : i<4032
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
        · by_cases he64_69 : i<4416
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
              · by_cases he72_73 : i<4672
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
  · by_cases he74_111 : i<7104
    · by_cases he74_92 : i<5888
      · by_cases he74_83 : i<5312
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
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
        · by_cases he83_87 : i<5568
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
      · by_cases he92_101 : i<6464
        · by_cases he92_96 : i<6144
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
          · by_cases he96_98 : i<6272
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · by_cases he99_100 : i<6400
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
        · by_cases he101_106 : i<6784
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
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
              · by_cases he109_110 : i<7040
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
    · by_cases he111_129 : i<8256
      · by_cases he111_120 : i<7680
        · by_cases he111_115 : i<7360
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
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
        · by_cases he120_124 : i<7936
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
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
      · by_cases he129_138 : i<8832
        · by_cases he129_133 : i<8512
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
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
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9437 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9437 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9437 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9437 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9437 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9437 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9437 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9437 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9437 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9437 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9437 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9437 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9437 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9437 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9437 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9437 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9437 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9437 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9437 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9437 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 61, newAt (1280+i.val)<9437 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1341) : newAt i<9437 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
