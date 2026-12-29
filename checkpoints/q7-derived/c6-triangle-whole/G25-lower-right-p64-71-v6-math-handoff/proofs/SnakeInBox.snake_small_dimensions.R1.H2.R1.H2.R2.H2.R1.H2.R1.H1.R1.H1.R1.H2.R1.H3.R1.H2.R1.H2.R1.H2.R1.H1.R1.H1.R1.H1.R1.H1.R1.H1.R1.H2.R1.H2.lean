import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7fa9fdd7f1c312340c30d39bc30f39d428639c028439b1fe97f71fc6085421333f0d4b0578d430570d407f6dfc50e41fc424a0276249027424842070560736055472b054c7270e68141050025f097838404e830a03180c4030c2f603002530944250092c24a08281f302f00b904cc132 else 0x51c13fc0eb1fe2508d421058c0e903a137980e6031809e01c8029fee7f85fcb2ec4b7344a0b783fda026806dfed7f81fca24cce7c24b520824c8e7b8095fec7f7dfc91c08d511cec7421d00e293cc4e1c386cfec3884e203c7cf1e3856019801dfeb7f79fc83fc439e0e7c3a23512006) else (if page < 3 then 0x579d34057b167a5ae604980fe02d808e0107fd5fe77f45644564d595486522448a913f811dfcf589900b405d0195904f4651f4f4f52096075204e3b38e4e3f38e8e415049ff27f91fce81f0b8b2e70b8d563ca6829a947629c147a5520a6f51e1f7f23508db50208dd16105874ff4589 else (if page < 4 then 0x48bdafc454515445399fa73b9a0568119f46821d59681d9f5680dcde6235d0e7429cc15f4dcb95f45cb467019ce66e59d767599bd6215b986205b9361fd7c26c297c06c198e3607993a64d57b05ebd8e063898dd636d7485d19865619186360a182a60958245ced73a5e997a55e9133a else 0x2e7ca7224e48e41d246e116383b90c78294088416903c9e497cd9f3a77dddab76d1f4e75a5edf751dd497d45cfb7405ea073f9d007a7dee87ba5c417c31c136f5dbd97c3db7a6e05e987bd9f016865a136849a166855e8c6861a177a3da14624984479713294c6dda6700dd5b6e2522d))) else (if page < 7 then (if page < 6 then 0x1dbc66018ec63d184060117c087212d04bb12ac4a812bc49e128c496123447311c44771158454111c44a10dc439109042210403f80fd83e20f803cb11d16fd5bb96dc5b0d6bf5a8969d5a05653591962c587d60e57b95ab565958855e1564554551f520d07e4080f513a04e463560d0d else 0x3df8f7c3e10ef53b84ed73b28ebf3b08e8f37c8deb375cdce3710db436e0d8735accb83244c933188c542ce0b2f2c90b172c30b012bc0aee2bd4abf2ab0a9b2a14a0f281c9fc27c89e827689cc27289d1267498b25cc96225388632168850210883720b4817205081d1f847cf1ef8790) else (if page < 8 then 0x5510663556d54747e88cb38bd1221b80d0c1b5c6da34100e334000e233f8c56035c6d503546d003506cd170c2600948159050813d04d012d03140bd02ec0b205440d283860d459655ba52594564f892df4ba12d64b4d2dc4b292c84b392bb4ae52b14abd2a73f1cfbf3ed8fa43e58f8d else (if page < 9 then 0x1bc9a443478be540f90376bdd7034ca1efd7d11f697da1d1d7ab9f557d19c5c7ab5ba57c75ba47c6db22695df207c21efc6f35d36778dda36b51af17291ae76badc9d5db176b725dae45d59ae05d55ade61997a35ce5743553960c5a296865a156325865617580c7454ed955d55686df else 0x3c58e094cb0a753114c4454ad4c9584161657fd57d550146c0eec5c1595962f013c1024fe56b85a0dde147b9d9f44656ec836a0d9834e0d283460cf833a0cd83320cb832a0c9831e0c600f434e4fe1c210685a537139a5a2419d2764a1ecf48b1dca1bc08f76a346f65c79c525c1c2b0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3c3dcb80ce103a49140d8001c70d22180fb627924c23ac1cb23f0f223c84354343d8ba0a846ec835407106206fe19cc69b13209041a800fc0d240c9344803a3c802220b040da0b302cf0b39c4771402cd220989771697b65d98f3f617801530f00181a906b41aa86a91a9c6af1aa0fe0 else 0x5c048885bf1a970d89a902e8c89973f129357e20d74e7c2583841a515e2178928b087e1de186d5d4992c6498e162fc4d261a14a4c19fddcc037404e1aeca4104e40387db0a6d62e184a72a4bc2131c67d04040376fb5daf11486eb21fc341683d89b631434c5c44b5878917644248b70) else (if page < 13 then 0x734deb463298c8631dd1c205413f074033b019d9db7c60a4222f131128c888d4bf130e0b108a939284ed39419f14d5cccc09b1a023879a8a00f9246052c24e0a006d8013492e3ca8ce534940d004f80d32900a3d3381acb40482a05b8c06d6954695714c0650d583397664355691571d else (if page < 14 then 0xd9c18605c82d30668678065c2b11a3c2bb70bddbd4c799156b65acf62c18b362b9e3375417875ce180a60218d1617d8ce7735dc87711dc65625b2d5fbc1cc6eb9bac5f7d92475e5bea0b95c3170a980f5fc57f95f8d7de62717e170a1c2c75e9d7b77157f37871918644591d6009c87 else 0x5fa58a567c98cb67f92fb4c097cb6da58772f281a567199ff4c7d9b46c81cf56f25f170d140f40670d9d392d903715488403fc67540f46880520a5e0a0826e338c2bd4c8530a03dd4840bb13d449412440d84bea0718cd033882dc0b6c1c40b802f00cf03470d7504941110450cd035b))) else (if page < 17 then (if page < 16 then 0x554d52e1b942c23ea468668dc3210cfd3691ba0e17336868067f027c29ac88c03992433c8ca3314488e96264d1c073cd16069cf241a38e0038641c963352234c00f10038087533340cc22048851c5011f02a8d2b243c6bf02ac9100484e6034c84c61a4c69c0975a8173dd87931940db else 0x21c41d105b4cca184cd2019bd6928379c5e7408cd952b952357c4f282d49db975d42ea6ef9c834c1c2d44bf4e132e4921b1b9889e1bdc6f345293174c2dad24c4d324075027266d40cb099826806c8265063089f54a546e3c60e0b532d57e4cb8fe24fecd7406e02714c3c68223d1527) else (if page < 18 then 0x68f9a3d06d888e079010b3d2dc206d998b423b1d5f52f487a493c730688c9526f0c51647c977e76eda27584859100b552532b089329141f1836c5a806d1a3873acd6f76f805501502483819a3b1d41a3f37ecfd657dc6763361a4b22c054b153c22668c016a160114d6949b825df4a1d else (if page < 19 then 0x662d999686c3e467919911a308c902358a338441ce354cd5208206e91be46fa66c06e74c0c69e62a17bb695000013419cc11e0540290c4e01ae952a73a82bf65e4773729c7946904e496bd419973701a401404e206002b6067418d163db741505a4a68b1d3e38318be1af5c0637fc1ee else 0x8394a3f2fb8bef66208ef5bcd9ed1ad8beb28b596104ada4e664d9c923059e271586cf674d99a68f1994678d987662488966359e519d027d1a5067966599b609f88945760a3e666d2d01b888bb2244bed28a0bd62f5d98f48418a40891d3d133598a663072a1f1ced8223d9906670ce9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x85106f61a7a144851214485121441abc69d2a3214423786ec1a580d7230a144069c69885106978510eca851214467886b41c888dc1f246ed85107071eea1440000694022c6fa67948e308cc6f53da419623846fd678c6f91bf80df02d0eb91f1c6ff0a1823c4a68c371c0869930d8c20 else 0x644d28f851109b02f214463f61443988b0c74f48e223241a367901b310bc5490a0821e30d6144851034c08e614485107b9851214485121448512144656e1445cd214485121440d2e14485107c813da14485119bd851047585101d085101cf023e14485108aa230c08d851214485108cb) else (if page < 3 then 0x85112933a719f663c2144233d0b2851023a851214485121441bc4728851214412299581c0614467bc09485106b367848dd851214485119f4851103423361442068ba522d614485121441c9c2d822e214485119ff85108db851214485121440a108f62b3e144851214485121448512144 else (if page < 4 then 0x67ee144851214408ee144851214485121441c5a14485108c1237e14467d6144851092e03e9ce985119fc206e144851035a85121441c4214467f6144851214485121448510805656a144851198a67c8f7f691a144851070f851090d85121441c521446582144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144232a144851214485108c88512144851214485121448512144851214405661448512144851214485121448512144851214485121448512144058a14485119ed85121448512144851023d85108cc85121441a86144))) else (if page < 7 then (if page < 6 then 0x851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485117448512144689a14406d21448512144851214485121448512144851214485121448510e9d85121448512144851214485121448512144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144) else (if page < 8 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else (if page < 9 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144) else (if page < 13 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else (if page < 14 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144))) else (if page < 17 then (if page < 16 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144) else (if page < 18 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else (if page < 19 then 0x85121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144 else 0x85118ef8512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144851214485121448512144)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4b423f2d08ecb4233b406202d006ed01880b404b880b404a00dda03101680af101680ac01bac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f94847652119d202901380271014809c013880a404e025ce037017809f7017809c00f9c06e029013ee029013801f701780a404f1f08ec7c233f00d805c01f1d08cdb01d807c037d807c03600bb603b00e806fb00e806c017d807c03a01bb201900b8026b80dc02e007ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402f3c05e01f007cf00f803c00f7807c01e0079e01f007802ef00f803c0177807c02200ff804401e0079a02d00e8036680b401a0059a01d0068016d00e803400b6807402200db402200d002cd01680340173403a00d005da01d006802ed0088034017d008803401724052019004d20190088026480a4012005a4032009002c900c802400f48064012007,0xa870a710a5b0a450a1709e909bc098e09610933090608d808ab087e08680852083c080e07e107b407860759072b06fe06d106bb06a5067906630635060805da05ad05800552052404f604c9049b046e0441041303e503b8038a035d0330030402d602a8027a024d022001f301c50197016a013d011100e300b60088005b002d0000) else (0x38814409e04da204f02681268813c08e00fa68476e814409a04bb604f026812e7812408e007aa04902280166812408a005aa04d02481168213ba084de8212fa084b682129a0847e8211da08466800c002080f80780380180083f01b80bc03ffc07e03b01bfe03b01b807ff01d80dc05f3b097cec25b3b08fcec23b3b08cdd81ec07601bbb03d80ec0577603b015806eec0f603f01ddd80fc07601bbb01f80ec05737097cdc23f3708ecdc2333603b00f8070037019009802d6e07701b809edc06e02700bdb80fc06e017b701c80dc02fc4082031014f102080c405bc406202d014c101880b4053c4082031017f101880bc0530406202f014f101880bc05b0406202f016e202f01680a65e12d9784a65e11f9784765e119e206f01880bef015809c01f880bc04e00fc405e02b007e202f015809e5a129,0x9ae098009520924090e08e008b208840856082807fa07e407ce07b807a2078c07760760074a06e606b9068b065e0631061b060505ef05d905c3059405650536050704d804a90493047d0467045103ed03be038f03600331030302d502a70279024b021d01ef01c1019301660150013a0124010e00f800ca009d0070004300160000)) else (if page < 3 then (0x2040fa071030c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdf42837d09ddf425f7d096df42537d08fdf423b7d08cc081f40ea06dfa07b03a8176040fa07b02efd03d816c077f40f606b01dff03e81ec077dc0ce05701bdc42837108cc081c40de069e206f02780bf881bc0ce02fe206f03580be040fa071036fd036813405bf40da065026fd03881b405bf40e206d026fd03881b40cbf40da06b026f10348124053a40ca049014f10348194053a40ce049014f1034819c053c40d2067024d8423f6108ed842335f0acdf02b813c03ffc0be05b00fe102f813c03f0207d0308177e817409a01dfa05d02a8077e81740aa04dfa06102e8077e81840ba04dfa06102e8157e81740b601dfa05d02d8136b2109b20550248067081640aa019c205902a8127081640ae019e205102480478814409a011c205102681278814409e011,0xa2209f309c40995096609370921090b08f508df08c908b3089d08870858082a07fb07cd079f07710743072d071706e806ba068c065e062f060105d305a505770549051b04ed04bf049104630435040703f103db03c503af03810353032502f602c8029a026c023e021001e201b4018601700142011400e600b8008a005c002e0000) else (if page < 4 then (0x5f82ec13603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06fe20b10548247c41820b1054f882c415a091c105882b4123620ad0548247c41620af048f883041620afc105882bc123620af0548246c415e0ad048d882bc15a0a9bb05782ac117d60bb05682aeec15e0ad055f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e10508264123c20a104e82468413a099048f0828413e091c1050827c1234209f04c82476c17609b045ed82ec13e09bbb04f826c117b60bb04e826eec13a09b045db827c12e087d705b826412f6e09904b821edc13e09904be882c412208dd1048823c1139e0af048823ebc13e091047d7824411e0879f048823c10f620ad04882373415a091046e6827412208dad04e824411b9a09104682167412208d042e6824411a08bad04882341173a091046822ec4152091044e482a4122089c904c8244113520990488226a4122089042cc8244112085c9048822410f52091044821e64122089043c081f40e2041,0xbe70bb80b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x9f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e00785002c041f20e1060c041f20f1070c041fe0f9070ff83ec1b60bbf907b835c16ffe0f907b82dfc41de0ed074f883bc19e0aff107783ac19fe20ed07282b7c41da0eb056c041f20f1074fc83a41920a9f907883a4153f20f10748327e41d20e5054fc83a41ce0a9f9074839c1930107083741a301070837c1a3c20df06c8287841be0dd06cf0837c19e09fe106e833413bc20dd06a8276020f90708367e41b20c904cfc83841b2099f90708364193f20e106c8357e41c20d906bf883841a2091f10688324123c20d10648247c41a20cd048f0834419a091e10688334193e20d10678247841a20cf048f0834419e0c9d10678334123b60cd065822f641920c5044ea83341920c580030417c0bc05c02c00810006082f81780b80500103fc17e0bb05bdf82ec16e09fbf05d82dc15ff40be05e02ec1640aa04d5d82ac13603b,0xaec0ad70ac20aad0a980a830a6e0a590a440a2f0a1a0a0509f009db09ab097b094b091c08ed08be088f08600831080207d307a307740745071606e706b806890659062905fa05cb059c056d053e050e04df04b004810452042303f403c5039603670338030902da02ab027c024d021e01ef01c00169011200e300b40085002f0000)))) else (if page < 7 then (if page < 6 then (0x3f813809803f0070031fc0f003f01c0027fc0c003f0100027e60c0020004ff815807e016004ff815007e014004ff813c07e00f004ff813009303f0063f812007e0398043e01e609003c0043f81e009003f01c0021f00f004801e00e0010f307802400e0010f807002400f00600087983801200600087f033812007e0270043f819809003f0130021fc0c004801f8080010f806002400f00400087983001200400087f02b812007e0170043e015c09003c00b8021fc0ac04801f8058010f30560240058010fe05402400fc0280087982a01200280087f02400fc0230087c02400f00230087f027812007e00f0043f813809003f0070021f009c04801e0038010fe04c02400fc0180087c026012007800c0043f812007e009804300126090020004202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026d880c6bc05f5a02dab015d480a69c04f4a025,0xb660b1d0ae10aa50a760a3a09fe09c20986094a090e08c5087c084007f707bb0772072906e00697065b061205c90580054404fb04bf0483044703fe03b5036c032302da029e0262024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3f81800ae03f010005df00c005701e008002ef306002b808002efe07802b00fc0700167f033815807e02700b3f81980ac03f0130059fc0c805601f809002cfe06002b00fc0400167983001580400167f02b815807e01700b3f815007e03980a3f81e00a803f01c0051fc0ce05401f809c028fe06602a00fc04c0147f032015007e02400a3f81800a803f0100051e60c00540100051fc0ae05401f805c028fe05602a00fc02c0147f03c00fc070011ff03000fc040011f98300080023fe05601f8058023fe05401f8050023fe04f01f80e601efe07802780fc07000f7f038013c07e030007bf819c09e03f013803dfc0cc04f01f809801efe06402780fc04800f7f030013c07e020007be018009e03c010003de60c004f010003dfc0ae04f01f805c01efe05602780fc02c00f7f02a013c07e014007bf813c07e011807bf813807e0398073f81e009c03f01c0039fc0e004e01f80c001cfe06702700fc04e00e7f033013807e0260073f819009c03f0120039fc0c004e01f808001cf806002700f004000e79830013804000e7f02b813807e0170073f815809c03f00b0039fc0a804e01f805001cfe04e01f804601cfe04f02700fc01e00e7f02600fc07300c7f03c013007e0380063f81c009803f0180031fc0ce04c01f809c018fe06602600fc04c00c7f032013007e0240063f818009803f0100031f00c004c01e0080018f30600260080018fe05702600fc02e00c7f02b013007e0160063f815009803f00a0031fc09e04c01f803c018,0x1156110d10c41088103f0ff60fad0f640f1b0edf0e960e5a0e110dc80d7f0d360ced0cb10c680c1f0be30ba70b780b3c0b000ac40a7b0a3209e909a00957090e08c50889084007f707ae0772073606ed06a4065b061205c90580053704fb04b20469042003e4039b035f031602cd0284023b01f201a90160012400db009200490000)) else (if page < 8 then (0x5d02c81579804ed815ed8157e80f4077c80dc033c80dc05304072037ea015ea0259402bc8057280b404b6809400b94052025a404a005b4052025ac0475402a005aa01d00af402a005aa01900ae402a005e806402b7009d600f005d600d005c700b801e7007801ee00f003ce009003f802400f2803400b1401200594012005d0048016600798017a01cb7611abff81e007e03981c3f81e00e003f01c00c1fc0f006701f80e004efe07803300fc0700267f03c019007e0380123f818007e0398103e01e60c003c0103f81e00c003f01c0081f00f006001e00e0040f307803000e0040fe07003000fc0600207c03801800780300103cc1c00c00300103f819c0c003f0138081f00ce06001e009c040fe06603000fc04c0207c03301800780260103f81900c003f0120081fc0ae03f01cc05dfc0f005701f80e002efe07002b80fc0600177f033815c07e02700bbf81980ae03f013005dfc0c805701f809002e,0xaef0ace0aba0aa60a920a710a510a310a1009fc09e809d509c209a10981096009400920090d08ec08cb08ac088b086c084d083b081b07fb07da07ba079b077b075d073d071c06fc06de06cc06ba06a2068a064e060505bc0573052a04ee04b20469042003e4039b0352031602cd0284023b01f201a9016d012400db009200490000) else (if page < 9 then (0x4780bc03e010007c034016f206f835019e09f0494b80dc03e01800bc054026b001840bc05c02c01400417003e81d40e206e02e81400617004001c40dc06c0278134061bc0be050027c134096a2049022810c084e106082f81780b80580103e41ea0d5f907a8397dc1e7ea0f3ed07582afb41d60cbef07683afbc1d20e7f207503981c80a2fb06d832f7c1b609bfb06f836f741b609bfb06e836f7c1ae097f206d03581a8092f306df9835fcc1ab7a0bb04ede82ec15b820bd05dfc82e416fe80bc05c02c8148094f504afa82969412b7a095e50568296b414a085a90528216b41520a5d504e82567412a085d504c82566412a0859d04c82566c11a08b8f044821e341120858b042fd03a8157e81d40cbec0e7dc0e7d40e7bc0da06bee069033ef034819f681a40cb5c08e017ee057023f702f815fb81640af740aa015,0x9e3098c094308ec0895083107cd0784074806f206d006ae0699068406620640061e05fc05c0059e057c055a0538051604f404b804a3048e047904570435041303f103a80393037e036903540332031002ee02cc02aa0288026602440222020001de01bc01a7018601650151013d0129010800e700c600a500840063004200210000) else (0x17e8ba20ac0165fa2e882a0051978c6a0c00205d22d3828813c02200f5d22d48288045740b4e0a20116da35783581a805602a6b0343833809dd00e2a0ea07301a80cdcb0e2e0e603371637683900c9c08db20da02d6d835783500a9ac0d0e0cc0265802aa824812001200857e2aa8248025da8e7e0f207801c80e1d00e2e0ea0355540450210014004aa808a043002800da20cba0c802476b07c01e3b51d041e4072e202eb8803ae202db88036ed60fe03f714376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bfd54043021000c004b705702780bc04101b80c005e02000f803bcc190048fe07e03c01c20de06e03401800a08c015409203800c8058011fe0f907b03c81c20df05c024a000f907b03c81d40d8054828be41e40e106d03641253a03d00f807803b015006bf01da0e706602b3b817c0b0057829811dfc0f007783a81cc0ceff07c83d81ca0e105f02ec1700a104980ee000f907b03c41ca0b88f013c07c02000f806802d1e02c815c07c02000f806bbc1620a8053824e3c05e02d80f807602000f805abc144092048823c109e40ef072033c15e0a2bb051027c1360860425e01f00ec04001f00e805802800c,0xe2d0dfb0dc90d970d4b0d190ce70c9b0c690c1d0beb0bb90b870b550b230ad70aa50a590a2709e809a9097709520920090a08f408de08c808a3088b0873085b0843082b081307fb07e307cb07b3079b0783076b07530714068a066805f805a1053e04da0491043a03fe03b5036c02e20298024101ea01ae014a010100b8006f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x3a01760b805682a41480a2049024410c02cf2075039016e0a9053f1015c07601c00c005e026010007c02c00eb802000e206e03401340617c04001f40e806c02e00f2a013003801800a404c02000c805800b3805c022009004001e00a00300126c06f03380f8070037019005b8811e02f010403e01a00cf202d015804401900a8048014006bc04e82681320910465f010007d03d01c40ca03ce204d823c05701c009804001f00d46415008003e81e80d803c01c00c00520260047a03600f807603001680a804801ab882000fa07a03880ec05e02d9601c40ca03b01780b65c0ae03700dc06002f014807c01df40e206e01f00ec06002f01680a404daa0cd05e028013a08cae03700f807803b01800bc05a0240070032300f907b03a017009803c01d407002000c805b761abeaa021009e02f00780127813005e02c00f804001f00c805801c008a803b01a007c03701900c0052026012005a3e09803a00f007003201880a404001900b00527010007d03a016c07602000e80534019a0b005102801320920488238021f808003e81e80e806c01f00f007602a00d5401d00d003c01c00c80600290130090029c80d40660148094044012005001ab80f403e01e00ec06002f015009803400ea804800e0060029013008003a0110070016a010007d03d01c40ca03c01c00c00520268c0420130038014008003201600a004000c004be04b010007d03d01c407803b01780b63807d03900f006e022010007c03a01a00b804801800aac036017807c03b01800b404001f00e80580195803c01800b405402000e806800b5809c03a80f006002d015008003a01a0064bc15803c01800b405402000e80680192c08e02b007803001680a804001d00d0033c81cc0e406682f01760b00568290145e40ed073033415a0a28f82b013803c01800b405402000e80680191d04f01d807c03701900c405e02000f8068033a00cd05482881400920488238119e40f1077839019e0a2b805802a414808f043ee033417809d04d0216e00f004001f40e2068028010405bd40da067032c115c80d4066032008802400a0030012b207203501980c802287808802400a0030013500e805c02c015408803c01c00c8048014be81d007803801900900292903a00f007003201200523e07401e00e006402400a4640e803c01c00c8048014a081d007803801900900291d03a00f007003201200531b17e415c02e,0x1b6a1ae01a971a0c19b5195e18e11872180e17b7174816ff16a81637159f153014cc148214111395134c12c2122a121211c6113c10b2101a0faa0f2d0ea30e190daa0d200c960c0c0b740af60a4409ad093d08b3083507aa072d06e4065905c10551050804bf0476040503c9035a031002c6023c01e5018e013700e0008900320000) else (0x1900a804c022410c0848e02700b804101d808003e01d00cf10126081e204001fe0f905e02a41272e01f00dc06002f01500a401dc408003fc1f20e406c02e0150093e204001e20ee06803001580a802080f005e02d0148083000e804101f00f0070032018009003a0198003c41dc0ec06802a78804101ff4037681a80cc064e046b1e2031408bc408f00f804001f00c80380172e03700f806e03001780a8053fe0fa07c83c81c20be05b824bb01760b0056828812408c043568288124091046821ad30270039698130018b5009c04c0070031760b705802bc14c08e045db82bc152091042f702f81600af055023bb817c0af055029811df40e206801d80e006e02f01680a7801bc0c005f027c13809a04c0258041c409b017c0ae04101346013005802b80e006e02000c8052c00e004001f40c205e02c008003b1804c0160070037010007c0320148003e41e60e805c50413807d01e00e0064030016808003a005e405a02a00dc04401900b80280094103e819407803801900b40297c08e027010007d02d80f007602000ecb807c03701800bc05400e003d540050018009ac41e7abc1e607d02e815803bb80bc050027413408ce203cc1780af05382341159e0be05802bc1540a6a003000e204101f00f0070020f306802f81780bb058028012208b00850417608003e81b009a04101d8074032014aa8085005001aaa02100140060027f03cc19c09e8003e41e60d805bf983041620700170042f811804c02000fa07a02a80f007002000c805a7009e04d02080f006e02000f80740340198f02780bc04101b808003e019007798304123920b0050024411c08cbc05802b41540a404647813c05e01f00ec04001f00e803b401900b005402801300910460212e803cc13c01ee2030417fb80bc0500274134085e200cf880e005702000fc07103000c005e01f,0x152114d81467144413ed13891318126611dc1192116f1130111810f51091102d0fca0f670f1e0ef90ed40e950e3f0e030dba0d710d020c850c3b0bca0b590ae80aab0a2009b1094d08cf086b0839082107d5078c073506ec0688060b0580054e050f04e004a3045a03c2033802c702a5025c021301a20132010000dd0094007e0000)) else (if page < 13 then (0x3c01d20e60720320151f80f007683a81c80ccec05e02c015a0aa0467602f01600ad0520233b01780ad0550290119e40ef0748390157720b703c01000311804c0094040019007801fc015008003e81c40dc06801c00c005a02900447813c05e01d808003e01600755400f804401e0048003c41c20dc06c0280123da8db60da8f827010007d02d80ec04001de2024c040019f9070830417c0bc05c027c0810007d03d015407602000f80778806102a807c03a019c105f02f01700af04e8244081f20e106082f81760b804e81023803b00f807403200c8c02600b003801880a404a02000ccb015807d03280f006002d01571015c07601800bc05202000f80640232e05701c40ce03e01b80c005e02af106782f815e0a6048f10126041c005402000d004101f00f007003001480980492e05700f8076030017809802200be203c419e0af05502478812e03881ac07c03001780a7880ff07c82981272803901a80c803701800b405201200500200097c04001f40e605c01e47807c037010007c034011003c7813c03e010007c02c00d005ce825807a01f00f007603001680900174105d82000fa07102080ec05a015e406a03200dc05202700900280097c09602ec10007d03880f0076030016806f8814104001f40ca03c01800b65807d03580f007603001680938813602c815c0820269402a00700300148098022005c004c010407c038018008003a019007801e8207d03280f007003200a0016f811c07e02ec13808003e81b009a03c01d808003b7c08e03f017609c04001f40b803c01d809404001d96013407803001680a8049b00b8050026412c094e806ed03881bc0c802f9e04e01780b803e01e008003e01d00d00380190007f83ec1f20f207583781a80be04901faaa00bc03e00f0027903841be0d4067824a3809c03e813407802d0100074029e40f1077839015e0a2aa812e05701b80ce03e01d80c005e00e0026002b810006e02080f806002f013008001d5c09e037017807c030017809804001f00b003b880b3c002080f807803801800bc054026010003bc81c20df06a027c1254409f049024411e084,0x183a17f117a8175f171616cd1691165515fe1567150314c4146d144813e413b4135112ee12a4124111de1194112310bf10410fd00f870f640ecd0e5c0e120dae0d710cd90c8f0c2b0bc70b490ad80a6909de097a091608cc086807de077a06d5063005d90590054404ad042203e3039a032902e0025301c90132011c009200490000) else (if page < 14 then (0x9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044700b803c010007403400c8c016007002000c80500111802c00e004001900b005230038010006402c01400447007802000e806802800c8e017007802000e80680291c02e00f004001d00a0032000fb070836c1b00a08003e41ec0f406482e3841820be05682a4081c20be04f826812c08ef406e03601aa0c404a6e02f014009d04d02537017809d04d0250119b80bc050027412808cbc05002741340940464041fc0fc0780380181fc0ef075039819c0aece057027811e08a04362029012808c0440217a01700b00548298111d00b805802a4148088ec06e034019a0c40466502a813408e046022f701a00cd06503101190007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b88003e41ec0e806c02e2f808003e81e80d805ce006c83581a80c804c5c028013209604a02225006801800a404c008fc07003741b40cc04e7e03741b40d406602734016009104702301117c0b005782a814c08ef107703b01d00d00587f037c1b40d6067027a5806c01800b405400c8003841bc0dc06c0282000e106e03601a00a0e806c03401920c40446c02e013209604a0223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910470233401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c02801320940444001fe0f6077037817dbc0be050027c12c08ebe050027c1340960476f02f814009f04d023ae01600a90530290111d00b805802a414c0a4,0x12dc1285122e11d71180112910d2107b10240fcd0f760f2c0ee20e990e500e070dbe0d750d2c0ce30c990c500c070bbe0b750b2c0ae30a9a0a510a0709bd0974092a08e00897084e080407bb0772072906e00697064e060405ba0570052704de0495044c040303ba0371032802de0294024a020001b7016d012400db009200490000) else (0x5c02b41520a60488223b01780ad05482441199a0bc05682a8152091e506682f015a0aa0467883341780ad05502470417c0a904e8244081c408003041700910205b82c01520a404c821f880f906482c0152099bb0500274128091045d0017608002080ec0411802c010403a01900470833417809d04d0247c41ca0bc05682a8123c20c105d82bc152040e106482e0132096048f9037c1ba0d404bfc83cc1e20c1054f8833415a0a904eff03f01f60ea06d4b823c0b705701b806e030017808003e01a0074700fa07202b008804001d00d004801800a00360026008203e018008003a01900b0023a01b00b805b82a414009904400dc0512f07e02000fa07a03600f006002d0156803341600a905102801240910474001f20f107403601a00b8058028a3c05e01f00dc04001f00d0067901680ac02200e80540140068c012407002000c80580297004001c40d806802780c23006102b80dc04001900a46006e02000c8050022007be02000fa07402d80ec03b2e03700f806002f013002e3805c01e008003a014005cb00e206c01d80bc05a0248e01f40c202000e8050019c20c105f02e015e0ad0204001c20c105f02ec13204087013805c010007802800d5e03f01800be05a02b013a9805c02801340940440065600f006002c81580a8048be02000fa07a03a01b00797c03e81e80e806c02e00f25c06e01f00c005e02600758010006102f01700b00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b00d803c01680a804800c9600f006002d01500900192801c00c005202601200225806c01e00c005a0240065300d805c028013409400c8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e,0x15b7156e152514dc1493144a140113b7136e132412db1291124711fe11b5116c112310e710ab106f10330f9b0f030e860e090d8b0d1b0caa0c460be40b8d0b360adf0a880a3109da0983092c08d5087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 17 then (if page < 16 then (0x1c08d860d502d015b811abc1ae05a02a4600b003701000740320168e00f004001d00d0064019ac019c0ae02700ba3009802f815c07003701000640290007903841bc0d4068032414009d04947807c03700f806803201100771023c041010007c0340190077101820418c02600b004100e806402d2805401a006e02f01680a65007103380dc0600290124600b0037010007c0320148003c41d60e807082a41234101d80c005a02000e802ef80fc04001f40f405500ec6013005801b807c03a0199401a009203801800a400b7c04001f40d806102a80f38812e038819c07c02f016c700fa05501d808003e01de202b805e02d00f80740231c03e815407802000e806b8419e0b004c824411c08c97013c07c03001780a804d2801b80c005e02d01480225007103280e00600290134600b0037010007c032008b802000e204f02680bc05b1c02680f004001d00d0053e41920a905302901100289601f40e203b01780b40532801b80c005a0290130023ac19a0bc05d82c015a08cbe02000fa07403881ac077820be05d82a41400910206682f015a0aa05482440592c01e00c005a02a00e8016dc1520a004e826410e01894012407003001480980491c01e008003a01a00880163809c02e010403a01a00cc7809e04101b807c0340198c81d80bc05802b811802d19023009802c00e004001e320440120050018008002c740ec06e034019c08c0268e81e80bc05c02d81280351d03a01700b005502200523a0440120050018008002c7c0f405e02e016c09401a8f811804c016007002000f4103d01b80d806b02500aa8207603701a00ce04601370833416009d048821c0211c02e00ec04001f00e80523807d02d80ec04001d00a47004a02000e803c017c407f83e41c209f049c001f20f406c0324153760b0056829012208b9601b0078030016808e3802d0100074034005,0x1549150a14cb1474141d13de136d12ef128b1227120411ad115610ff10a810510ffa0fa30f4c0ef50e9e0e470df00d990d420cec0c950c3e0be70b900b390ae20a8c0a3509de0988093108db0885082e07d80781072a06d3067c062505ce0577052004c90472041b03c4036d031602bf0269021201bb0171012700dd0094004a0000) else (0xaaa0fe051026012407e00c76a35784a00d406801c00c005e02900444006002f016808002200b00476a357808e820fe07e01f80d406601e00e006402d009cb809e03e01d80c005e02d013702357804f811abc0e7da8e07f20f207883a81d20a28003e41e60f1054ca00d003801b80c005e0290127c83c81dc0e806a034019e0cd05b828813e092047013bb501c80d406603201680ac054ed46af03901a80cc064be04b010007d03580f0076030016dd0051027812401ef907b03a01aa0c905c7c83c41dc0e106803241617e8ba212c05602a00fa04d01e00c0019fc0fc07803841bc0cf066830014009de2028f8810006082440811c02e00f007602000f8074019c406082c013a0910206e03600ec06e03001780b4053c08d5e0e0030817c0a801fbe02000fa0710358170077c08d5e118030816806e02000e806402d18030815406e02000f80663c06102d80f807602000f805a3c05e01f00ec04001f00e805a000f906c02fc16e09904880df880c105c02c0140040e203e41c20c104c8103841b60bb0500274129c4078838418209f0207101e20e106082bc08128038819407003001480238811e01f00bc04001f00c802f8419e0be04f8258123c08d5e11c02c815807602000e8050022005ae01f00ec06002f013008003a019008802e3803c01d808003a019008802f8814105401a006002901000640111c01e00ec04001d00a0044017c405702780dc03e01800bc04001f00c8050022008e204780fe05b010007c033bb00b405602a6ae0660132fc02b00597e0150028d5c0ce0276db06d016b2e03000818d015c02ed0c0c80245fa05602a0058028e046af08c01840b40370100064011c401800bc05202000f8064017c4080038418209d0206002000b004101e00dc03e01900a4780c205701f00dc04001f00d70235781680ac054,0x14f01497141713b3138e1303129f127a1255123d11f411b7115310a2103c0ff00f7f0f400ef70ea10e210da40d8e0d510ced0ca30c410be80b910b110aba0a5609f2098e094408fa08b10867081d07c607620719068c0602059e052d04c9042403cd039b03760351032c030702e202bd02980273023401c1015d011300a3003f0000)) else (if page < 18 then (0xfe07e03e41e40f0070833c19a0c906002dc14009f0497101f20f207083341920c5051028013e0928c015c0920370100064011f40f405b01f00f007602a01000740335500320110050026aa047007803b0100074034019008801ba01bb40fa06d03300b7f81f80f007083781b60cf0668300141c407c835c17c0a604ced833417609d04a02325011e079039819e0bb05b82bc14407103280f807003701800a404001f00d7c839c19e0c905b82bfe41e40e4070834019e0cd06482ec16e0af051027c12404eba00a204c0062f808003e81cc0d803ce046af0b0038010007d02d015004001d00bf101f20f2070828813a0990495d2051027813801e00e79039819a0bb05782b41480a204ed5409404700e206701e00ec06e030014808003a011d5e17c07c83c81c20de067833414009204001f40e206603201680a803c01dfc83701b00d50668216000f907283601920b8f907903841760b7051027c132092ed46af03e81c40da066a081f40f007203001580a804802080ec04001d00c8058025e40f003901c00b405602a004801400600276a2d382880b405602a76a02d01580a80238e01f40b603b0100074033c407e030010007d02a810404001daa81c408f00f804001f00c8044013cf8ddbe00e406002d01640ac054024004b8817d05402600d00580148080032008fc07c83c81e20e1067833014009d0497c83c41c20cf05782a6fc07101f20f2078833014409201600a2000f907b03841aa0b8aa811105d82dc07c03b01b80c005e02000f804401c004aa811105d80f807603701800bc04c02000f804401c004f405c01f00f007602f010007401800be203e41e40f106602b41520a20147101f20f207882bc15a0a204e824bf81f20f207082ec16e0a204e02480fc01e00e0063e41e40f107083241700a004f824aaa83f81500a203f00a2aa83f815c0a203f00bbb51abc0d40660324001840bc05802800e004001900b00525004901c00dc06002f0148093880f907903c41980ad05482881251807c83a016e09803b81d40700370100066aa047c15003b01c00c005a0290130046aa071015c03e01800bc05a029008d5409402a007003001480980480110057c83c81b40d904c824aaa04600b003801b808003200a0047101f80c004f024c080011f907903c41d00e106c03341760b705902881240378003e41e40e807083781b00d4068033416e0928003f81f20f30708267d01b80d806a833410b6a0aaa0fe04e02480fc01c,0x1c181b671adc1a851a0919ca194a18fe1881183717ee16fb16b215f415c2157814eb1487143b13cb1324122f11e6119c112c10e010210f970f4b0f0c0eb50e440dd10db90d4a0ccc0c4f0c060b860b3c0a8809d4095808e7087607d20762071606ca068b060e05aa053904ae042e03bb033b02f2027f0228018400ec00a200590000) else (if page < 19 then (0x7101f20f205782a4132092048fc83c81e20e106e027c124091f907903681a80b70500264128092ba40a204c0240030010f907903c41c20cd0578288123f20f207883841bc0a004e8248123c408c04001e40e106a034013e09a0488080032014bf00ac05402000fa07a03881540780380190066aa071026c12e08f01fc05e02000f8064009760af056829012208c9701c40dc03e01b80bc054029bf45d109402b015003701800980118d015c0a801b809f1b174415c0a801b809eaa04700fa04d01d809c04001d00c80263c11807c83c41c20dc05e028013a09101f00e004001f00c805a3c0f907903841b80d006782f014009d04900f804001f00b4781f20e106e03401780a004e825007c02000f805b8419a0bc0500274128091d1065d08c03f01f20f207883841a00b8050024806e02000e806402dc407c83841820910204701f20e106f033c17c0a004f824407802000e8053c81b80d605d828013a0920466c02dc140099048821fc81c20dd06b03341258d015c0ac01d80aebf0240021c407c83cc1c209f04e82478811807c83cc1c20c102000438807f03e80800237c08e02000fa05b01d808003b55038811e01f00f004001f00e8064023da8d5e11d03e81e80e806602e00f007003201580536d1abc1c20d904c81580a9c408003c81e20be05782a7a00f007003201800b405402400a0033880f2070827c13a090ba40a204e0260038018f907282e01600a90535d2051027813001e00c7f03c81e00cd05f02f01760b705802bc15a0a204f824a000fa07a03280f006002d0157c83541700a004c825b8807f02b809804001900a0023880fc07802e01600af05682a7811abc38812904e018404001d00c8022aa071007c030014809004001f00c8044018004e202a013807d01800b405202000e8064023c401f008003e01d00c804401c0088c82040fa03c01c00c804802000e8050019f40aa03c01c00c804802000c8058011e00ec07002d010007c03a01900b0044011fc0fc07c8300144011e203e41980c806282f0133fc0fc07c83c81c20c00510248040011f206782f81760b005782b414a0a20497101e40cd05c02c015a0a90510264125f20e5066832415b7e01f20e705c02dc1600ad05480a2000f907903341920bc05b82c015a0aa05102323a0bc05802b415407d03d01d00b803c01c00c8029f20de06b833c1920b704ff101f20f206c033c1920c505782a414408e04400a2aa071007801f00e8064022009,0x1bff1b9b1b381ac81a7c1a1919a91904186a17dd1794173016bd167e163215b214e614271382132c12511207116210ff10b6106d102e10090fb20f4e0f110ead0e2d0d860d2d0cd60c5a0c100bc40b7b0b2f0a7e0a1b09d2096e090a088a07f0076506f4066905ed0565051c04c5044803cb034d0311029e02060161010b00660000) else (0x18d023e0f807883401800bc05702a81440a004e824812207a03c01780b805b026810007602b00d7101e40e104881fc0fa02f0100077880f2070827c12207f03e8083880f907901fc0fa020e203e41e40da04e8264124091e204740fe07a02f00f005e02000f806b880f907903841b40990488207c41d60bb05682901231d05e02b415409103e81e80b803c01c00c804a014e203c80fe07d02d00838807d02a80e004802000f8077880f907903c415e0ad04e024812119027812405e02600b002000fc407c83c81e20cd05682a41250007903841a00cd05d82741240918003f01c20d0067833017c0bb04f8270123f40f406c02a813407803801900900330007c83c81e20e8068033c15a0a2048c001f20f2078834019e0cd058028b8810007f03e41e40f107082bc13a09204881f40f405a02b01000320158003f81f20f107083381920b705002781230007c83c81c20dc0678280124091f207083741ac09d0494001f20f2070833417609d0490246000f907903c41dc0d00568288123c408003f81f80f907903c41c20cc04f0270132092048f102000fe07c83c81e20e106b0278132092048d540e202780fe07a02b80f004001f00e8066000f9079038419a0b804c82481230007c83c81e20cd0578288123d00b8055026812407002000c8058029e80b803e01d80b404001d005c640fa07a02a80f0070032016808003a014aa81c408c81d80b803e01e00e005e02d010007402c014e204001fc0fc07c83c81e20e106602b815209f04902478810007903c41a00cc06402bc14009f04e0260123e80b804d01f00f007602f010007401755038811c07c83c81cc0ad054824812205c02680f004001d00cc001f20f2070833413e0920488182700fa07a02e013407802d015008003b8d8ba21c407c83c81e20af0568248123ac01980c005601f40da040ba01c408f04001f20e1068027812409101f008003a01800b7102300f907903c41c209f04882040aa02000cf0234384602000e1050026012207d02e816806e02000e80678808003f81f404174014409c00e7020e204781e40c004f02740fe06002d8100041c407c83001260910300100041c4079027c13a092048df010007d038816c09a03bbc05682a8152091046702357955023006102d015006e02000c803c015c407c83c41820adba00a20480043880f9079033c13e0990490247880f907903c419e0c90568264124091ba01c4057827412202200c805f581a1c3880f907903c413a0920488130058018d605d10e203e41e40f1049024409802cd1065d2fc15f838817d07c83c412207d03080f805a02000e8067c81ac0cd05d828013a092048f101f20f2078833415a092048df809402c415a091038819c06e024,0x1ef91dc31d521cee1ca41c401bc21b5e1b151a701a2619c2195118ed18891818178d171116931622153c14b1144013f713861315126311cb113e10cd10690fed0f8b0f000e4c0d9a0cf50c790bab0b3a0abd0a3d09e40923088b07ca078d075b06c1065d061305bc057304d9049c046a04060388032202880208013a00d700730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1280 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8421 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000102000000010001100044052006000005000000580020010800080004000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8422 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8422 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8422 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8422 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8422 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8422 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8422 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8422 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8422 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8422 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8422 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8422 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8422 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8422 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8422 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8422 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8422 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8422 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8422 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8422 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1280) : refAt i<8422 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8422, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1280) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8422, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1280
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cd0093c0a7c024f099f0093c2344024f030d0093c0f44024f04cb0093c0fd4024f01c90093c0bec024f03570093c1324024f086f0093c17a4024f04c30093c12fc024f04fb0093c12d4024f04b10093c13d4024f04ad0093c1384024f04cf0093c0dfc024f00d30093c0e84024f08130093c12f4024f04c10093c0fdc024f02b50093c1f0c024f06ef0093c1bc4024f07d10093c1394024f029b0093c09bc024f08010093c087c024f04a50093c00d4024f06030093c08e4024f08d50093c0e54024f06010093c0544024f05210093c1a74024f08190093c259c024f05750093c09ac024f05510093c1bcc024f008d03914035e128a00d784d28035e02fa00d780bd8035e02ee00d7806b8049e02b601278093805e60746017982c980bb202b7039700adc164c05c5012784d28049e0572012782668049e08820127806b8049e0b82012781528049e02fa012780bc8049e128a012782688049e0996012780938056e05b2015b81738056e0b0e015b82218056e0eba015b84a38056e041a015b84ca8056e059a015b80308056e0b36015b83f480b42024f00d70093c2694024f017d0093c05e4024f09450093c0adc024f04d10093c1334024f05930093c0e74024f02270093c049c02b7020500adc07ac02b7015b00d6c0c94035b044700d6c2524035b01cd00d6c169c035b059f00d6c06b40587064d0161c16b40d35015b84d28056e02f2015b80be8056e01ae015b82c98056e073a015b80938056e03d6015b817c8056e0bf6015b81aa8056e10aa015b82d98056e0986015b825f8056e09f6015b825a8056e0962015b827a8056e095a015b82708056e08ce015b82668056e0882015b82348056e0572015b83748056e094e015b815b8056e110a015b81848056e10d6015b81af8056e0016015b84098056e097a015b82608056e0996015b81fa8056e044e015b82ce8056e052e015b82268056e0896015b82248056e099e015b80ad80b0e07ee02c381e880b0e0dee02c3802480b0e118a02c3840a80b0e058602c9819f80b26139202c983ea813ca058700490161c0f44058704cb0161c0fd4058704cf0161c0fdc058705830161c0724058701ab0161c1a7c0587069b0161c107c0587026f0161c17fc058707f90161c2474058702690161c0104058703e102d04049e01ae012784d28049e02fa012782c98049e05f2012782fd8049e06aa0127842a8049e0b66012782618049e097e0127827d8049e096a012782588049e09ea012782568049e09c20127815b8049e0572012784428049e02f2012781ce8049e10d6012781af8049e099a012782ce8049e052e012782208049e0b82012781528049e0612012782338049e08d2012783748049e094e012780058049e1176012782658049e07ea012782268049e099e012781bd8049e12ce0127815f8049e0b12012784a48049e064a012781e88049e024e02c3837b80b0e102a02c3802482312057f04cb015fc0fd4057f07c7015fc0134057f0061015fc0234057f00b5015fc1c7c057f03e104b74049e0996012784d28049e02fa0127806b8049e0b66012782618049e097e0127827d8049e0572012780bc8049e073a012784358049e12ce012781bd8049e08ce012782668049e0882012782348049e0dd2012782538049e06be012780058049e10260127825e8049e0982012781fa8049e0b82012781528049e0b3a0127814b8049e0896012782248049e099e012780ad8049e07ee012782688049e07a20127837b8049e1252012780248049e00c2012782798049e0b62012783768049e0fd20127838f8049e0d720127820d8049e04de012781b78049e0502012781468049e0e4a012782228049e054e0678806bc269401af0177006bc05ec01af017d006bc0ae401af0945006bc27e401af00d70093c0b94024f085301cc4035e134a00d780bb8035e13f200d7826a8035e10de00d782f48035e098600d7825f8035e097600d7825b8035e096600d784f68035e02fa00d780bc8035e057200d784a28035e099e00d780ad8035e07ee00d7842a8035e09a200d7806b8049e1296012781748049e05920127816d8049e095a0127841a8049e0b0e012784038049e106e012783988049e09f20127816a8049e05860127815f8049e024e030b802380c2e13ea08c4806bc269401af0177006bc27e401af04d5006bc21bc01af09ed006bc17ec01af017b006bc05f401af0179006bc0ae401af04cf006bc056c01af04cb006bc035c061703f70185c1344061708530185c0e7c061702270185c27ec061703410185c049c061700470185c0df40617030b0193c2684064f09e30193c0334064f038f0193c126c064f01130193c0a1c064f07990193c1914064f00f501c940c2e134a030b80be80c2e0572030b842980c2e02ee030b84fc80c2e13f6030b81a080c2e13da030b826780c2e064e030b818580fe6104203f9802782312061709ed0185c2694061701770185c05f4061709f90185c0ae4061708530185c0c9c061701150185c05e40617039f0185c0df4061701eb0185c133c061709fb0185c0d04061700470185c049c061708130185c12f4061704c10185c089c061702990185c1354061706670185c0fec061703f90185c17ec061709450185c132c061700d70185c0fdc061702b50185c2154061704cd0185c19cc0617030b035ac073c0d6b093d035ac19a40d6b09fd035ac09bc0d6b06f9035ac18640d6b004f035ac09c40d6b047f035ac151c0d6b0277035ac1ad413ff0429030e427f60d3609fd834c827f60312048681bec133c06fb09ed01bec269406fb017d01bec0ae406fb085301bec05dc06fb09f901bec27ec06fb034101bec011c06fb012701bec05e406fb039f01bec089c06fb04d501bec21bc06fb05e901bec130c06fb04bf01bec13ec06fb05fb01bec05ec06fb015b01bec132c06fb00d701bec0fdc06fb085501bec134406fb037d04fec27f413ff032704ffc111c13ff01cd04ffc268413ff09e304ffc033413ff038f04ffc126c13ff011304ffc0a1c13fd) (ReplayFast.packedGroup 3 0x17b811c805ee08da017b846a805ee072a017b8300805ee02a2017b8372805ee03f6017b80dc805ee0d86017b8238805ee054a017b80cc805ee0a42017b834e805ee1032017b84b3805ee04d6017b82f1805ee012606b880bcc0a3402f303d100bcc132c02f303f500bcc12d402f304cf00bcc034c02f3055300bcc0fdc02f302b500bcc1bb402f3017700bcc07b402f3081b00bcc051402f3001b00bcc1d3c02f3092d00bcc16d402f3061b00bcc015c08f50177825a805de099601778267805de01a6017782a9805de07ee0177815a805de09a20177840c805de12ce0177829d805de0c360177823d805de0126017780b8805de0d7e01778310805de0fce08ce8093c035c024f08550093c1344024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1798258805e609ea01798256805e609c201798265805e6099e017981bf805e601a6017981d2805e609a601798194805e604c6017981d0805e604660179815c805e610260179825e805e6098201798220805e6056a01798146805e6024e0179813d805e6018601798020805e602f2017b814d805ee0242017b8272805ee043e017b8252805ee0c06) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1798266805e6053e017984cf805e611a201798186805e6039201798103805e605f6017981ab805e6099201798437805e60bd201798261805e6097e0179827d805e6096a) (ReplayFast.packedGroup 0 0x1798130805e601ae0179842a805e609a2))))))
def a0 : List (Nat × Nat) := [(107,0xe201fc0fa020), (147,0x7102380fe07c83c81e00e106c030015c09f04881f40b4040018008003a01a), (173,0xf30700180080010), (187,0x3b51d00d5e6340e2047015c0a804e02000fa07a038817007003001780a804001d), (188,0x1c408e04041f20f207083001620ae04f827012207d03d0168080020), (351,0x2aa07100fe06802c00bc052026010007c032008), (1278,0xd005802bc1440a004c824812208c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27100d6c13c4035b037100d6c17740f9d019d82668067612a2019d825a806760882019d82678067607ee019d842a8067609a2019d826580676050e019d84a68067600de019d8222806760bba019d82c7806761332019d821c806760876019d821a806761032019d84b3806760c3a019d83468067607e6019d804f806760a76019d80fd80676031e019d82f5806760d86019d8151819fa01a302610068c035c01a300bb0068c0d0c01a304cb0068c132401a3086f0068c133c01a303290068c1f5401a308130068c12f401a304c10068c200401a300390068c00fc01a302fb0068c0a7c01a3099f0068c0d5c01a308550068c17a401a304c30068c12fc01a304fb0068c12d401a304b10068c13d401a304ad0068c138401a3037f0068c034c01a303a50068c134c01a302630068c0e8401a302b90068c154c01a303f70068c0ad401a304d10068c0a3401a301990068c126c01a300cd0068c033c01a300d100cec05cc033b084100cec123c033b064f00cec15a4033b053700cec0a74033b04f100cec233c033b061b00cec0dc4033b08d700cec188c033b096b00cec07b406c9019981468066609960199801c80666096a019982678066601a6019981fb806660b06019984a68066600de019980f6806661032019984b38066607e60199829d806660bd6019980ac80666026a019982bd806660a9a019981f081852017700d7005dc0984017704c9005dc21bc017705e9005dc130c017704bf005dc13ec017704b5005dc132c017704cf005dc0dfc017700d3005dc0e94017704d3005dc0ca401770263005dc0e84017702b9005dc204c017704bd005dc130401770553005dc0a7c0177099f005dc0fdc01770855005dc1344017704cd005dc23440177030d005dc0f44017700bb00ccc057c0333011500ccc2314033308f900ccc15240333006300ccc05a40333028700ccc25340333006f00ccc0fb40333041900ccc266c033306bf00ccc1114033305eb00ccc1394033302a700ccc2604033301a3033d402ee01ae00bb8130802ee065200bb842a802ee09a200bb8266802ee053e00bb84cf802ee11a200bb8186802ee07a200bb8265802ee07ea00bb8264802ee10de00bb82f4802ee098600bb825f802ee09f600bb8267802ee06fe00bb8069802ee074a00bb8269802ee04c600bb81d0802ee057200bb8409802ee097a00bb8260802ee0aa600bb8220802ee07ee00bb815a802ee0176019980248066600fa0199805b806660196019980b4806660332019d83ef806760a6e019d8093806761002019d81b8806760186019d801a8067602f6019d83a2806760de6019d80f680676085e019d826b8067604d6019d812681b3a0333016900ccc01f40333026100ccc035c0333085500ccc1344033304cd00ccc0a7c0333099f00ccc23440333030d00ccc0f44033304cb00ccc0fd4033304c900ccc21bc033305e900ccc130c033304bf00ccc13ec033304b500ccc133c0333037f00ccc034c033303a500ccc134c0333026300ccc0e84033302b900ccc204c033304bd00ccc13040333055300ccc1104033303f700ccc160c0333015d00ccc03140333017900ccc05ec0333028500ccc0664033b05eb00cec05f4033b02a100cec1064033b055f00cec0484033b050300cec0dc4033b04e500cec0a04033b044500cec242c0a5101998047806660092019982658066607ea019980e480666099a0199826880666040e019982678066601a60199842a80666029e019983eb8066600b2019983858066606e2019981388066603160199811180666047e019981c6806660d120199813b81d120317069b00c5c1a7c0317018502ee405f60aa6017d8467805f60bd6017d820c815da02f7008f00bdc018c02f704b500bdc206402f7096700bdc027c02f705e300bdc1f240c3501798268805e6099e01798062805e602ba01798047805e600fa01798264805e610de017982f4805e609860179825f805e609f60179825a805e60996017981bf805e601a601798409805e6097a01798260805e60aa6017981fb805e60b0601798146805e60c9e017982f5805e60832017982af805e60a06017981b8805e607c6017980f682062024f04cb0093c0fd4024f04cf0093c034c024f05530093c0fdc024f02b50093c160c024f049b0093c15a4024f07df0093c01bc024f05eb0093c2004024f01590093c0164024f00350059402ee01ae00bb8130802ee065200bb8119802ee04c600bb8268802ee099e00bb805d8049e018e01278093805e6051a017a805dc035c01770261005dc0ca401770855005dc1344017704cd005dc0a7c0177099f005dc23440177030d005dc0f44017701c9005dc13240177086f005dc17a4017704c3005dc12fc017704fb005dc0e94017704d3005dc0dfc01770263005dc0e8401770233005dc0ae401770813005dc12f4017704c1005dc1104017704cf005dc05e40177017b005dc09ec017700c3005dc02ec02fb017d00c5c0484031704e500c5c087c0317074d00c5c05dc0317019d0300405f60392017d8266805f609a2017d8103805f601ae017d8194805f6099e017d81fb805f610aa017d8265805f60dda017d8137805f602ee017d810f805f6047e017d81c8805f608e6017d8342805f61362017d80fb805f6035e017d83bf80dc202ef069b00bbc1a6402ef018b0300402ee07a200bb8265802ee07ea00bb825a802ee099e00bb8069802ee10de00bb82a9802ee07ee00bb82c1802ee103200bb84b3802ee013e00bb80bb802ee0a7600bb808f802ee0c3600bb8400802ee0bc600bb801a802ee011a00bb805d805f60b8e017d8201802ca02f700d700bdc215402f704d100bdc133402f7029f00bdc267c02f708d100bdc0c3402f703d100bdc072402f704c900bdc21bc02f705e900bdc130c02f704bf00bdc13ec02f704b500bdc0dfc02f703a100bdc204c02f704bd00bdc133c02f703f700bdc1f0c02f706f100bdc049c02f704e500bdc09bc02f7009f00bdc087c02f7069b00bdc1a6402f7081900bdc062c0c01) (ReplayFast.packedGroup 3 0x19900d6c1114035b099900d6c1eec035b077900d6c2064035b096700d6c1374035b009f00d6c14ec09d500d181e880346099600d181fa80346007200d1826780346019200d18066803460fea08408067c0984019f00d70067c02ec019f03430067c132c019f04c90067c21bc019f04cf0067c0ca4019f07d50067c204c019f04bd0067c1304019f08010067c00e4019f003f0067c17a4019f04c30067c12fc019f04fb0067c0dfc019f00d30067c0e94019f04d30067c098c019f03a10067c08cc019f02b90067c154c019f029f0067c267c019f03f70067c2154019f04cd0067c073c019f09510067c0344019f019d0067c126c019f00cd0067c033c035b017300d6c1c0c035b048f00d6c14dc035b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c30067c12fc019f04fb0067c12d4019f04b10067c13d4019f04ad0067c1384019f04cb0067c0dfc019f00d30067c0e94019f04d30067c098c019f03a10067c0ae4019f05530067c0fdc019f04d10067c033c01a3030d0068c0fd401a303d10068c195c01a307c30068c09bc01a304e50068c0344035b049b00d6c0a1c035b094d00d6c01bc035b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb0067c0d0c019f04cf0067c0ca4019f07d50067c204c019f04bd0067c1304019f08010067c00fc019f02fb0067c0a7c019f099f0067c0d5c019f08550067c17a4019f) (ReplayFast.packedGroup 0 0x19f00d70067c0984019f04c90067c21bc019f))))))
def a1 : List (Nat × Nat) := [(93,0x1c408083e41e40e106002b813e09c04881f4080020), (103,0x71023810107c83c81c20c0057027012207d03d0168080020), (147,0x3a01c08d5e1c40be04e826c08003e81e80e205a0178074034019), (187,0xd005802a41440a004f824812208c), (188,0x1d0038811d07f03001620ae04881f80fa07b0388100070014), (189,0x3a01bb4c6811d05702a00e203e01c00dc05e02a), (190,0x1da8e806af0be02000fa07103501980b803c), (197,0xd005802b41520a2050024812208e), (204,0x74037698d0aa81c405882b812208003e81e80e205701780ac04001f), (206,0x1d00dda6340e203e41e00d805802b8140099049024410007d03d01c405e02b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x199826180666097e0199827d80666129a019982228066606fe0199803680666050e019982658066600720199817d8066606ae0199842a80666096a019982588066609ea019982568066609c20199806980666074a019982698066610260199825e806660982019982a980666051a019980cc80b3603da02cd840c80b3612ce02cd81f980b36059202cd818680b360aea02cd830a80b360b6a02cd838180b360af602cd800080b36080e07968164c181c059304d10164c1334059304cb0164c073c0593022f0164c20fc059309f30164c1bac059302030164c11540593045903544082601ae0209814f80826133e020980678082605f6020981ab8082610aa020982648082610de020982f48082609860209825f8082609f60209825a8082609620209827a80826095a02098270808260996020982678082601a6020981d28082609a6020981948082610260209825e808260982020982a980826099a020982208082607ee0209815a8082609a2020981038082603920209846880826136602098186808260722020981fa8082607a20209809080826136e02098308808260f86020983768082606e20209806180826003a020982da8082600660209802b80826041202c9812f80b26000202c9811f80b260de602c981d080b26044e02c9845280b2613c202c981c680b2613ce0394812fc133404bf0441012fc206404bf090b04da408fe00ae023f8019808fe07ea023f804f808fe0002023f8379808fe00c2023f8046808fe0f92023f830d825aa041300570104c00cc041303f50104c13240413086f0104c17a4041304c30104c12fc041304fb0104c12d4041308130104c12f4041304c10104c154c0413028d0104c07c4041301ed0104c0e84041308190104c0004041306f30104c01840413008d0104c1f240413061b04b54033e099a00cf82208033e10aa00cf82688033e041200cf812d8033e0bc200cf82508033e116600cf830b8033e04be00cf83458033e093a00cf83628033e0d8200cf82358033e08be045c805dc204c017704bd005dc1304017700d7005dc133c017703f7005dc1344017704cb005dc0ae401770263005dc098401770233005dc1324017703a5005dc0e8401770329005dc0dfc0177086f005dc134c017700d3005dc17a4017704c3005dc12fc017704fb005dc12d4017700bb0067c0d0c019f003f0067c033c047f0063011fc032c047f0169011fc08fc0593015f0164c04540593099b0164c1cf40593049b0164c1afc059308490164c05f4059304e50164c0fb4059302870164c2534059302a70164c068c059304450164c26040cf5023f80b4808fe0196023f805b808fe011e023f803e808fe009e023f8024808fe099e023f801f808fe01ae023f817d808fe053e023f84cf808fe06ae023f842a808fe0992023f8437808fe0bd2023f8261808fe097e023f827d808fe096a023f8258808fe09ea023f8256808fe09c2023f8265808fe06fe023f8069808fe0742023f81d2808fe1026023f825e808fe0982023f82a9808fe099a023f8220808fe0562023f81fb808fe09a2023f811f80b2602ba02c9806280b26054202c9815b80b26058602c9818680b2607ea02c981e880b26006202c983ee80b260e8a02c9837980b260e0602c9824680b26117a02c9830a80b26077609ea8161c1334058704cb0161c073c0587018d0161c1a840587068d0161c07dc05870439034140ade051a02b780f680ade0c9e02b7840d80ade0ca605ea8150c12d4054308190150c0fcc02f5023f8267808fe007e023f806b808fe05f6023f814f808fe133e023f81ab808fe10aa023f8264808fe10de023f82f4808fe0986023f825f808fe09f6023f825a808fe0962023f827a808fe095a023f8270808fe0996023f81bf808fe01a6023f81d0808fe1026023f825e808fe0982023f82a9808fe07ee023f815a808fe0fbe023f824d808fe024e023f8400808fe0332023f8186808fe039e019c8067c133c019f00d70067c0984019f03290067c02ec019f03430067c00fc019f02fb0067c0a7c019f099f0067c0d5c019f08550067c1324019f086f0067c17a4019f04c30067c12fc019f04fb0067c12d4019f04b10067c13d4019f04ad0067c1384019f04cb0067c0dfc019f00d30067c08cc019f02b90067c1334019f04410067c033c047f08c5011fc1e34047f0665011fc0c34047f0275011fc0f5c047f01cf011fc1874047f0615011fc09dc0e0500cf81308033e01ae00cf805d8033e068600cf82678033e065200cf83ea8033e007e00cf817d8033e053e00cf84cf8033e06ae00cf842a8033e099200cf84378033e0bd200cf82618033e097e00cf827d8033e096a00cf82588033e09ea00cf82568033e09c200cf82658033e06fe00cf80698033e04c600cf81d08033e046600cf84098033e097a00cf82608033e099a00cf82208033e07ee00cf82688033e100200cf801c8033e019e023f8062808fe035a023f80c9808fe061a023f81e8808fe0cae023f83e1808fe04de023f8272808fe035e023f80dc808fe1036023f8008808fe0136020d8298808360c2a020d82da8083600ae00d080dcc0a14037304cd00dcc11040373085500dcc13440373044500dcc242c0373052703be406be051a01af80f6806be103601af8298806be002201af830a806be0b6a01af802b80342032704cd00c9c132c032701cf00c9c064c035f018d00d7c1a84035f068d00d7c07dc035f04390341406b6096a01ad840c806b6013e01ac80c9c13340327095100c9c1344032704cf00c9c03140327003f00c9c12d4032704cb00c9c034c032703f700c9c0a34032701ad00c9c07b40327019300d7c206c035f053100d7c1a34035f061500d7c109c035f00d100d7c015c095501ad8268806b6099e01ad8062806b6007e01ad825a806b6099601ad8069806b607ee01ad82c1806b6103201ad84b3806b607e601ad8068806b60c2a01ad81eb806b607c201ad83c7806b60de201ad80b1806b6077201ad828581c5201a307030068c02440e01) (ReplayFast.packedGroup 3 0x199827d80666129a019982228066606fe0199803780666050e01998194806660412019981a180666007e0199825a80666074a019982698066610260199825e806660982019982a98066607ee0199842a806660b0601998266806660996019980cc80676033a02cd818680b3607ea02cd81e880b360cae02cd83e180b3604de02cd827280b36133202cd82c780b360ef202cd83dd80b36121202cd840c80b3612ce02cd814080b3609ba02cd81c680b36013e02cd827580b36027a02cd820c8150a033b02ab00cec1344033b04cf00cec2534033b044500cec0a1c033b01cf00cec08bc033b02c900ce4066609a2019982678066601ae0199814f80666133e0199806780666099201998437806660bd2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d500ccc1ff40333080100ccc00fc033305e900ccc130c033304bf00ccc13ec033303f700ccc13440333028700ccc25340333044500ccc0664033b03a100cec1ddc033b09cb00cec0e44033b030d00cec0f440f850199826880666099e0199806b80666053e019984cf8066601760199806780666099201998437806660bd20199826180666097e) (ReplayFast.packedGroup 1 0xccc204c033304bd00ccc1304033300d700ccc0a7c0333099f00ccc02ec033300cf00ccc13240333086f00ccc133c0333032900ccc0dfc0333020900ccc0d0c0333))))
def a2 : List (Nat × Nat) := [(93,0xe204041f20f2070830015c09c04881f4080020), (103,0xe204001fe0f9079038412407e), (104,0x7c03001780a804c02000f806802c00e), (201,0xc685540e204701c20d805c02b815209904881f40f602f010007c03a016), (204,0x7102380f907903841800ae04e02440fa07a02d0100056020), (214,0xc685540e2047015c0a803e81ec0e202f010007c03a016), (215,0x2fc15501620a904880f807803701780a804001f00e806802c00d), (220,0xbf01c407c83c819a0b005682a412208c), (260,0x71023810007c83c81c20c004f827012207d03d010005e020), (262,0x155015803e01e00dc06002f01680a804001f00e806802c00a), (287,0x3a01bb40e203e01b80bc0540290100064028007), (303,0x5f82aa07102380f907902c015a092048817009a03c014008003a019), (336,0x1d00dda63408e82b815007101f00dc05e02a), (347,0x74037697e025c12c05882b815209103e81c40d403e01e00dc05e02a), (353,0xe203841b00b805802a4132091), (356,0x38810007c83c81c20bc0550264122081)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27103854064e07a2019381fa8064e0ff6019383a28064e0de60193814b8064e09ae019381358064e049a019383c38064e087606ce807fc023c01ff007d007fc033c01ff04c9007fc21bc01ff05e9007fc130c01ff04bf007fc13ec01ff04b5007fc132c01ff04cf007fc0dfc01ff00d3007fc0e9401ff04d3007fc204c01ff04bd007fc130401ff0553007fc133401ff0441007fc0fdc01ff02b5007fc215401ff04d1007fc234401ff022f007fc271c01ff09cd007fc0e8401ff02a1007fc0adc058500b780b1802de02d200b78065802de009200b7806b802de053e00b784cf802de017600b78067802de099200b78437802de0bd200b78261802de097e00b7827d802de096a00b78258802de099600b78267802de06fe00b78069802de074a00b78269802de065200b78409802de097a00b78260802de076200b78266802de088200b781fb802de056a00b7842a802de032600b78186802de07a200b7805b803fe093600ff847c803fe04f600ff801f803fe10be00ff80e4803fe136600ff84d3803fe072200ff807f806760742019d81138067612b2019d84b980676006a07fe807fc0fd401ff0169007fc012401ff05e9007fc130c01ff04bd007fc130401ff0553007fc05ec01ff0143007fc1c9401ff02ad007fc106c01ff0801007fc00d401ff05c7007fc1d1401ff0297007fc1e1c09ad00b7806b802de053e00b784cf802de017600b78067802de065200b780b1802de019600b780b4802de032600b78186802de07a200b78265802de07ea00b78024802de05f600b781ab802de10aa00b78264802de10de00b782f4802de098600b7825f802de09f600b7825a802de096200b7827a802de095a00b78270802de06fe00b78409802de099a00b78220802de099e00b781fb802de056a00b782c1802de09a200b78143802de129a00b78033802de00da00b78037802de088a00b7805b803fe10be00ff80e4803fe136600ff807f806760722019d81d0806760242019d81138067612b2019d845280676116a019d84f7806760066019d81c6806760b46019d82d0806760016019d807780676003a079a805bc133c016f04d1005bc030c016f04cb005bc0fd4016f00b700cec013c033b004900cec034c033b058300cec1334033b003100cec1c0c033b074500cec1bcc033b061500cec0224033b04d700cec0014033b03bb00cec02cc033b081900cec140c033b024d044b403fe09a200ff8222803fe07a200ff8265803fe07ea00ff80b4803fe01f200ff805b803fe019e00ff817d803fe06ae00ff842a803fe099200ff8437803fe0bd200ff8261803fe097e00ff827d803fe096a00ff8258803fe09ea00ff8256803fe09c200ff8267803fe01a600ff81d2803fe09a600ff8409803fe097a00ff8260803fe0aa600ff814f803fe099a00ff8220803fe07ee00ff82c1803fe040e00ff84d9803fe072200ff8090803fe028600ff84f7803fe0e4a00ff84ef803fe055a00ff820c803fe0c3600ff82f5803fe00b200ff80cc803fe100200ff814c803fe093a00ff8362803fe0d1e00ff8157803fe03f600ff8152803fe0f4200ff8059803fe105e00ff81e4803fe072a00ff82d1803fe0b4200ff807a803fe01fe019d800e81c42033304cb00ccc0fd40333058300ccc00d40333015900594064e019e019382648064e10de019382f48064e09860193825f8064e09f6019382658064e099e019381bf8064e01a6019381948064e099a019382208064e07ee0193815a8064e10aa019382688064e11a2019384e38064e0686019381c88064e139a0193801f8064e0242019381d08064e0936019380a18064e050e019384a68064e0d7e0193822280b2202c700d700b1c0a7c02c7099f00b1c02ec02c700cf00b1c0bec02c7035700b1c215402c704c900b1c21bc02c705e900b1c130c02c704bf00b1c13ec02c704b500b1c12c402c704f500b1c12b402c704e100b1c132c02c704cf00b1c0dfc02c700d300b1c0ca402c7081300b1c12f402c704c100b1c0fdc02c7058300b1c134402c7019900b1c057c02c700c500b1c031c02c707d100b1c200402c7019300b1c0c3402c703f500b1c0f4402c707f900b1c00d402c707c300b1c1bbc02c704e500b1c058c033b09b300cec0d0c033b019d00d7c0e84035f098300d7c206c035f078100d7c0044035f020d00d7c1854035f007500d7c14240e05019d813780676099e019d826880676018e019d806280676096a019d82658067601a6019d81fb80676035a019d80d7806760372019d840d806760136019d800880832032704cf00c9c06640327015f00c9c204c032704bd00c9c1304032700d700c9c0a7c0327099f00c9c02ec032700cf00c9c13240327086f00c9c0fdc0327032900c9c1344032700c700c9c1f44032707fd00c9c2004032702fb00c9c0d5c0327085500c9c17a4032704c300c9c12fc032704fb00c9c12d4032704b100c9c13d4032704ad00c9c13840327037f00c9c13340327044100c9c132c032708d100c9c08bc032709cb00c9c0d0c032703a100c9c00e40327019300d64066601ae0199814f80666133e0199805d80666019e0199817d8066606ae0199842a80666099201998437806660bd20199826180666097e0199827d80666096a019982588066609ea019982568066609c20199826580666099e019981bf8066601a60199819480666099a01998220806660412019981a180666007e019980cc806760532019d8462806760f1a019d824e80676061a019d813a8067607ae019d80e78067613e6019d830e806760c2a019d83328067604ee070280ccc133c033300d700ccc0a7c0333099f00ccc02ec033300cf00ccc0ca40333037f00ccc08240333034300ccc1f540333003f00ccc13240333086f00ccc17a4033304c300ccc12fc033304fb00ccc12d4033304b100ccc132c033300d300ccc204c033304bd00ccc1304033303f700ccc20040333003900ccc0664033b049b00cec0324033b00cd00cec123c033b048d00cec13c4033b07fb00cec08641355) (ReplayFast.packedGroup 3 0x3500cec0e34033b080100cec002c033b010f037b405e601ae0179814f805e6133e0179805d805e6019e01798194805e602c601798267805e6016e017980ae805e609a201798062805e601fe01798186805e607a201798265805e607ea017980af805e6011e01798024805e6099201798437805e60bd201798261805e6097e0179827d805e606fe01798069805e6074a01798269805e610260179825e805e60982017982a9805e6076201798266805e6088201798150805e602f2019d80c98067604ee019d805780676006a019d83ff80676033a01af801880d0a033b04cb00cec133c033b00d300cec1344033b04cd00cec081c033b01c900cec20bc033b039500cec180c033b015100cec1a24033b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16300cec133c033b00b700cec0574033b04d100cec0314033b00ff00cec0c34033b03d100cec132c033b03f500cec057c033b004900cec1324033b086f00cec17a4033b04c300cec12fc033b04fb00cec12d4033b081300cec12f4033b04c100cec1334033b044100cec0ad4033b01c900cec26cc033b09bb00cec2564033b08a500cec2064033b) (ReplayFast.packedGroup 1 0xbcc035c02f3029f00bcc267c02f300bb00bcc033c02f3017900cec0e84033b022700cec0ca4033b))))
def a3 : List (Nat × Nat) := [(91,0xe203e41e40e106002b813809103e81e8080020), (127,0x1c408e84001f20f2070830015c09c04c824812207e03e81a808002a), (177,0xe204701f20f2070830015c09c04881f4080020), (188,0xe203e41e40e106002b813e09c04881f4080020), (201,0x68832e84602000f905c02c01520370100074032016), (204,0x71026c06702b80f804c019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17381ca805ce10360173826d805ce005e017380a8805ce0136017381f28155a02c7027500b1c0f5402c706e100b1c1ff413a50153806b8054e05f6015381ab8054e10aa015382648054e10de015382f48054e09860153825f8054e09f60153825a8054e09620153827a8054e095a015382708054e0996015381fa8054e133a015381a18054e0062015382678054e01a6015380e68054e1026015381fb8054e09a20153824d8054e01fe015380648054e019a015383a28054e0fca015383a48054e09ae0153814b8054e053a0153811181a52017700d7005dc0a7c0177099f005dc022c017700cf005dc0bec01770357005dc2154017704c9005dc21bc017705e9005dc130c017704bf005dc13ec017704b5005dc12c4017704f5005dc12b4017704e1005dc0e94017704d3005dc02dc017708df005dc0c340177099d005dc0d0c0177037f005dc1344017709d1005dc073401770447005dc204c017704bd005dc1304017702b5005dc133c017704cd005dc0a1c0177094d005dc067c01770999005dc02ec02a703a100a9c089c02a708b900a9c07c402a709d700a9c163c02a7043302c5402ee099600bb8267802ee129a00bb80cf802ee050e00bb8268802ee088e00bb84cc802ee12ce00bb825a802ee103200bb8037802ee00da00bb8061802ee07ea00bb8018802ee01a600bb82a9802ee01760153804f8054e0aea0153830a8054e0b6a015383818054e0002015380328054e01220153843e8054e02a607228045c21540117029f0045c267c011700b70045c237c0117099d0045c204c011704bd0045c1304011700d70045c133c011703f70045c160c011704d10045c132c011702b90045c098c011702610045c0e84011704c90045c0d5c011702fb0045c0dfc011703430045c0c340117086f0045c034c011700310045c0fd4011705e90045c130c011704bf0045c13ec011704b50045c12c4011704f50045c12b4011704e10045c022c02c7015f00b1c031402c700c700b1c03fc02c7016300b9c0e4402e7014300b9c05c402e7080100b9c106c02e7011d00b9c15dc02e7016700b9c05ac02e7050d00b9c1bcc02e7070300b9c0eec0c2901718265805c607ea01718267805c601a6017180e6805c609a20171814a805c613a6017184a9805c604de017180cf805c610360171804d805c60d560171803d805c600fe017183fa81d2202c704cb00b1c215402c7029f00b1c267c02c700b700b1c237c02c700d700b1c098402c7030d00b1c267402c7034300b1c00c402c704cf00b1c0dfc02c700d300b1c098c02c703a100b1c073402c704d100b1c111c02c7027300b1c133402c7044100b1c0ad402c7060700b1c087c02c701a100b1c08dc02c7076700b1c261402c7055900b1c256c02c704a500b1c07fc02c701bb00b1c097402c7042b00b1c0a7402c7061300b1c114402c7047100b1c0e5402c701fd00b1c1e4402c7002f00b1c054402c7028300b1c0a340c1100ff8264803fe10de00ff82f4803fe098600ff825f803fe09f600ff825a803fe039a00ff8223803fe102600ff825e803fe098200ff81f5803fe04ea00ff81ea803fe07a600ff84ad803fe0ffa00ff830a803fe072200ff84e9803fe0e0600ff80a1803fe12a600ff803f803fe04de00ff80cf803fe0e32081a8045c035c011702610045c0bec0117029f0045c267c011703570045c2154011704c90045c21bc011705e90045c130c011704bf0045c13ec011704b50045c12c4011704f50045c12b4011704e10045c132c011700b70045c237c0117030d0045c2674011703430045c00c4011704cf0045c0dfc011700d30045c0e94011704d30045c098c011703a10045c0ae4011701cd0045c204c011704bd0045c1304011705530045c0fdc011702b50045c02ec0117008b007fc011c01ff049b007fc033401ff0173007fc123c01ff0749007fc266c01ff04f1007fc0a7401ff085702724022e01ae008b817d8022e053e008b84cf8022e06ae008b842a8022e0992008b84378022e0bd2008b82618022e097e008b827d8022e096a008b82588022e09ea008b82568022e09c2008b82658022e11be008b81868022e07ea008b84ce8022e0686008b80188022e099e008b80698022e09a2008b82238022e1026008b825e8022e0982008b81fb8022e0b06008b807f8022e02c6008b813d8022e008a008b83b38022e0722008b80a18022e02f2008b83fe8022e0836008b84ef8022e0e4e008b80b38022e02e2008b83798022e0776008b830a8022e0b6a008b802b8022e0b6e008b804581c2a02f3014300bcc132c02f304cf00bcc034c02f301cd00bcc134402f3044700bcc274c02f3095300bcc09bc02f3019f00bcc206c02f3009b00bcc158402f307c500bcc1aac02f304f100bcc01fc02f3021904af4058e0996016381fa8058e0062016382678058e07ee0163824d8058e0192016380668058e02e6016383f28058e0b32016382468200201ff04c9007fc21bc01ff01cd007fc204c01ff04bd007fc130401ff03f7007fc0ad401ff03ef007fc09d401ff03d5007fc256c01ff07fd007fc0e4401ff09d3007fc050c01ff06e1007fc09ec0a8900bb825a802ee099600bb81fa802ee006200bb8267802ee01a600bb8268802ee088e00bb81fb802ee050e00bb8061802ee129a00bb80cf802ee133200bb840c802ee12ce00bb804f802ee0aea00bb829d802ee0c2a00bb830d802ee0e0600bb804881c8a016f0813005bc12f4016f04c1005bc0a7c016f099f005bc035c016f0855005bc1344016f04cf005bc132c016f00bb005bc033c016f04c9005bc0d5c016f02fb005bc0ca4016f037f005bc21bc016f00d3005bc17a4016f04c3005bc12fc016f04fb005bc12d4016f04b1005bc13d4016f04ad005bc1384016f0163005bc0124016f004f005bc02dc01ff015d007fc057c01ff00c5007fc031c01ff00ff00bcc0c3402f303f500bcc0f4402f3017900cec0d0c033b003100cec170c033b070300cec1bcc033b048d00cec1854033b080100cec0eec13d5) (ReplayFast.packedGroup 3 0x37f00a9c073402a7044700a9c204c02a704bd00a9c130402a704cd00a9c110402a704cf00a9c0fdc02a7058300a9c054c02e7027b00b9c011402e7016300b9c05cc02f3025d00bcc08a402f307fd00bcc1b1402f3041b00bcc277c02f3011d00bcc10f402f3072500bcc1db402f306db00bcc059c02f3019b00bcc1bcc02f303bb026d405ce099e017384ce805ce019e017381a1805ce008a0173813d805ce05f6017381ab805ce10aa01738264805ce10de017382f4805ce09860173825f805ce09f60173825a805ce09620173827a805ce095a01738270805ce0996017381bf805ce01a6017380e6805ce09a201738223805ce13a6017384a9805ce13aa017382c2805ce04de017380cf805ce032a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd700a9c0a7c02a7099f00a9c022c02a700cf00a9c134402a700b700a9c274402a7039100a9c050c02a700bb00a9c0bec02a7035700a9c215402a704c900a9c21bc02a705e900a9c130c02a704bf00a9c13ec02a704b500a9c12c402a704f500a9c12b402a704e100a9c132c02a708df00a9c0c3402a703f500a9c267402a7034300a9c00c402a7) (ReplayFast.packedGroup 0 0x2a7))))
def a4 : List (Nat × Nat) := [(69,0x7102020f907903841800ae04881f4080020), (91,0x7101f20f2070830015c09c04881f4080020), (93,0xe203e41e40e106002b812207d03d0100056020), (127,0x2aa03f81e40e106002ec13a09204881f80fa07102d010007c03c01780a804001f00d006402c015), (169,0x1c407c83c81c20c005702440fa07a0388168080020), (177,0x3811abc1e40e105e028013a09a0490168032015), (184,0xbf01c4079038413a09804902440e206c02b80bc05402000f8068032014)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb00a9c12d402a704b100a9c13d402a704ad00a9c138402a704d100a9c133402a7020500a9c132c02a7028700a9c067402a7034300a9c00c402a701bf00a9c206c02a7015300e1c174c0387048700c7406fe09a201bf8266806fe040a01bf842a806fe088a01bf80f1806fe035201bf805d806fe0d6201bf82e8806fe122201bf80eb806fe03b201bf82ee806fe092a01bf8230819ea0353085500d4c1344035301a900dfc121c037f05dd00dfc10cc12d901af80f1806be09a201af8266806be040a01af8220806be10aa01af8265806be017601af8358806be087601af821a806be03f201af80eb806be03b201af8361806be0bba01af82c8819fa033b04cf00cec1344033b00c300cec0a1c033b04cd00cec0814033b03f700cec132c033b01ab00cec05e4033b081b00cec0514033b006900cec063c033b081900cec054c033b03df00cec0294033b003300cec04a4033b001b02da4063e03ca018f80e881ac202a70153040c405e6035601798268805e6099a01798102805e610aa01798265805e603c60179805d805e60d6201798219805e603ee017980eb805e6090606e480a9c133c02a704d100a9c030c02a703d100a9c132c02a703f500a9c0fdc02a7014500a9c0f7c02a700a500a9c01a402a7012900a9c006c02a705b500a9c014c02a7000100a9c15940de5012983fc804a600fa0712807fc181c01ff04d1007fc1b3401ff06c9007fc118c01ff0759007fc145c01ff01bf0101402ee09a200bb8266802ee040a00bb842a802ee03c600bb84b6802ee0d6200bb80eb81772016f0233005bc098c016f02b9005bc035c016f04c9005bc21bc016f05e9005bc130c016f04bf005bc13ec016f04b5005bc0e94016f04d3005bc0ca4016f04d1005bc1334016f008b005bc0814016f029f005bc267c016f0441005bc2154016f0607005bc132c016f08d1005bc073c016f097f005bc2544016f0343005bc2064016f03f3005bc03fc016f02b3005bc02dc01770437005dc10e401770427005dc11c4017701df005dc02ec025302030094c27ac025304230094c0f7c0253096d01b8402de099a00b784a8802de10aa00b78268802de0d1a00b7805b804a60312012980ef811c201ff04cf007fc035c01ff0329007fc00fc01ff04cb007fc035401ff04c9007fc21bc01ff05e9007fc130c01ff04bf007fc13ec01ff04b5007fc206401ff0263007fc0e8401ff02b9007fc134401ff065f007fc02ec01ff0287007fc076c01ff081b007fc051401ff03df007fc02940ac500bb806b802ee099200bb8437802ee0bd200bb8261802ee097e00bb827d802ee096a00bb840c802ee099a00bb8119802ee039e00bb84a8802ee04c600bb81d0802ee057200bb8194802ee09a200bb8102802ee102600bb825e802ee098200bb814f802ee133e00bb8220802ee10aa00bb8265802ee016e00bb821b802ee04ea00bb8213802ee085200bb8243802ee08e200bb8273802ee01fe00bb8400802ee007200ba807fc10a401ff0275007fc132c01ff03f3007fc21bc01ff04c5007fc133401ff0441007fc133c01ff03f7007fc0fec01ff0115007fc1e3401ff0549007fc13cc01ff0063007fc05a401ff03ed007fc06dc01ff08ef007fc212401ff017d007fc1a8401ff0283007fc04d401ff026b038f402ee099e00bb8265802ee01aa00bb806b802ee099200bb8437802ee102600bb825e802ee098200bb815a802ee0c0e00bb8268802ee100200bb8274802ee038600bb8101802ee08ae00bb8229802ee08b600bb8252802ee0d9600bb810c802ee04de00bb81ca802ee02520480805bc132c016f04c9005bc21bc016f05e9005bc130c016f04bf005bc13ec016f04b5005bc2064016f03f3005bc0e84016f04d1005bc1334016f0205005bc2154016f061d005bc1a34016f01f7005bc09ac016f018f005bc0624016f038d005bc121c016f013d005bc1ac4016f05cf005bc0a34016f01e3005bc0aa4016f066f040d4022e1026008b825e8022e0982008b814f8022e133e008b806b8022e056a008b842a8022e09a2008b82678022e099a008b82658022e016e008b84ce8022e039a008b846f8022e011600bb8067802ee13a200bb8264802ee06fe00bb81a1802ee061a00bb8437802ee01a600bb8018802ee07ea00bb805d803fe02be00ff8063803fe01fe015381d08054e12ea0153845c8054e053a015384eb8054e0e92015381c68054e009a015383a28054e04ea015381ea8054e1072015383fe81ab201ff04cf007fc134401ff00bb007fc031c01ff00c5007fc057c01ff00d7007fc0a7c01ff099f007fc022c01ff00cf007fc0bec01ff0357007fc215401ff04c9007fc21bc01ff05e9007fc130c01ff04bf007fc13ec01ff04b5007fc12c401ff04f5007fc12b401ff04e1007fc132c01ff00b7007fc237c01ff030d007fc0fd401ff099d007fc0d0c01ff0031007fc0dfc01ff00d3007fc274401ff0391007fc073401ff0813007fc12f401ff04c1007fc0ec401ff04cd007fc110401ff03f7007fc050c01ff00ff00a9c05c402a7080100a9c1ffc02a7041b00a9c047402a709c300a9c135c02a7022d00a9c088c02a706a700a9c1fcc02a709d300a9c0a7402a7061300a9c097402a7074900a9c0e5402a706c100a9c024402a7015100a9c093402a7096b040c402ee01ae00bb814f802ee133e00bb8045802ee019e00bb8264802ee10de00bb82f4802ee099600bb842a802ee016e00bb846f802ee061a00bb81fa802ee133a00bb81a1802ee006200bb8267802ee06fe00bb8069802ee09a200bb84e8802ee039a00bb8223802ee102600bb825e802ee098200bb81fb802ee056a00bb8266802ee0176015380b98054e02a6017981d0805e612ea0179845c805e6053a017981ca805e613ae01798017805e6071a01798336805e6009a01798066805e60e8a0179824d805e604f6016280b9c132c02e7003100b9c133c02e7029900b9c011c02e7049d00b9c126c02e700cd00b9c123c02e7074900b9c13c402e7029d00b9c08640d29) (ReplayFast.packedGroup 3 0x1ab03444070e099601c381fa8070e09a201c382668070e040a01c382208070e099e01c381fb8070e10aa01c380e18076603b601d980ef80766103601d980a280766033a01d9840c8076603ca01d982e98076603a201d982438076608e201d9849980766092e01d980c2807660cea06d080e1c132c038703f500e1c1344038704cd00e1c0814038704cf00e1c0fdc0387085500e1c06fc0387081b00e1c05140387019d00e1c2064038705d300e1c121c031d019d81e88067607be019d8052806760e36019d803d806760de6019d8002806760002019d82da806760082019d8008804a202a700d700a9c0e8402a702fb00a9c0d5c02a7085500a9c132402a7086f00a9c17a402a704c300a9c12fc02a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x86f00ecc17a403b304c300ecc12fc03b304fb00ecc12d403b304b100ecc13d403b304ad00ecc138403b304d100ecc133403b3008b00ecc081403b3081300ecc12f403b304c100ecc0ec403b304cf00ecc0fdc03b304cb00ecc054c03b301c300ecc09dc03b300ad00ecc00d403b3003100ecc23e403b307ff00ecc217c03b3060300ecc072403b3) (ReplayFast.packedGroup 1 0x3b300d700ecc0e8403b302fb00ecc0a7c03b3099f00ecc0d5c03b3085500ecc132403b3))))
def a5 : List (Nat × Nat) := [(69,0x3880f907903841800ae04881f4080020), (91,0x1c408083f81f20f2070830013809904881f4080020), (93,0xe202bc15a0aa052024812208e), (127,0x3880fe07e03701b40d006703341880be05e02a813e08c), (148,0xd803c01800b404802000e806803200c), (169,0x1c407f03c81e00e106002bc12409104001f40f4040015808003a019), (185,0xd606870e204001f20f2070828012409103d016c07c03c015008003e019), (188,0xe2038415e0ad055027c124091), (199,0x2f816e0af05502a412208e), (206,0x55403881b007803b01c00b40540290100074032016), (212,0x3880af056824812208f), (215,0xe203e41e00d805782b41540a8050024812208e), (223,0x1c407f03c81e00af05682a8124091), (225,0x5f82aa07101fc0f907903c015e09204881f40e202a0100074032016), (236,0x7101fc0f907903c01c20c004882000fa07a020008003a019)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb00efc0fbc03bf09d900efc044c0e49006b806b801ae053e006b84cf801ae016e006b8264801ae10de006b82f4801ae0986006b825f801ae09f6006b825a801ae0116006b80e8801ae1032006b817d801ae06ae006b842a801ae0962006b827a801ae095a006b8270801ae0996006b800d801ae11be006b8186801ae07ea006b84ce801ae0686006b8018801ae099e006b806a801ae039a006b8268801ae088e006b81d2801ae09a6006b8409801ae097a006b8260801ae0aa6006b81fb801ae099a006b8155801ae037e006b840d801ae028a006b81ef801ae014a006b80358077e03d601df838d8077e02ba01df80638077e00fe01df80408077e091e01df83f38077e09e201df82f58077e11d601df84198077e11d201df800580e3200d700d70035c0a7c00d7099f0035c02dc00d704c90035c21bc00d705e90035c130c00d704bf0035c13ec00d704b50035c022c00d702ab0035c06fc00d7081b0035c074400d708190035c029400d703df0035c051400d702fb0035c0d5c00d708550035c12c400d704f50035c12b400d704e10035c132c00d7001b0035c237c00d7030d0035c0fd400d7099d0035c0d0c00d700310035c133c00d700d50035c073400d703a50035c134c00d7028b0035c204c00d704bd0035c130400d702730035c133400d704410035c0fdc00d705830035c134400d700c30035c031400d700690035c01ac03bf09d100efc0e4403bf09df00efc05b403bf01df00f2c07940407025d0101c08a4040707fd0101c1b14040701130101c0ab40e4901e580e68079613a601e584a98079613aa01e5813780796072a01e583898079600fe048e80b6c132c02db03f500b6c134402db044700b6c133c02db03f700b6c0fbc02db027500b6c0f4c02db076d00b6c16d402db04db00b6c014c02db000100b6c066c02db071500b6c1b7402db016d00f2c0a6c0e49006b806b801ae016e006b8264801ae10de006b82f4801ae0982006b815c801ae0466006b80358079602a604e480e8c134403a304cd00e8c081403a3044100e8c215403a301e500e8c174c03a301d10101c07fc040704870101c24cc040705d50101c125c040704710101c19d4040701850368406fe09a201bf80ed806fa03d703df00f5c029403d7071b00f5c158c03d7007b00f5c09ec03d7004700f5c011403d7016300f5c1bcc03d7000500f5c00040b69006b8155801ae10aa006b8258801ae09ea006b8256801ae09c2006b8265801ae07ea006b8018801ae099e006b806a801ae01ae006b8264801ae10de006b8145801ae0aa6006b8139801ae07ee006b82c1801ae09a2006b8143801ae0186006b8062801ae037e006b80ff801ae1036006b84b8801ae1032006b80a2801ae00d601eb8034807ae07be01eb8052807ae019e01eb80ef807ae133601eb82b4807ae100201eb82f5807ae00aa01eb809a807ae02b2054c80efc059c03bf016b00efc1bcc03bf048f00efc1c0c03bf000500efc00040ae5015380e68054e09a2015382238054e099a015381028054e08820153842a8054e0c0e0153810f8054e046e015383b38054e130a015384ad8054e0d2e015380dd8054e04ba015382288054e0856015380fe8054e03ae04708067c0fd4019f03ef0067c0f4c019f07270067c16d4019f016d0067c014c019f0001038a402de04c200ce800dc022c0037029f000dc267c00370813000dc133400370441000dc035c00370855000dc133c003704cb000dc132400370329000dc21bc003705e9000dc130c003700b7000dc077c0037030d000dc0fd4003703d1000dc006c02a703a100a9c089c02a701eb00a9c25dc02a7039100a9c048402a7014b00a9c0d0c02a7003100a9c1e3c02a7004900a9c1f9402a7074500a9c0a5c02a704d700a9c09240e95014b842a8052e12ee014b81138052e099a014b82208052e0392014b8452826e2003700d7000dc0bec0037029f000dc267c00370357000dc2154003704c9000dc21bc003705e9000dc130c003704bf000dc13ec003704b5000dc12c4003704f5000dc12b4003704e1000dc1344003704cd000dc022c00370205000dc204c003704bd000dc1304003703b1000dc133c003703f7000dc132c003702ab000dc006c029701c300a5c09dc029700ad00a5c00d40297003100a5c217c029701c900a5c06ac0297068900a5c180c029707ff00a5c057c11f1001b81558006e01ae001b817d8006e06ae001b842a8006e0992001b84378006e0bd2001b82618006e097e001b827d8006e096a001b82588006e09ea001b82568006e09c2001b82678006e07ee001b82688006e0996001b81438006e0186001b80628006e037e001b80a98006e1036001b80a58006e00d2001b80ff8006e1032001b81ef8006e014a001b80fb8006e0252001b80198006e003605b480ffc134403ff04cd00ffc081403ff085500ffc174c03ff048700c7407de07a201f781fa807de07be01f78052807de025201f7800d807de0b6a01f78029807de000201f78379807de00c207bc80efc02dc03bf00d700efc132403bf086f00efc17a403bf04c300efc12fc03bf04fb00efc12d403bf032900efc022c03bf029f00efc267c03bf04cd00efc110403bf04cf00efc0fdc03bf02b500efc215403bf04d100efc234403bf09c700efc25fc03bf034300efc0e4403bf09cd00efc206403bf003f00efc048403bf03a100efc050c03bf01d900efc0dc403bf01db00df40766004201d981ef80766014a01d9837c8076600fa0712805bc035c016f02fb005bc0a7c016f099f005bc0d5c016f0855005bc1324016f086f005bc17a4016f04c3005bc12fc016f04fb005bc12d4016f04b1005bc13d4016f04ad005bc1384016f0329005bc1344016f04cd005bc022c016f0205005bc204c016f04bd005bc1304016f03b1005bc133c016f04cb005bc0ae4016f0263005bc0e84016f00b700ecc0c3403b301d900efc057c03bf00c500efc070c03bf027700efc00d403bf003100efc1ffc03bf085f00efc180c03bf01c900efc06ac0d11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c9000dc006c00d7086f0035c267400d701cd0035c237c00d705e90035c0d0c00d7030d0035c130c00d700d50035c00c400d703f50035c12fc00d704fb0035c12d400d701d10035c206400d7006b00b9c0e8402e7026300b9c22a402e7097700b9c206c02e7039100b9c26b402e708b900b9c0f7c02e709d700b9c0e3402e7000b00b9c246c02e701df00b9c079402e7015f00b94079609a201e5826580796100201e583fe8079611f601e584e98079600f601e584a98079604de071880efc073403bf097500efc0a7403bf026300efc132c03bf03f500efc00c403bf04cf00efc035403bf00d700efc02dc03bf03f700efc134403bf00c300efc031403bf074900efc013403bf016b00efc1d1403bf) (ReplayFast.packedGroup 2 0x6b8267801ae07ee006b82f6801ae0996006b81f8801ae0b52006b80ba801ae01be006b80c0801ae056a006b8461801ae0b720800800dc0a7c003700d7000dc133c003703f7000dc0ad400370855000dc160c003704cd000dc132c00370813000dc267c003704bd000dc13040037008b000dc02dc0037))))
def a6 : List (Nat × Nat) := [(13,0x1c407c83c81c20c004881f4080020), (53,0x1c08d5e1c406002700fa07102b010404001d), (91,0x7101fe0f9079038412407e), (103,0x55404001f40f406c01e00dc060029012006402a00a), (165,0xe204001f20f2078838415e09f04e0260124091), (169,0x3880f907903841b00cd0578274124091), (182,0xaa81c4050027412207d03d01b0060029012006402a00a), (223,0xe203f81e40f005782b4124091), (232,0x7101f20f205782a4124091), (236,0xe206c02e013407802d014808003a01a), (245,0x1c08d5e55407903841780a004e82480f407103600f807803b01c00b4054029010007c032016), (251,0x55403881b007803701680a404001d00d006402c00a), (255,0x3880af05502a4124091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55300d2c21c4034b08cf00d2c134c034b03b300d2c022c034b017300d2c073c034b022f00d2c062c034b09a300d2c04f4034b028500d2c0b0c034b018d00d2c07b4034b068d00d2c1d44034b032100d2c09d4034b024700d2c0914034b05bb00d2c13b409d5018b82608062e099e018b81fb8062e0bda018b82658062e07e2018b82d48062e02ea018b80708062e01be018b80c08062e0556018b806b8062e0992018b84378062e0bd2018b83258062e056a018b82688062e1186018b82dc8062e0c46018b84208062e0ffa018b82728062e053a018b810f8062e129e04a480b9c03ac02e700e100b9c035c02e704cf00b9c0fdc02e7085500b9c160c02e702ff00b9c21fc02e7003f00b9c126c02e7070300b9c057402e7061500b9c17ac02e703d703124022e01ae008b800d8022e0c96008b805b8022e0992008b84378022e096a008b825c8022e097a008b82608022e10e2008b82698022e0766008b82f68022e0bd2008b82618022e097e008b825d8022e0a02008b80508022e099e008b81fb8022e0996008b81f88022e0b52008b80738022e0056008b83278022e119e008b82a98022e02ea008b80718022e01be008b80c08022e096e008b82668022e0882008b815a8022e10aa008b82c18022e09a2008b84538022e1186008b82dc8022e0c46008b83fe8022e09ca008b84a78022e011601738468805ce039e01738117805ce10be0173809e805ce050a01738161805ce031a017380f6805ce0d1a017383a8805ce09fe0173813a805ce048e01738122805ce0b7601738276813aa027b04b7009ec132c027b04fd009ec2594027b0643009ec1f240bd5008b810f8022e10aa008b806b8022e0036008b83258022e016e008b82688022e099a008b84538022e0142008b80158022e099e008b81fb8022e0bda008b82658022e07e2008b82d48022e01ce008b81558022e0992008b84378022e0bd2008b82618022e097e008b825d8022e096e008b82598022e053e008b815a8022e0b06008b84728022e1262008b843f8022e0392008b84d98022e094a008b81198022e0c06008b811c8022e08da008b84418022e0626008b83008022e02a2008b83e68022e0dfe008b84b28022e0aa2008b80ac8022e0b7e04fe8015c133c005703f70015c006c005705ed0015c132c005703f10015c16a4005700e30015c192c005704cd0015c1104005708550015c1344005703dd0015c022c005704b10015c13d4005708e50015c12b4005708d10015c073c0057022f0015c25440057085f0015c00ac027b03cf009ec09dc027b00af009ec00dc027b04e1009ec1a84027b026b009ec0634027b0189009ec2064027b04ab009ec02a4027b03e1038a400ae10aa002b8258800ae0036002b8325800ae09a2002b8266800ae11a2002b842f800ae045e002b80e7800ae1346002b8267800ae07ee002b82f6800ae0996002b81f8800ae0b52002b80ba800ae0302002b8062800ae0ad2002b8061800ae07ba002b8070800ae01be002b8155800ae01ae002b805b800ae0992002b8437800ae0bd2002b8220800ae056a002b823f800ae0e06002b8247800ae053a002b81e6800ae0056013d8161804f6031a013d80f6804f60d42013d8346804f6129a013d840d804f6036e013d813a804f60852013d825c804f600ce013d8308804f6089e013d825e804f60fee013d8478813920057029d0015c133c005703f70015c006c005705ed0015c132c005703f10015c16a4005700df0015c0604005701750015c2154005704b10015c268c005705b90015c03a4005700e10015c0aac005700d70015c192c005700b70015c0ad4005708190015c04cc005704c10015c205c005704bd0015c0864005704b90015c1294005708110015c259c0057029b0015c00ac027b0567009ec18f4027b074703c7404ce053a01338267804ce07ee013382f6804ce0996013381f8804ce0b520133806f804ce0302013380ba804ce0b720133815a804ce118601338074804ce01ae01338325804ce016e01338264804ce10de013382f4804ce09a201338035804ce0b92013384b3804ce00aa01338028804ce097201338467804ce0fee0133825e804ce0c460133846b81392011704cf0045c0fdc0117001b0045c17b4011704cb0045c0fc4011705a90045c05d4011701810045c1344011700c50045c15a4011700d70045c192c011700b70045c13240117086f0045c17a4011704c30045c12fc011704bb0045c12dc011704b30045c2154011703dd0045c13dc011700c30045c03a4011700e70045c0394011700e30045c0384011704cd0045c1104011705830045c12d4011705010045c12e4011700a10045c14dc0117006f0045c12f4011704c10045c227c0117014f0045c0164011707230045c09c40117008b0099c02cc026702770099c04cc027b0567009ec00bc027b006b009ec13c4027b0881009ec175c027b0321009ec0864027b0615009ec073c027b0761009ec0564027b032b009ec0c7c027b013d03ed404ce09960133800d804ce07e201338267804ce07ee013382f6804ce0b5201338074804ce0b0601338059804ce04ee0133825e804ce09820133806b804ce0c960133805b804ce099201338437804ce0bd201338261804ce097e0133825d804ce096e01338259804ce099a01338220804ce10aa01338268804ce114e01338035804ce0812013383c9804ce02660173809a805ce09ae01738111805ce0ec201738498805ce060a01738181805ce0392015980f68062a011704c10045c035c011704c90045c21bc011705e90045c130c011704bf0045c12ec011704b70045c12cc011708550045c0f74011704f70045c0a1c011704cf0045c0fdc011705ed0045c132c011703f10045c16a4011701570045c06040117064b0045c09cc011704d10045c05640117040f0045c1c1c011707090045c15e4011702910045c0a9c011704e50045c01ac011705d70045c0c84011701cf0045c151c011704450045c1dec011701a50045c19dc0117031f0045c0a040c91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13300a0c1304028304bd00a0c12e40283081100a0c259c0283064f00a0c1f24028305670432404ce0036013382f6804ce099e013381fb804ce0996013381f8804ce0b5201338070804ce007e01338247804ce108201338074804ce01ae01338325804ce016e01338264804ce10de01338035804ce0266014182b380506028201df84b38077e031601df825e812e2034b002b00d2c133c034b03f700d2c006c034b05ed00d2c132c034b03f100d2c16a4034b00e700d2c038c034b00d700d2c192c034b00b700d2c1324034b086f00d2c17a4034b04c300d2c12fc034b04bb00d2c1334034b044100d2c2154034b058300d2c12d4034b050100d2c12e4034b00a100d2c193c034b04bd00d2c1304034b) (ReplayFast.packedGroup 2 0x99c133c026703f70099c006c026705ed0099c132c026703f10099c16a4026700eb0099c2154026704b10099c268c0267003f0099c126c0267015d0099c105c026700df0099c0604026701750099c16e4026702b50099c230c026700e90099c039c026700e30099c0384026700d70099c192c026700b70099c1324026708190099c02a40267))))
def a7 : List (Nat × Nat) := [(21,0x1c407c83c81c20c0057027012207d03880ac040018), (69,0xbf21c407c83c81c20c0057027012207d038808003c018), (153,0x5f80e203e41e40e106002b81500a004e02440fa071015008003e016), (158,0x1d00dda6362e8871025c12805702a00e206601f00e006002f), (172,0x6802b41520a2050024812208e), (185,0xe806ed0e205041fc09c04c02480fa06601f00e005e02a010007c030016), (197,0x6870e203f81e40e1060028013809103e81c40d8041010007c03a016), (210,0xbf21c407c83c81c20c0057027012207d0388080030016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b0099c2154026707ab0099c1f0c0267029b0099c26240267097d042f4022e099e008b80378022e00da008b80338022e09a2008b80628022e050e008b806b8022e0992008b84378022e0bd2008b82618022e097e008b825d8022e096e008b82598022e10aa008b843c8022e09ee008b84388022e0aa6008b83258022e0bda008b82658022e07e2008b81fb8022e0302008b82d48022e0142008b806e8022e01c6008b80738022e01d2008b80ab8022e02ea008b82b48022e10c6008b830d8022e00b2008b83918022e0332008b81388022e00d6008b84408022e11ba008b81908022e0392008b82228022e0056008b818f8022e02b2008b83bd8022e0522008b81968022e028607048015c09e4005707e70015c0f840057067102da4009e01ae0027800d8009e0c960027805b8009e0992002782f68009e0996002781f88009e099a002782208009e099e002781fb8009e056a0027842a8009e09a200278013800ae0056008b82588022e1346008b84728022e11a2008b80e78022e045e008b80258022e10be008b81c48022e05fa008b81ac8022e075e008b801f8022e09ea008b826f8022e095a008b845f8022e09c2008b82a98022e0982008b825e8022e0972008b8045804ce0586013380c6804ce051a013380f6804ce0d420133806d804ce129a0133840d804ce04ee013383f080832011705530045c1304011704bd0045c12e4011704cf0045c2154011704b10045c006c0117064b0045c1344011704cd0045c23440117085f0045c00fc011705ed0045c132c011703f10045c0fdc011708190045c259c0117009d0045c036c011700df0045c0384011700e90045c05d4011707d50045c159c0117081f0045c0a64011709f304a1400ae004e002b806b800ae0036002b8325800ae016e002b8264800ae10de002b82f4800ae0986002b825f800ae0976002b815a800ae10aa002b8267800ae096a002b8280800ae0972002b825e800ae0982002b82a9800ae10e2002b845f800ae09a6002b826f800ae044e002b8131800ae0096002b80158022e05fe008b801f8022e0116013380998050603ea01418125805060d2201418154805060282014d804c80536060a014d84c1822620283064b00a0c17b4028304cb00a0c0fc4028304cf00a0c0fdc028304cd00a0c036c028300e700a0c11ec028300af00a0c016402e501338267804ce007e0133842a804ce11ca0133806b804ce099201338437804ce0bd201338261804ce097e0133825d804ce0bda01338265804ce07e2013381fb804ce0606013384b2804ce013a0133806d804ce01be01338070804ce01d201338075804ce0faa013382b3804ce0936013380af820020117064b0045c17b4011704cb0045c0fc4011700d70045c133c011703f70045c2154011704d10045c1334011702870045c019c011703050045c1114011709830045c273c011708990045c1d94011702a90045c0c0c0117051f0045c0274011703130045c036c0117002f0045c0384011700e703ab400ae10aa002b815a800ae0036002b8325800ae01ae002b805b800ae004e002b8264800ae096a002b825c800ae097a002b8260800ae0aa6002b845f800ae10de002b8438800ae09be002b8025800ae11ca002b8131800ae044e002b82f4800ae0986002b825f800ae0976002b8280800ae096e002b8259800ae0bda002b8265800ae07e2002b814f800ae099e002b81fb800ae09a2002b8266800ae114e002b8498800ae0056008b81038022e1366008b84f08022e1376008b81898022e0606008b84b28022e013a008b806d8022e01ce07cc8025c098c009704cd0025c1104009708550025c1344009708d10025c271c1399002b8267800ae00ce002b8268800ae0186002b8131800ae01ae002b800d800ae0c96002b805b800ae0992002b8437800ae0bd2002b8261800ae097e002b825d800ae096e002b8259800ae0bda002b8265800ae07e2002b814f800ae099a002b8220800ae07ee002b842a800ae11ca002b8498800ae060a002b84c4800ae0392002b8452800ae1366002b844c800ae061e002b8181800ae12ca002b804e800ae01b6002b806f800ae01c6002b83e1800ae07d607ae8013c035c004f001b0013c192c004f00b70013c1324004f05ed0013c132c004f03f10013c1334004f04410013c133c004f03f70013c0ad4004f08550013c1344004f01810013c16a4004f00df0013c038c004f00eb0013c05d4004f002b0013c04cc004f03cf0013c09dc004f00af0013c009c009704b10025c268c009708e50025c230c009705b90025c2344009701cf0025c08bc009709510025c1a840097085f0025c09ac0097018d0025c0624009700390025c00dc0097003f0025c2064009704710025c231c0097049b0025c02a4009707150025c1ae40097026d0025c105c0097015d0025c04d40a81002782658009e099a002780998009e015e002780158009e099e002781fb8009e0036002782f68009e07e2002782d48009e02ea002780758009e01ce002780c08009e01ae002783258009e016e002782648009e10de002782f48009e09860027825f8009e09760027825b8009e09660027842a8009e0b060027825a8009e0a02002780458009e0972002780508009e0c9e0027823d8009e00720027801b8009e097a002783028009e029a002782608009e0096002780138050610f2014184388050600d60141844f8050609360141827b8050609a6014184408050602be014180be805060b6a0141840080506080206248099c00ac026704cf0099c0fdc0267001b0099c17b4026704cb0099c0fc4026705a90099c055c026700e50099c0384026700df0099c0604026702ab0099c192c026704cd0099c1104026708550099c1344026701a50099c12c4026709a30099c2394026708d10099c073c0267022f0099c217c0267003f0099c1c0c026702710099c04cc0283028500a0c0b0c0283018d00a0c0a34028301ed00a0c1d440283081b00a0c14ac028302a500a0c09bc0283051900a0c0a440d39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f7007cc215401f30133007cc012401f300df007cc03e401fb0169007ec1dac01fb00db007ec0a3401fb009d007ec03f40283019300a0c092c0283003500a0c1d2c0283069300a0c08ac0283022900a0c0a9c028304f300a0c106c0283011f0392403f604c600fd8113803f6097a00fd8260803f601ae00fd805b803f6099200fd8437803f60bd200fd8261803f6053e00fd8266803f6088200fd815a803f610aa00fd8268803f6099600fd819c803f6114600fd8103803f6039200fd84be803f6114a00fd84d9803f613c200fd84d4803f612b200fd814d803f609ae00fd8272803f609e200fd801a803f6006600fd807e805061002014182da8050601ea0141807780506003a072a8099c0f440267) (ReplayFast.packedGroup 2 0x1f304bd007cc130401f30553007cc22fc01f300d7007cc006c01f3064b007cc02dc01f304c9007cc21bc01f30871007cc134c01f3008b007cc137c01f30263007cc089c01f304cf007cc01b401f30067007cc134401f300c5007cc030c01f305e9007cc130c01f304c5007cc17b401f304cb007cc0fc401f304cd007cc110401f3))))
def a8 : List (Nat × Nat) := [(19,0x7101f20f2070830015c09c04881f4040018), (21,0x2aa04a023007103380dc060029010006401e00a), (37,0x7101fc0fc07c83c81e20e104e0264124091), (69,0x3a01abc3880fe070830013809103e81c408202f015808003c019), (124,0x19743880f9079038418009c04881f405e02b010007803a019), (153,0x6b00e204701f20f2078838413809102080f005802000f0074034019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ea8117c09c4045f051d0117c16dc09b101a380d1808be0a4e077c80eac110403ab01d50117c09140d01022b80c0808ae0996022b8018808ae04f2022b806b808ae0992022b8437808ae07e2022b8267808ae07ee022b8268808ae050e022b8061808ae018a022b8033808ae0fde022b82b7808ae0b32022b8190808ae0112022b82e4808ae088a022b83da808ae1002022b84cd80cb2041308550104c268c041302790104c13240413086f0104c17a4041304c30104c12fc041304bb0104c133c041304cb0104c0c7c041309650104c04f4041305750104c053c0413002b03064080e0996020380188080e097a020382608080e0aa60203845f8080e01ae0203800d8080e0c960203805b8080e0992020384378080e10e2020382f48080e0986020382f68080e07e2020382668080e0882020382678080e07ee0203801f8080e01fa0203826f8080e044e020381318080e026e0203806d8080e051a0203804c8080e013a020380f28080e06b6020380c98080e0092020380268080e016a020383ea8080e118a020383f78080e1082020384008080e010e05c880f2c133c03cb003f00f2c192c03cb085500f2c132c03cb098300f2c273c03cb04e500f2c165c03cb04f100f2c277403cb02550436404de099e0137801f804de04f201378265804de01be0137806e804de01c2013783ea804de118a013783ee804de091a0800807ec133c01fb003f007ec0f4401fb05ed007ec132c01fb03f1007ec0fdc01fb0181007ec16a401fb006b007ec201401fb00e102464022e01ae008b800d8022e0c96008b805b8022e0992008b84378022e096a008b825c8022e097a008b82608022e10e2008b82698022e0aa6008b845f8022e0bd2008b82618022e097e008b825d8022e0a02008b825b8022e0966008b815a8022e10aa008b8045803f601fa0137846e804de03ca0137826f804de03be0137818f804de013a013680f2c072403cb085500f2c268c03cb055300f2c035c03cb04c900f2c21bc03cb05e900f2c130c03cb04bf00f2c12ec03cb064b00f2c17b403cb04cb00f2c0fc403cb04cf00f2c0fdc03cb018100f2c16a403cb00a100f2c038c03cb00e700f2c055c03cb064f00f2c233c03cb013d00f2c069403cb032100f2c069c03cb029100f2c086403cb070500f2c0544065d01a780f68069e02b201a780bb8069e034e05dc80a0c07240283021f00a04069602ea01a580728069610de01a5843880696099e01a581fb806960c5e01a584308218a028301a300a0c07b402ed00fd8045803f6096a00fd825c803f6097a00fd8260803f60aa600fd845f803f601ae00fd800d803f60c9600fd805b803f6099200fd8437803f610e200fd82f4803f6098600fd825f803f6097600fd8280803f6004e00fd815a803f610aa00fd807e8050609be014180a080696051a01a5804c80696013a01a580d28079603be01e5819d80796130608aa80efc098c03bf029f00efc26cc137501a5826780696003601a582f68069602e601a5813180696044e01a581e880696097a01a582608069601ae01a5832580696016e01a582648069610de01a582f480696098601a5825f80696097601a5825b80696053e01a5826680696088201a581fb80696056a01a5842a80696099601a5819c80696101a01a5845180696039201a584be80696136601a584e780696053601a5827280696055201a580a68069612b201a5801a80696100201a584d48230a02e703f700b9c057c11f1014d802480536011a014d839c805360dda014d813780536003a014d834d805360b6a014d81388053600ae070a80a0c098c0283022700a0c12f4028300d700a0c006c0283064b00a0c02dc028304c900a0c21bc028305e900a0c130c028305ed00a0c132c028303f100a0c13340283044100a0c133c028303f700a0c0ad4028300db00a0c0374028300e700a0c04ec0283014100a6c07d4029b024b00a6c064c029b069100a6c02bc029b02a9023d4050601ae0141800d805060c960141805b80506026e0338809dc098c02770227009dc12f4027704c3009dc0a7c027704cd009dc1104027704d1009dc132c02770207009dc0724027709b3009dc2564027709e1009dc02bc027707cd0278404de0036013782f6804de099e013781fb804de0996013781f8804de01b601378073804de04c601378113804de01ae01378325804de016e01378264804de10de013782f4804de053e0137815a804de10aa01378268804de099a01378028804de0bc6013783e6804de055201378278804de139e013782f9804de067601378103804de136609e0807ec009c01fb03d1007ec022c01fb04b5007ec12e401fb04bd007ec130401fb00d7007ec006c01fb064b007ec02dc01fb04c9007ec21bc01fb05e9007ec130c01fb04bf007ec12ec01fb0501007ec09e401fb04b7007ec17b401fb04cb007ec0fc401fb04cd007ec110401fb04cf007ec0fdc01fb02b5007ec215401fb04d1007ec060401fb05a9007ec028401fb006b007ec037401fb00e5007ec039c01fb00e9007ec055c01fb0035007ec171c01fb064f007ec1d4c01fb0745007ec0a5c01fb062b007ec233c01fb026b007ec135c01fb0283007ec014401fb05a5007ec139401fb00f9007ec217c01fb0339007ec1f0401fb077f007ec0a0401fb0737027f403e6044600f98155803e610aa00f98266803e6039200f9847f803e611fa00f98278803e60d4a00f9815281d0a011700d70045c006c0117064b0045c02dc011704c90045c21bc011704b50045c12e4011704bd0045c1304011708710045c134c011705530045c22fc011705e90045c130c011704bf0045c12ec011705010045c009c011704b70045c12cc011705ed0045c132c011703f10045c0a7c011704cd0045c1104011704cf0045c0fdc011702b50045c21540117006f0045c022c01f304df007cc098c01f300f9007ec237401fb01c9007ec229401fb09b3007ec0cac01fb09bb007ec0c7c01fb009d007ec002c01fb00db007ec209c01fb0137007ec04ec0bd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b7007bc12cc01ef0855007bc21e401ef04f7007bc192c01ef0881007bc132c01ef0031007bc21c401ef04d3007bc154c01ef05ed007bc0fc401ef04cf007bc0fdc01ef04d1007bc133401ef0181007bc16a401ef00a1007bc037401ef00e1007bc038c01ef00e7007bc03a401ef0157007bc05d401ef0831007bc082401ef022b007bc193c01ef08cf007bc069401ef0321007bc111401ef01ed007bc10bc01ef01d5007bc068c01ef032d007bc08cc01ef00c7007bc15a401ef06bf007bc1c9c01ef0863007bc186c01ef0477007bc03dc0f2902338075808ce01c2023382f6808ce0996023381f8808ce099e023381fb808ce0b06023383f7808ce09360233830a808ce02ba023381e9808ce0c4a) (ReplayFast.packedGroup 2 0x82610aa020984d1808260996020980188082604f2020982648082610de020982f48082609860209825f808260976020982f68082607e20209826880826099e0209818f8082612ca020982ba808260c2a020983f780826018605f6807bc035c01ef04c9007bc21bc01ef05e9007bc130c01ef04bf007bc12ec01ef))))
def a9 : List (Nat × Nat) := [(69,0x2fc87101f20f2070830015c09c04881f404001e), (123,0x6af0e203f81f20f206002b813809103e81c408202f010007c038019), (124,0x6b034387102e00fe07e03e41e40e106c03341920c004f824812208804001c40d8030), (126,0x3811abc3880c004e01f40e2041010007c03a019), (155,0xe046af0e205040fa03e010007c03a019), (157,0x6b032e871025c11807e03e41e40f1070827c13809204880f806002f015008003a019), (160,0x70833415a0a9051027c124091), (166,0x55408c83401600a004881b80b804d01f00f006e02f015008003a014), (185,0x3e816c07c03b015008003a019), (209,0x79039819a0bc05682a4144091), (210,0x76a357871028208003e819806002d), (211,0x6802b41520a2050027c124091), (234,0x1f20e705b82c01520a4), (239,0xe203f81f80f907903c41c20ae054827c124091), (242,0x6b034387102000f907903c41a00ad04e024408203c010007c03a019), (257,0xcba1c407c83c81c20c004e02440fa02f010007c03a019), (260,0x2aa071025c11e07f02b815009c03f010406002f010007c038019), (279,0xaa812e05c02c01520a4047822807c03701800bc05400a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bf011cc12b4047304e1011cc091404730203011cc08e4103d0245800d809160bda024582678091607ee024582658091607e20245806d8091601ba0245806f809160392024581e88091604f20245806b809160c960245805b8091610aa0245826680916015e024583a9809160fd6024583a28091604d6024584b180916052e024581d38091607520245811180916049a0245847e81a9202a3081900a8c215402a304b100a8c268c02a304cf00a8c17b402a303f700a8c132c02a303f100a8c036c02a300df00a8c231402a3017500a8c039402a303d100a8c192c02a304cd00a8c110402a302b100a8c0ad402a3018100a8c230c02a3024500a8c130402a3025500a8c080c02a308c700a8c054404c304170130c18f404c305370130c048404c3081b0130c05041039015181e88054604060151840c8054601ce0151806f80546099a0151826880546040e015182f6805460996015181f88054604e60151814f80546099e0151808880546079e0151813b8054600660151841780546102e015180a88098610ea026183e6809860e760261840d80986050e02618061809860eaa026182228098604de09988088c0374022303d10088c09e4022307eb0088c1d14022308cd0088c1ca4022303b70088c0ed402230111029c409561032025582f680956099e025581fb809560996025581f88095601b6025580728095601ba025581e88095604f2025582668095608820255814180956015e025583a9809560e8a0255813580956101e025583bf809560f820255840d809560502025580a281cda048b01810122c17b4048b04cf0122c0fdc048b04cb0122c0fc4048b00db0122c2154048b04b10122c268c048b03d10122c09e4048b086f0122c01ac048b00350122c080c048b07530122c0a0c048b00590122c09ac048b077f0122c069410350233815a808ce003602338325808ce01ae0233805b808ce000602338045808ce1032023380ef808ce0bda02338267808ce07ee02338265808ce07e20233806d808ce01ba0233806f808ce039202338013808ce10aa02338258808ce1346023381e8808ce04f202338264808ce10de023382f4808ce102202338450808ce07120233825c808ce097a02338260808ce00d60233801a808ce0b8e02338101808ce0ea6023383a2808ce052e023384b1808ce04d6023381c0808ce09ca02338111808ce049a0233847e81a92011700270045c2154011700030045c12c4011709a30045c133c0117001b0045c17b4011703f70045c132c011703f10045c036c011700df0045c2314011700e70045c0f44011700d70045c192c011700b70045c1324011702b50045c022c046700510119c080c046702090119c08ac046702330122c08e4048b03af0122c137c048b08bf040f408e6039202398266808e609a202398103808e601ae02398325808e6016e023982f6808e6099e023981fb808e60526023983e8808e60c0602398061808e612aa023983e680eaa046704cd0119c1344046702070119c192c046705ed0119c0a7c046704cf0119c089c046702630119c25f4046709b30119c27840467029b0119c205c046707ab0119c030c0f99022b8267808ae01be022b8462808ae01ba022b806b808ae0036022b8325808ae016e022b8264808ae10de022b815a808ae0aa6022b8438808ae1002022b845f808ae1186022b84d48137a041303d10104c17b4041304cf0104c0fdc041304cb0104c0fc4041300db0104c0144041302030104c037c041308c50104c055c041300e90104c039c041300e50104c038c0413064b0104c0ad4041308550104c160c041301810104c1efc041307c90104c230c0413081b0104c207c041308c90104c03dc041304ad0104c134c041303fd0104c104c041304150104c105c041304e10104c17c4041300b30104c0f84041300330104c16d4041300410104c01b40413078b029f4080e01d20203806e8080e04f2020382658080e07e2020383158171a01ef04d1007bc111401ef0643007bc133c01ef04cb007bc17ac01ef061b007bc193c01ef07e7007bc04d401ef0709007bc0a1c01ef00c3007bc0a0401ef02a7007bc1fe401ef026f033b4022e004e008b842a8022e0006008b82588022e1346008b82678022e0036008b82f68022e07ee008b82658022e07e2008b806d8022e01be008b84628022e01ba008b80e48022e07a2008b813c8022e01ae008b83258022e016e008b82648022e10de008b82f48022e0986008b814f8022e099a008b82208022e056a008b84088022e0716008b84508022e0972008b825e8022e0982008b82a98022e117e008b8045803de09be00f78113803de04c600f784ac803de136600f784d3803de006600f781c1803de0e7200f78376803de003a05b48045c2044011704b90045c12f4011704c10045c2154011700d70045c006c0117064b0045c02dc011708a10045c17b4011704cf0045c0fdc011704cb0045c0fc4011700db0045c055c011700e90045c0374011700df0045c009c011700030045c12c4011709a30045c0f44011702790045c13240117086f0045c17a4011702b50045c06040117006b0045c00d4011705c70045c1d4c011707450045c0a5c0117062b0045c09ac011703810045c0154011709630045c233c011700f902724000e004e0003806b8000e0036000383258000e016e000382648000e10de000382f48000e09860003825f8000e09760003825b8000e09660003842a8000e096a000382808000e09720003825e8000e0982000382a98000e10f2000384388000e117e0003827b8000e0116000381018000e11020003807b8000e09be000380018082601320209804e8082606420209818f80826130608aa8001c098c000702270001c17b4000704cb0001c0fc4000704cd0001c1104000700d70001c133c000703f70001c2154000700db0001c0374000700e10001c039c000708310001c0824000701f50001c092c0007074b0001c0a5c0007022d0001c1f94000707c70001c0cac000703d30001c000c0b69) (ReplayFast.packedGroup 3 0x91d0009c004c0467001d02da4054610220151825c80546097a015182608054603920151842a805460962015184d18054607a20151806b80546099201518437805460c96015182f6805460996015181f880546099e015181fb805460b5201518053805460152015180358054601ba0151840d8054610320151801a80546034e015183a280546044603808045c009c011708550045c000c011704b10045c268c011703d10045c035c0117001b0045c192c011700b70045c1324011705ed0045c132c011703f10045c133c011703f70045c0ad4011700db0045c037c011700e70045c23140117008b00a8c206402a301df00a8c08cc02a30151011cc0bf404730359011cc0ebc047304df011cc13d40473))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7690079c26a401e702970079c200401e706950079c057c01e700430079c231401e700f50079c0a740f3d005b81e88016e0e8a005b80248016e0e72005b83768016e04de005b800e8016e0d36005b82da8016e04e2005b807981e92002703d10009c133c002703f70009c160c002704cd0009c132c002700af0009c014c0027005b0009c1d140027) (ReplayFast.packedGroup 1 0x79c192c01e7097d0079c0a6c01e702630079c089c01e701c90079c035c01e700b70079c132401e7086f0079c133c01e7))))
def a10 : List (Nat × Nat) := [(1,0x17e43880f907903841800ae04e02440fa020), (9,0x5540e202040fa04d02480e0062029013808003a019), (45,0x55406802c014009102e013c09a04901e00e004c02000e806402c008), (69,0xe203e41e40e106002b813e09c04881f4060020), (121,0x1abc38811807c83c81e20e104f824410207d02b013c09a0410100074032008), (123,0x3a01bb438817009704a02380ae05682000e206401f00f006002f014808003a019), (136,0xa081f40f007203001580a804101d80e005002000e806402c010), (168,0x2fc07101fc0e106002b813e09c04881f40e204101880b8040019), (257,0xe205040ae0410130080032014), (260,0x1da8bf01c4079030015c07d038810406002f014808003a019), (277,0x1abc38814107c83c81c20c004f82440fa07002b008003a019), (298,0x34317e03880f906002440fa07102080c005e028013808003a019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42f0090c26640243077d0090c0754024301dd0090c149c0243067d0090c11ac0243024703614047610aa011d83258047610be011d825880476096a011d825c80476097a011d8260804760aa6011d8179804760992011d8437804760bd2011d826180476097e011d825d80476096e011d825980476066e011d827c80476095a011d8270804760bda011d82658047607e2011d819c8047612ca011d809e80476029e011d8305804760e76002a8087c0384021f00dd0087c2154021f064b0087c237c021f01cd0087c2674021f04d10087c111c021f00d70087c02dc021f04c90087c21bc021f05e90087c130c021f04bf0087c12ec021f05ed0087c132c021f03f10087c0ad4021f04cf0087c1334021f08110087c1404021f033d0087c12e4021f00310087c12f4021f04c10087c03b4021f03830087c043c023b0389008ec098c023b0975008ec2584023b08b9008ec0a74023b09d3008ec275c023b0489008ec1ff4023b04d7008ec0f540e89010f80ba8043e01ca010f80708043e01ba010f80e68043e0c96010f82658043e07e2010f82678043e07ee010f82688043e0302010f80a18043e1336010f807e8043e0ffa010f84008043e01e6010f80cf8043e1036010f831a8043e0c62010f83fa815ba01fb041b007ec04740aed00f384e98254a01db01cd0076c087c01db02370076c1d9c01db095f0076c09ec01db048f01c24032610aa00c9800d803260c9600c980018032611be00c9806b80326016e00c982648032610de00c982f480326060e00c9847280326096200c9825a80326097200c9825e80326019200ed8050803b6013200ed804e803b6062e00ed84c5803b6060a00ed8181803b6051e08aa8064c035c0193001b0064c192c019300b70064c1324019308550064c000c019308df0064c0c64019304d30064c0c1c0193099d0064c0c04019301cd0064c17b4019304cb0064c0fc4019304cf0064c0fdc019302b50064c1344019304cd0064c036c019300430064c0c5c019302630064c25d4019309d10064c0a74019308b90064c12a40193002f01894010e02ea004380738010e01c60043842a8010e11ca004382588010e096a0043825c8010e097a004382608010e0aa6004382638010e0c960043843f8010e060e004382688010e088e004382648010e0bda004382658010e07e2004382678010e099a004380c08010e0026004380138010e060a004380cf8010e03da004382178010e1332004380ea8010e050e004381008010e03ba004383278010e0b5e004382778010e053608488013c039c004f07d700d24004e10aa001384728004e09620013825a8004e09720013825e8004e0982001382a98004e060e001382648004e10de001382f48004e09860013825f8004e0976001382658004e06060013809e8004e029e001383f38004e0aba001381f081852000700d70001c006c0007064b0001c02dc000704c90001c17b4000704cb0001c0fc40007029f0001c1334000704410001c0ac4000704cf0001c0fdc000708550001c160c000704d10001c009c000702790001c000c002704b10009c268c002703d10009c004c0087085f0021c00c40087003f0021c010c0193008b0064c1dac019305a90064c036c019302b90064c0a34019300990064c02740193081b0064c2064019304450064c242c019301a30064c22d4019303af0064c137c019303a90064c22fc019307c30064c154c019300490064c148c019304c10064c1f74019307450064c0abc019302970064c203c0193024d03604022e099e008b801f8022e0996008b80188022e07a2008b813c8022e0bda008b81f88022e01ae008b806f8022e01ba008b80708022e0faa008b84628022e0fba008b83a28022e1082008b82478022e091a008b83948022e0256072c8021c133c008708550021c000c008704b10021c268c0087001b0021c192c008700130021c217c0087003f0021c132c008700270021c00c4008700d70021c02dc008704c90021c21bc008705e90021c130c008705ed0021c0fc4008704cd0021c1104008703f70021c1344008708110021c12e4008704bd0021c1304008700fd0021c04dc008703890021c1dac008700db0021c089c008702630021c0a34008701e50021c206c008700a30021c2064008701930021c0124008700c90021c195c008705fd0021c01c400870161024d4004e004e0013842a8004e0006001382588004e1346001381e88004e01ae0013800d8004e0c960013805b8004e0992001382658004e07e2001382668004e0882001382678004e07ee0013815a8004e0392001380458004e051a001380098010e01420043804c8010e013a0043840d8010e1032004380a08010e034e004384858010e03be004381d48010e0432004381118010e05fa004381ac8010e075e004380908010e0756004381d38010e09ea0043826f8010e095a0043845f8010e09c2004384da8010e0092004383a28010e04ee0043801a8010e006600438021803b6103e00ed820d803b6021e00ed807681e72008701210021c1334008704d10021c081c0087064b0021c17b4008704cf0021c0fdc008708550021c057c008700430079c03d401e709b70079c1e7c01e705a30079c0a7401e7060103444004e0116001380e48004e099a001382688004e040e0013842a8004e0006001382588004e1346001380138004e01ae0013800d8004e0c960013805b8004e0992001384378004e0bd2001382618004e053e001382208004e056a001382678004e0996001384088004e11420013825c8004e097a001382608004e02a2001381c48004e044e001381318004e114a001380ef8004e1366001384f08004e09ae0013840c8004e0706001381c28004e001600138009803ce0ed600f3806e803ce11f6022a8009c002c0027064b0009c25f40027029b0009c089c0027028d0009c0724002703d10009c132c002703f10009c133c002703f70009c004c01e7005b0079c00d401e700330079c03cc046700490119c1ce4046706ed0119c00740b69) (ReplayFast.packedGroup 3 0x4ff009bc13d4026f04ad009bc1384026f04db009bc0f4c026f0625009bc1d14026f061b009bc0dcc026f0475009bc088c026f095f0278404ae039a012b810f804ae046e012b83b3804ae12be012b813d804ae091e04f08090c006c024301810090c0aac024300030090c0324024305ed0090c133c024303f70090c132c024303f10090c036c0243010f0090c039c024300e30090c0374024301cd0090c192c0243099d0090c1344024304470090c035c024300b70090c1324024304cd0090c1104024302b50090c21540243085f0090c0d3c024304b10090c134c024304b50090c12e4024304bd0090c1304024300270090c0cec0243019f0090c03cc0243025d0090c08a40243011d0090c07b40243))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64b009bc02dc026f04c9009bc21bc026f05e9009bc130c026f04bf009bc12ec026f04b7009bc0fc4026f04cf009bc0fdc026f0855009bc160c026f04c1009bc154c026f0879009bc21cc026f0871009bc009c026f04d3009bc04ac026f04e5009bc050c026f099b009bc03f4026f07fd009bc274c026f00f3009bc067c026f0195009bc066c026f) (ReplayFast.packedGroup 1 0x9bc0384026f05ed009bc20c4026f04cb009bc00c4026f0181009bc05d4026f0157009bc0374026f01cd009bc1344026f0447009bc035c026f))))
def a11 : List (Nat × Nat) := [(1,0x3880f907903841800ae04e02440fa020), (9,0x3a0155038812e09403f815c0a804c01f80e203e01c00c003e018), (19,0x1da8d5e1c40a082000fa07101f00c005e02d), (33,0x7400e205041fc0f9057028013a09804881f80fa07102080c003e018), (69,0x38814103e81e00c0041010007c03a019), (100,0x3880f907903841800ae04881f4040018), (118,0x11e07f03e41e40e106682f015c09d04902440fc03e017008003e016), (121,0x7903841ac0bb050027412408c), (126,0x5f010007d036015409a03c), (135,0x38814107c83c81c20ae04e82440fa04101800b8040019), (142,0x1d0038812e09404601fc0c005702a013c08003f01c4082030017808003c019), (144,0xe203e41e40e106002b812207d03880c004001e), (149,0x1ac0d0e11e07c83c81c20cd05e027412409101f008003e016), (155,0x34387102820f9079038413a09103e81c4082030017808003e019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8064800be005e00ed8146803b601da012180508048601320121804e80486021e012180188048602420135809b804d6057201358131804d60ed6013581d7804d609be0135809a805c601c20171845f805c60aa60160809bc0734026f00b7009bc2154026f04d1009bc2744026f0135009bc089c026f024b009bc1f8c026f08b9009bc2264026f0693009bc1a44026f0499036b404d6016e0135810c80de2024301cd0090c02dc024304c90090c21bc024305e90090c130c024304bf0090c12ec024304b70090c1334024304410090c2154024304d10090c0da40243080d0090c089c024302630090c067c024309cf0090c03cc024306990090c1a6c0243025d0090c08a4024304210090c1b040243025902ef4043e10aa010f81a68043e0676010f819c8043e0eb608aa8076c00bc01db028d0076c215401db001b0076c192c01db00030076c237c01db01cd0076c267401db00d70076c02dc01db02b50076c134401db04cd0076c03b4021f03890087c089c021f02630087c2744021f08b90087c275c021f010f0090c092c024307e30090c2264024306930090c1a4402430499036b4043e0992010f84378043e0bd2010f82618043e097e010f825d8043e0a02010f81468043e06ba010f80518043e1036010f80cf8043e0d32010f834d8043e0b16010f82108043e083a06d48076c132c01db00c90076c006c01db064b0076c000c01db099d0076c035c01db00b70076c0cf401db00310076c132401db086f0076c17a401db04c30076c12fc01db04bb0076c140401db002f0076c134401db04470076c17b401db03f10076c133c01db03f70076c0ad401db02ab0076c16a401db00a70076c02a401db00e10076c206c01db08190076c03b40431002f8064800be09a2002f8001800be088e002f806b800be0036002f8325800be016e002f8264800be0bda002f8265800be07e2002f8266800be0882002f8267800be07ee002f815a800be10aa002f806d800be01ba002f8070800be01c6002f8072800be01ce002f8074800be021e002f8090800be026a002f8018800be1062002f809b800be097a002f825c800be096a002f8258800be005e017180b8807c605fa01f181ac807c6075e01f1826f807c609ea01f1845f807c6095a01f182a9807c609c201f180b0807c6103a01f1810c807c6129a01f1840d807c60c3e01f181f2807c60b6a01f1830a816da02e301cd00b8c089c02e3026300b8c25d402e3096100b8c07d402e3024b00b8c08ec0e95002f815a800be01ae002f8325800be016e002f8264800be0996002f8018800be026e002f825e800be0972002f825a800be0962002f842a800be11be002f80e6800be09a2002f8223800be0bda002f81f8800be0b06002f84b3800be1032002f82ba800be0166002f820a800be02e2002f80b0800be0392002f8017807c60c2a01f1840b807c6117201f1817e807c606b201f18270807c609ea04ac80e4c17b4039304d100e4c133c039304cb00e4c1fbc039300c302fb405c6039a01718325805c6133a01718437805c610aa01718266805c60996017182a9805c610f201718439805c6117e0171827a805c609be01718256805c612ea01718270805c6053a0171830a812a2026f01cd009bc192c026f099d009bc1344026f0447009bc21bc026f05e9009bc17b4026f04cd009bc132c026f04c1009bc04ac026f0553009bc21c4026f08bf009bc137c026f0975009bc22e4026f029d009bc13c4026f002f0254404d6039a01358325804d6133a01358268804d6088e0135805b804d6099201358437804d60bd201358261804d60bda01358265804d607e20135842a804d6099a0135842f804d6069a01358258804d6044e01358131804d6096a013584e8804d609720135845c804d60692013584eb804d609ae0135809a804de03ea01378125804de0fc60137844c804de0d2601378348804de093206d6809ac1324026b086f009ac17a4026b04c3009ac12fc026b04bb009ac12dc026b0339009ac2594026b000b009ac226c026b07cd009ac25a4026b0281009ac0a1c026b019f009ac07c40b1d0121800d80486000601218064804860bda012182678048607ee012182658048607e20121806d80486021e012180ba8048602ae012180748048601ce012180728048601c6012180708048610aa012183258048611be0121826880486088e0121806b80486016e0121826480486056a0121815580486030201218090804d6006201358418804d6026e0135825e804d609720135825a804d6026a017180e4805c602c20171840e805c60286017184cd805c601fa01718471805c60432017184a6805c6103601718327805c60c5e0171831a805c60c6201718430805c602e20864810cc0734043304d1010cc111c043304cd010cc11040433019f010cc26640433077d010cc03cc043301dd010cc19f40433025d010cc08a40433046b010cc091c0d8501c982588072601ce01c980e68072609a201c982238072610de01c9826680726088201c9842a80726099e01c982658072610f201c9843980726004e01c9827a80726103601c9825680726033e01c980f680726085e01c984cc8072609c201c98079807260f0a01c9814380726040201c980ee8072604ba01c9811480726045e01c982d780726093e01c9812081a6a026b04b5009ac12c4026b04cb009ac00c4026b0181009ac2154026b064b009ac237c026b01cd009ac1344026b0447009ac035c026b00b7009ac1324026b05ed009ac0fc4026b04cf009ac0fdc026b0583009ac2064026b0967009ac190c026b07bf009ac1f24026b0575009ac02cc026b081b009ac1054026b019f009ac134c026b00f3009ac0a54026b0151009ac0584026b081d009ac050c026b099b009ac03f4026b0865009ac053c026b013502bc40586039a0161810f80586046e016183b38058612be0161813d80586091e081680a8c21bc02a3085500a8c132c02a3055300a8c21e402a3087300a8c186c02a304f500a8c157402a304ad00a8c13840c29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc982f680326099e00c981fb80326099600c981f88032601b600c980ab8032601ba00c9806f80326099200c98437803260bd200c9826180326097e00c9825d80326096e00c9815a8032610aa00c9819080326103600c9819d8032609fe00c9817b8032606a600c981e880326096a00c9827a80326097200c9825680326097a00c9827080326098200c9803580326006a00c98101803260b8e00c983a9803260e8a00c9802a80326052e00c981358032612c600c981b980326119e00c9807c81392005f01810017c17b4005f04cf0017c0fdc005f04cb0017c0fc4005f00db0017c05d4005f00df0017c035c005f064b0017c02dc005f02b50017c2154005f05830017c1344005f04cd0017c229c005f05b90017c230c005f002f0064c1f84019305bf0064c18d40193003b0064c0c0c019308d1019c400ee099e003b81fb800ee02ea003b80a2800ee11c6003b8072800ee10c2003b8317800ee0f06003b8074800ee01c6003b8264800ee099a003b8220800ee056a003b82c1800ee0996003b81ef800ee0fce003b8282800ee034a003b843b800ee10ca003b828a800ee055a003b8260800ee0c66003b801d80326016600c983d7803260e3a00c9815780326101e00c9815280326045a06c28017c02dc005f08550017c1344005f04cd0017c0c14005f08d1019d4000e01ae0003800d8000e0c960003805b8000e0992000382f68000e056a000382688000e099e000382658000e0006002f8223800be133a) (ReplayFast.packedGroup 1 0x326003600c9832580326000600c980e88032601ae00c9805b80326055600c980df80326005e00c9813c803260302))))
def a12 : List (Nat × Nat) := [(1,0x1c407c83c81c20c005702440fa020), (23,0x7101f20f207083001580a804e01f40e2041018008003c018), (29,0x7102820fe07c838410007e03e81c40b405401f00e006002d0148050014004), (100,0x3880f9079038418009c04881f40e203001600a404001e), (135,0x7101fc0f9079027813a07e03800b005001e), (168,0x1da8e806af2e8071025c0ae04901c40c803001780a403e004), (176,0xd5c11e07c83c81c20cd05e027412409101f008003e016), (228,0x71025c11e02080c005e029010007c03200e), (268,0xe203f01f20f207803841980ad0548274124091)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d10017c1324005f086f0017c17a4005f04c30017c132c005f03f10017c133c005f03f70017c0ad4005f08550017c00bc01db00ed00c5c0a340317017100c5c089c0317097700c5c062c03c7004b00f1c073c03c7003100f1c078c03e300a300f8c0c7c03e3081900f8c0d9403e303d100f8c00fc03e304b500f8c184403e3059700f8c12e403e3004900f8c0d9c03e3074500f8c095c03e3085b026b4078e099601e380188078e07e201e3806b8078e099e01e381fb8078e064201e381ba8078e07a201e3801f8078e0b2e01e383e18078e06ee01e380248078e04ae01e383a28078e10b6037280e7c0c0c039f00a301824062e0c96018b805b8062e03a2018b80908062e02e2018b81318062e0192018b813c8062e0296018b819c8062e0146033a80b8c0da402e300a301bc403b6005e00ed800d803b60c9600ed806b803b6016e00ed8001803b6024200ed80e8803b6099200ed8437803b60bd200ed8261803b6097e00ed825d803b6096e00ed8259803b60bda00ed8265803b607e200ed814f803b6056200ed8267803b607ee00ed815a803b610aa00ed806d803b601da01718070805c601c601718072805c604fe0171809a805c612ee01718025805c6026e01718018805c60116017184d1805c6063a0171818f805c6064201718196805c609ee0171842c805c611020171831c805c6003e017182da805c600a601718000825a2026f04c9009bc21bc026f05e9009bc130c026f04bf009bc12ec026f04b7009bc0c44026f02ff009bc2394026f0305009bc008410b101358071804d601c20135806b804d6099201358267804d607ee0135842a804d60b0601358265804d606660135817e804d606b2013581d7804d609be013581b4804d606f20135801f804d6117e013581ef804d60fc2013582df804d60aa601358260804d6097a0135825c804d6096a01358258804d609ea01358256804d609c2013582da804d6006e01358029804d60e06013581e081c52005f001b0017c192c005f00d70017c02dc005f00030017c0484005f01d10017c00bc026b00a7009ac02a406b50121826880486099a012181028048610aa012182228048603b6012180f1804860352012180df804860eca012183078174201db002f0076c006c01db05ed0076c133c01db03f70076c132c01db03f10076c036c01db00df0076c192c01db00030076c074401db00d70076c02dc01db04c90076c21bc01db05e90076c130c01db04bf0076c12ec01db02b50076c215401db00c90076c09e401db00ed0090c0444024302630090c25dc0243014b0090c0c6c0243033b0090c0d1c024303d103084044601ca011180718044601be011182658044607e20111806b80446099e011181fb804460b06011181998044605fa011181d78044606d2011181bc8044607a2011184628044607be011183f0804460b7e011182dd804460a0a01118316804460c7e011183198044608360111800080446040608ca8076c215401db04d10076c076c01db01790076c06fc01db09af042f40326016e00c9801d8032604c600c980258032602960300801dc02dc00770855001dc1344007704cd001dc0c5c007708d101a6400be0036002f82f6800be099e002f81fb800be0996002f81f8800be01b6002f80ba800be01ca002f8071800be01c2002f806e800be0c96002f8001800be03a2002f806b800be016e002f814f800be0562002f82c1800be09a2002f8155800be0302002f80df800be005e003b801d8032604f200c9801880326011600c9819a80326063a00c9818f80326064200c98318803260c5e00c9831a8032610c200c981ef803260ade00c983f2803260e8a00c983f3803260a0a00c983fa803260a2600c9820d81ca20077002f001dc006c0077064b001dc000c007700d7001dc02dc007702ab001dc06fc007705ed001dc133c007703f7001dc132c007703f1001dc036c007701d1001dc13240077086f001dc17a4007704c3001dc12fc007704bb001dc12dc00770855001dc160c0077003b0064c0c7c019303030064c2064019308a30064c2034019307e10064c16fc019301cf0064c12d4019301450064c16d4019304b90064c00dc0193018b025e400ee005e003b800d800ee0c96003b8001800ee01ae003b805b800ee0556003b80df800ee0302003b82f6800ee099e003b81fb800ee0996003b81f8800ee01b6003b80ba800ee01ca003b8071800ee01be003b8264800ee10aa003b82c1800ee09a2003b8064800ee028a003b831a800ee07be003b83f3800ee0a0a003b838d800ee034a003b820d800ee00d2003b8260800ee097a003b825c800ee096a003b8258800ee1346003b82dc800ee0b7e003a8064c03a4019300e10064c035c019304c90064c21bc019304cb0064c0fc4019304cf0064c0c14019303210064c206c019301cf0064c00fc019304b50064c12e4019304bd0064c13040193006b0064c00e4019305670064c062c019300550467400be0036002f8325800be0006002f806b800be016e002f8155800be037e002f80c0800be0bda002f8267800be07ee002f8265800be07e2002f806d800be01d2002f806e800be01be002f80e8800be0992002f8437800be0bd2002f8261800be097e002f825d800be096e002f8139800be053e002f8158800be056a002f842a800be0b06002f80178032604f200c98064803b6063e00ed81b5803b6114600ed8406803b606a200ed8462803b6118600ed83f0803b60b7e00ed82de803b60b6a00ed83a9803b60fd600ed8088803b60786062a8064c006c0193064b0064c000c019301d10064c035c019300b70064c0aac019301bf0064c00bc019301810064c17b4019304cf0064c0fdc019304cb0064c0fc4019300db0064c0394019300e30064c037c019304c90064c2154019305830064c1344019300c90076c051401db06350076c0f7c01db07e70076c141401db071b0076c069401db041b0076c01a401db04c10076c12f401db04b90076c12d401db04b10076c268c01db08c50076c16fc0075) (ReplayFast.packedGroup 3 0x18b827a8062e0972018b82568062e097a018b82708062e0982018b80958062e06ea018b80a18062e1336018b807e8062e1002018b83fe8062e13a6018b80798062e032a018b80cd8062e08e2018b81348062e031601b18402806c60de601b18246806c6000a01b18022816d2031704cd00c5c06540317085500c5c066c0317047100c5c075c0317048700c5c0734031704d100c5c111c0317020500c5c133c0317027500c5c058c0317095d00c5c0804031701b10358403b601c600ed8264803b610aa00ed8265803b610be00ed819c803b6067600ed8258803b607be00ed825a803b60fce00ed825c803b6034a00ed8260812f2005f001b0017c192c005f00d70017c02dc005f00030017c0484005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b82d48062e02ea018b80708062e01ba018b80c08062e10aa018b83258062e005e018b846f8062e039a018b82688062e088e018b806b8062e016e018b80018062e0242018b80e88062e0992018b84378062e0bd2018b82618062e097e018b825d8062e096e018b840d8062e06b6018b827f8062e05ee018b81a98062e060a018b825a8062e131a) (ReplayFast.packedGroup 0 0x18b82678062e07ee018b800d8062e0bda018b82658062e07e2))))
def a13 : List (Nat × Nat) := [(23,0x1c407c83c81c20c004e02440fa020), (29,0x3880f907903c01c209203f01c003c018), (100,0x1c407e03e41e40e1057827012409103f01c003c018), (118,0x1c40a083f81580a804f024810007e03e81c406001e), (136,0x38814107f03c81e00ac05402700fa07002080c0040019), (144,0x7101fc0f205782b4124091), (154,0xe205041fc0f207802b015009c04901f40e003e01c00c004001f), (155,0x12c07f03301580a8051027013007e03e80f0060018), (184,0x7f03c01580a803f01c0082031), (197,0x7101f20f2070830012207d03880b004001f), (231,0x7f02b015009803f0104062018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f10001c192c000700b70001c13240007086f0001c000c005f01d10017c0484005f002f0077c267401df01cd0077c237c01df018b0077c052401df028d0077c05c401df01cf0077c089c01df02630077c25d401df09770077c22e401df029d0077c275c01df01130077c028c01df03390077c206401df08a30077c0d9401df03670077c0d8c01df00310077c12d401df04b90077c12f401df04c10077c00b401df004d0077c1d1401df02750077c0f5401df08390077c127401df06ad0077c19a401df07fd0077c0a6c01df015f0077c011c01df00f503cc400b60996002d8018800b6039a002d8325800b6133a002d8268800b6088e002d82f6800b607e2002d8267800b60e92002d82ca800b60912002d813d800b6008a002d8138800b6005a00ef80b1803be0d3600ef834f803be0b6a00ef83a2803be04de00ef8135803be07ca00ef807781e8a0227064b0089c2674022700d70089c13240227086f0089c17a4022704c30089c12fc022704bb0089c12dc022704cb0089c0fc4022708550089c133c0227081b0089c0d6c0227033b0089c13fc022702f70089c0d4c022703750089c0ddc022703730089c12d4022700310089c13d40227000b0089c12e4022704ad0089c12f4022704e10089c1304022701e30089c0134022708fb0089c128c022708010089c057c022700470089c044c03e300f503cc4078e001601e382658078e006201e380e68078e0c9601e384ce8078e09a201e382238078e0bda01e381f88078e099e01e383a48078e0b2a01e382448078e04f601e380228078e04e201e380168078e02c601e3834d8078e0b6a01e383a28078e04de01e381f08078e01de07a280a4c062c0293002f00a4c07340293001b00a4c192c0293099d00a4c13440293044700a4c000c029301d100a4c035c029300b700a4c13240293086f00a4c17a4029304c300a4c17b4029304cb00a4c0fc4029304cf00a4c0fdc029302b500a4c2154029304cd00a4c036c029300dd00a4c0384029300e300a4c0394029301e300a4c07c40293020100a4c00c40293014900fec206403fb036900fec0dac03fb02f500fec0d4403fb04b500fec098c03fb097500fec25dc03fb08b900fec258403fb04b900fec0a7403fb036700fec275c03fb09d300fec135c03fb074900fec165403fb048900fec0a5403fb074500fec011403fb002d02b64052609960149806b805260036014981f8805260c960149800180526005e014980c5805260bda014982678052607ee0149806d8052601c6014980728052603c6014980f8805260402014980188052601c20149806e80526039a0149826880526088e0149826680526040a01498220805260c0e014981ef80526029201fd8131807f612ea01fd84b0807f6046a01fd84e9807f6047601fd83af807f604ba01fd8360807f603fa022381528088e0506071c80a4c132c0293001b00a4c0fc4029305ed00a4c133c029303f700a4c036c029300e300a4c0804029301e300a4c0f7c0293021f00a4c035c0293064b00a4c000c0293002f00a4c062c029300e500a4c07c40293003100a4c0384029304d100a4c111c0293028b00a4c02dc029304c900a4c09cc029302fd00a4c0d64029303af00a4c137c029308bf00a4c154c0293016100a4c0ea4029301490111c187c044707130111c030c044700690111c007c044707ef0111c1ea40447051103974087e00a6021f800081c52040300d70100c132c0403001b0100c0fc40403064b0100c000c0403002f0100c062c040305ed0100c133c040303f70100c036c040300e30100c0394040301e30100c07c4040300e10100c2154040308df0100c07340403099d0100c0744040300b70100c0ad4040304d10100c1334040303030100c0c5c040303df0100c098c040309750100c25dc040308b90100c0a74040303110100c275c0403061f0100c0c3c040300c30100c1ebc040300af023f407c6039a01f184ce807c6016e01f18090807c603a201f18264807c610de01f182f4807c6098601f1825f807c6097601f1825b807c6096601f18267807c607ee01f1815a807c610aa01f18266807c6099601f1842f807c605e601f1819b807c6067201f181a6807c609f201f181ef807c604c601f184bb807c6117201f18256807c6068e01f184eb807c609c201f1842c807c60c3e01f181a2807c6079601f1800f807c60f5e01f18029816d203c700e100f1c037403c7018b00f1c215403c7001b00f1c192c03c7002f00f1c237c03c701cd00f1c267403c704d100f1c111c03c700d700f1c02dc03c7000300f1c048403c704c900f1c21bc03c705e900f1c130c03c704bf00f1c12ec03c704b700f1c17b403c704cb00f1c0fc403c702b500f1c133c03c704cd00f1c0de403c7081b00f1c0cec03c704ff00f1c0d4c03c7030500f1c098c03c7097500f1c25dc03c708b900f1c12d403c7098d00f1c0a7403c709d700f1c12e403c7074900f1c122403c7037300f1c12f403c7027b00f1c1d1403c7016302604062e0036018b83258062e01ae018b805b8062e0006018b80908062e03a2018b80c58078e014e01e3805480d6a031704cf00c5c0fdc0317001b00c5c17b4031704cb00c5c0fc4031705a900c5c05d4031700e500c5c0384031700dd00c5c06040317085500c5c192c0317002f00c5c237c0317099d00c5c035c031700b700c5c000c0317012100c5c07440317029f00c5c0ac4031702b500c5c1344031700ed00c5c062c03c7014500f1c18c403c7062f00f1c18d403c7086100f1c238c03c701b100f1c00c403c707ef00f1c15bc03c7080500f1c1d1403c706f300f1c1fd403c7029700f1c0f0403c7015300f1c075c03c702f500f1c0d9403c7099b00f1c03f4117901d780728075e0f0601d780718075e0b0601d782658075e07be01d780028075e0fce01d783898075e0e3601d7843b8075e0796051480d8c038c036304c900d8c2154036304cb00d8c23940363030300d8c12c4036303df00d8c12d4036307e700d8c12e4036301a500d8c13040979) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b7002fc12cc00bf04f7002fc12bc00bf04e3002fc264c00bf04b1002fc12d400bf04b9002fc12f400bf04c1002fc154c00bf08bf002fc0bbc00bf04cd002fc081c00bf08d1002fc0b0400bf03d1002fc03bc00bf09e9002fc137c00bf0181002fc01ac00bf0035002fc080c00bf0753002fc1d1400bf0963002fc135c00bf02df002fc243400bf021d002fc24bc00bf01e1002fc0b3c00bf0055002fc017c022708cf0089c1d0c022708e70170403be0bda00ef8267803be07ee00ef8265803be07e200ef806d803be01be00ef806b803be058200ef8462803be07a200ef8073803be057a00ef8325803be059600ef842a803be099200ef8437803be0bd200ef8261803be097e00ef825d803be096e00ef8259803be09ee00ef8257803be09c600ef84c9803be096200ef825a803be097200ef825e803be098200ef82c1803be09a200ef816b803be01de011384008044e08360113808f8044e0fa2011382f88044e0dda0113839c8044e0186011381df8044e0b6a01138313816da01df03d10077c037401df04bf0077c12ec01df04b10077c12d401df04b90077c17b401df04cb0077c0fc401df00350077c080c01df07530077c1d1401df02830077c014401df09650077c09ac01df04d70077c10bc0f81002f842a800be0036002f805b800be0576002f83c48222a00370917016e4000e0006001b83f68255a000700d70001c0ad4000708550001c1344000704cf0001c1334000704cb0001c006c0007) (ReplayFast.packedGroup 2 0xbf04d1002fc111400bf00d7002fc0ad400bf0003002fc00bc00bf064b002fc02dc00bf0855002fc244c00bf02c5002fc17b400bf04cf002fc0fdc00bf04cb002fc0fc400bf00db002fc055c00bf00dd002fc037c00bf02bd002fc0b2c00bf04c9002fc21bc00bf05e9002fc130c00bf04bf002fc12ec00bf))))
def a14 : List (Nat × Nat) := [(1,0x7101f20f207082440fa020), (13,0x7f03f01f20c005102400fc040), (22,0x3811abcaa81c408f03c81c20d0058027412205e0278134092041016808003e019), (23,0x1c407e03e41e40e106002400fc040), (47,0x7101f20f2070830015a09f04e01f4060020), (216,0xe205041fc0a804c02000fc07d03880c005a018), (235,0x38814107f03f00fc07203881b00d406401e00e006002d0148064012006), (241,0x3811abcaa81c408f03c81c20d0058027412205e0278134092041014808003e019), (271,0x9400e006e0300148090032007)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fd006dc27941155005f842a8017e056a005f806b8017e0006005f80178017e0c96005f805b8017e1226005f815e8017e0596005f82648017e10de005f82f48017e0986005f825f8017e0976005f825b8017e0966005f827b8017e095e005f82718017e1326005f82588017e096a005f825c8017e097a005f82608017e0aa6005f845f8017e05de005f82f68017e0996005f81f88017e099e005f81fb8017e09a2005f806d8017e01ba005f80708017e01c6005f80728017e01ce005f80ba8017e00be0181849b8060611be01818163806060582018180188060601be018181698060601d2018182808060602920181827e8060603160181826f80606030201cd83188073602ae01cd83f7807360f5201cd83f2807360e8a01cd83798073604e201cd817080736052e01cd826b8073604d601cd810b80736120601cd812681a92031704d100c5c13340317020500c5c098c1275015782688055e099e015780c0818d2029304cb00a4c00c4029304cf00a4c0f7c0293021f00a4c044c029305b500a4c0f4c0293000503794044e00d20113831c81c5a01df03df0077c038c01df04cb0077c060401df07e700d2403a6099600e98018803a607e200e98267803a600ce00e98044803a607a600e981f2803a60de600e981dc81c5a01bf04cb006fc035c01bf02c1006fc00c401bf00e7006fc038401bf02bd006fc192c01bf02cb006fc215401bf04c9006fc21bc01bf05e9006fc130c01bf04bf006fc12ec01bf04b7006fc12cc01bf04f7006fc12bc01bf04e3006fc264c01bf04b1006fc0fc401bf04cd006fc110401bf02b5006fc037c01d300890074c140401d308a90074c03a401df04fd0075c0784124d00e9842a803a6132600e98258803a6096a00e9825c803a6097a00e98260803a60aa600e9845f803a601ae00e98264803a605de00e98325803a610de00e982f4803a6098600e9825f803a6097600e9815e803a6059600e9825b803a6096600e9827b803a6095e00e98271803a601c200e98073803a6011200e98280803a6115200e9826f803a6030200e98268803a603b600e98265803a6006200e980ba803a602ae00e98075803a601c600e9806e803a6129600e98256803a60bda00e981f8803a6099e00e981fb803a60b0600e98266803a601d200ef83f2803be0e8a00ef8379803be09ae00ef8000803be0b6a00ef8022803be0bca00ef81e6803be0f5200ef8246803be093600ef8170803be02be00ef8474803be119200ef820d803be07fe00ef8282803be0aee00ef8140803be028600ef846d80b7a01d304d10074c133401d302050074c133c01d304cb0074c0fac01d303ef0074c1f9c01d3021f0074c1ee401d308cf0074c16d401d3089f0074c179401d307c90074c04e401d302710074c0a0c01d307090074c0aa40b9d00df806b8037e058200df806e8037e10aa00df84c98037e096200df825a8037e097200df82648037e10de00df82f48037e098600df82678037e07ee00df82c18037e07a600df83a28037e0de600df826b8037e04d600df81dd8037e0a0a00df806f803a6000a02ce806fc133401bf0441006fc0ac401bf04cb006fc0a1401bf042f006fc093401bf07c1006fc07e40aa9008982f68022610620089826880226099e00898265802260b6a0089830a802260fde00898061816da00bf02b5002fc035c00bf0003002fc00bc00bf05ed002fc133c00bf03f7002fc132c00bf03f1002fc036c00bf00e9002fc038c00bf00e1002fc215400bf064b002fc02dc00bf0913002fc0af400bf02cb002fc132400bf086f002fc17a400bf04c3002fc12fc00bf04bb002fc12dc00bf04b3002fc13dc00bf04af002fc138c00bf0993002fc12c400bf04b5002fc12e400bf04bd002fc130400bf0583002fc134400bf04cd002fc0b1400bf005f0044c0b4c011307e10044c16fc011305b50044c037c011302c10044c2344011302c70044c00fc011300890077c00dc01df048f0077c1c0c01df05010077c11fc01df02e10077c0f1c01df03c10077c172401df09690077c01ac01df08b701754037e01ae00df815a8037e000600df80178037e0c9600df805b8037e10aa00df84898037e058a00df806e8037e01be00ef8264803be10de00ef82f4803be098600ef825f803be097600ef825b803be132600ef8258803be096a00ef825c803be097a00ef8260803be099600ef81f8803be099e00ef81fb803be0c0e00ef8268803be099a00ef81e8803be006600ef8308803be0e8a00ef8379803be0dea00ef816f803be09ae00ef8000803be078600ef814b803be09fa00ef8101803be049a00ef8035803be111202ea802fc035c00bf02b5002fc000c00bf002f002fc192c00bf00b7002fc215400bf0913002fc0b1400bf05ed002fc133c00bf03f7002fc132c00bf03f1002fc036c00bf0175002fc03a400bf00e1002fc037c00bf02bd002fc0b2c00bf04c9002fc21bc00bf05e9002fc130c00bf04bf002fc12ec00bf04b7002fc12cc00bf04f7002fc12bc00bf04e3002fc264c00bf04b1002fc12d400bf04b9002fc12f400bf04c1002fc154c00bf08bf002fc0bbc00bf04cd002fc110400bf0607002fc134400bf0445002fc017c01df02c70077c00fc01df00890077c140401df02050077c27a401df01db0077c137c01df01810077c01ac01df00390077c159c01df048f0077c1c0c01df02830077c0b8401df02710077c16ac01df05cf0077c078401df04850077c0b3c01df046b0077c10d401df00550077c10fc01df08cf0077c09d401df06230077c1bc401df02df0077c09bc0ef1008982678022601be008983ea80226007e008980758022601c2008984378022607ee0089826580226011200ef8400803be02be00ef83c6803be093600ef81eb803be00da00ef830a803be0b6a00ef801b81c0a011304cf0044c00fc011300eb0044c03a4011300e10044c0fdc011305830044c132c011300390044c159c011307030044c0164011306150044c022401df03d70077c189401df049b0077c0574113d) (ReplayFast.packedGroup 3 0x2f80178017e0c96005f805b8017e1226005f82648017e1326005f84378017e0962005f82f48017e0986005f825f8017e0976005f825b8017e00be0099804e8026605a60099805380266013200a38051802a605d600a98280802a6031604fc804ec2154013b0993004ec12c4013b04b5004ec12e4013b04bd004ec1304013b0553004ec22fc013b04c9004ec21bc013b05e9004ec130c013b04bf004ec12ec013b02ef004ec192c013b04cd004ec1104013b009d0054c1404015300a10054c137c015300eb0054c02a4059d00a1842a80286115209e8804ec1324013b086f004ec17a4013b04c3004ec12fc013b04bb004ec12dc013b0855004ec264c013b064b004ec0284013b009d006dc0bac01b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b3002fc215400bf04cf002fc132c00bf02bd002fc264c00bf0979002fc0b1400bf02c7002fc0b2c00bf02cf002fc0b5c00bf0965002fc0fd400bf03d1002fc00c400bf003f002fc036400bf04f7002fc202400bf0575002fc12bc00bf04e3002fc16d400bf0615002fc000400bf0703002fc01340de5002f8001800be01ae002f815a800be10aa) (ReplayFast.packedGroup 0 0x2fc132400bf086f002fc17a400bf04c3002fc12fc00bf04bb002fc12dc00bf))))
def a15 : List (Nat × Nat) := [(23,0x7101f20f207083000fa020), (47,0x1c407f02b815009e04e026012409003f00c0040010), (68,0x155038812e08f010406002f010007c032004), (78,0x7101fc0fc07c83c815a09003f0104062010), (80,0xe203e41e40f105782b4124090), (111,0x7102820fe07c83c815a09d04c02400fa041018008003e010), (116,0xaa81c409704b023c11802080f006002f016808003e019), (117,0x7101f80f005c02bc15a0a9), (119,0xed46af0e205040fa07102080c005a029), (137,0x12c08f027807c03c01d80c005a024010007c02c00b), (164,0x2aa071025812808f046013c03e01e00e006002d014808003e019), (171,0x71028207d038810405a015)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95818080256124203388033c035c00cf04c90033c21bc00cf05e90033c130c00cf04bf0033c12ec00cf04b70033c12cc00cf04cf0033c0fdc00cf08550033c132c00cf02bd0033c25e400cf02c50033c0b1c00cf02cb0033c0b4c00cf02cf0033c0bac00cf00310033c00fc00cf04f70033c0f7c00cf01450033c12bc00cf01290033c138c00cf001100fb4017e01ae005f82648017e10de005f82f48017e0986005f825f8017e0976005f825b8017e0966005f81468017e10aa005f82678017e0996005f802f8019e01320067806a8019e01460067806d8019e01b20067806e8019e03e6006780708019e13460067819a8019e063a006781908019e0666006782588019e09a60067827b8019e00ce009580a280256096a009584408025609720095825e802560982009582a980256012a00e384608038e11ee00e3803f8038e001e06aa804ac132c012b0031004ac0fd4012b04cf004ac0354012b0025004ac1bcc012b0823004ac01ec012b055f030d40096099e0025803380096004a009582658025601aa0095826880256099a009581f58025607a60095839b8025611620095804a8038e10f600e382db816d201c300250070c133c01c304cb0070c035401c300d70070c132401c3086f0070c17a401c304c30070c12fc01c304bb0070c12dc01c303f70070c215401c307d30070c247c01c304ff0070c0bdc01c303530070c240401c304f50070c12b409c100dd82648037610de00dd82f480376098600dd825f80376097600dd825b80376101a00dd83e980c7a01b700d7006dc133c01b703f7006dc215401b704cb006dc228401b70307006dc0c8c01b7036d006dc240401b703f5006dc00c4123100a382678028e099600a3806a8028e01ae00a382648028e10de00a382f48028e098600a3825f8028e097600a3825b8028e096600a3842a8028e014600db80128036e01b200db80048036e123e00db818e8036e064200db827b8036e11020892806cc0bfc01b307d301824026601ae009982648026610de009982f48026609860099825f8026609760099825b8026609660099814680266099e009981fb8026610aa0099826580266067a0099846e8026610be0099817980266066e0099819d802660602009980698026600ce009981e88026609620099827c802660032009981fa8026602e60099825a80266095a0099825c8026609c20099825e80266112600998260802660672009980f980266069a009980a2802660d560099803e8026600f600998414802660dda0099847b80266023e0099837980266006a0800802fc035c00bf04c9002fc21bc00bf05e9002fc130c00bf04bf002fc12ec00bf04b7002fc12cc00bf04cf002fc0fdc00bf0855002fc132c00bf02bd002fc25e400bf02c5002fc0b1c00bf02cb002fc0b5c00bf02d3002fc00c400bf003f002fc035400bf04f7002fc019c00bf04af002fc138c00bf020d002fc004400bf0525041840036005e000d83f68003609a2000d8221800360b0e000d8266800360882000d823780036051a000d8330800360cb2000d841d800360006000d806b80036099e000d81fb8003610aa000d8265800360dce000d83998003600be000d8006802660672009984518026606ba0099818180266063e0099806a80266004a009984808247a001b00d70006c000c001b002f0006c1fb4001b083b0006c161c001b04d10006c1334001b04410006c1964001b04430006c1984001b046f0006c0a34001b06e70006c1ccc001b005f0006c2654001b04cf0006c132c001b00990006c0354001b00a30006c0094001b000d006cc0ccc01b30317006cc0024123d000d826580036005e000d83f6800361076000d82c38003609a2000d8266800360882000d832c800360e66000d806b800360006000d8221800360cc2000d823780036051a000d83738003600be000d84ca800360132000d80518003600a2000d801280036099e000d806a8003607e6000d82648003610de000d82f4800360986000d825f800360976000d825b800360966000d81328003610aa000d800680366006200d98004803660ca200d982ba80366123e00d9815780366063a00d984598036609ee00d9844080366115e00d9837e803660df600d9814880366020200d9808380366020a00d9813780366065e00d9819580366065a00d9830980366045a00d98469803660dd200d9844380366087600d981218036608ba00d982938036603ba06768006c132c001b00a30006c0144001b00250006c133c001b00d50006c0fcc001b00d70006c1324001b086f0006c0fdc001b08550006c0bfc001b08e50006c0c64001b087f0006c00fc001b053d0006c12c4001b04d30006c12d4001b04b90006c12f4001b04c10006c003401b300a9006cc18ec01b305b5006cc209401b3008f0323402a6099e00a98265802a601aa00a98032802a6012200128006c133c001b003f0006c132c001b00510006c0354001b03f30006c0fdc001b03eb0006c0f64001b00a70006c00e4001b00370006c2004001b05b50006c057c001b01150006c0034115900a780128029e0e0600a780688029e00ca00a7803682242014704cf0051c132c014700d50051c0fcc014700d70051c0fdc014708550051c2284014703070051c0c8c014703d10051c00c4014700090051c25040147004d0379402660996009981f98026601ae009982648026610de009982f48026609860099825f8026609760099825b802660966009982678026607ee0099842a80266067a0099846e8026610be0099817980266066e009981a7802660602009981a68026601a6009980288026609620099827c8026609a6009981e88026600120099841580266096a009982568026609720099827080266097a0099826080266013200a383798028e0e7e00a384468028e006a00a382da8028e105a00a38031818a2013304b1004cc12d4013304b9004cc12f4013304c1004cc154c013304cb004cc133c013300d3004cc0fcc01330049004cc01840133008d004cc23640279) (ReplayFast.packedGroup 3 0x23806b8008e0992002384378008e0bd2002382618008e097e0023825d8008e096e002381fb8008e10aa0023801f8008e07a2002384908008e123e002383798008e09fe0023817b8008e06a6002380118026600920099827a8026611ea0099825681382003304cf000cc132c003300d5000cc035c003304c9000cc0fdc00330855000cc0bfc003305d9000cc21fc00330303000cc0c1400330317000cc00fc003303f3000cc0064013303df004cc0514013309eb004cc1c4c0133007d004cc01fc013307ad004cc21440133066b004cc045401330703004cc00e411910095806b80256099200958437802560bd20095826180256097e0095825d80256096e009582598025610aa0095846e802560676))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x98268800260012000f80118003e063a000f81908003e0666000f827b8003e07be000f80a28003e1102000f800b8003e0cd6000f84918003e001e008182da8020600a60081810f80206112a00818040802660fe20099806181c6a002f03d3000bc005c013306f3004cc01ec0e25002380048008e0996002380188008e07ea002382678008e01aa) (ReplayFast.packedGroup 1 0x98265800260062000981fa80026099e0009806a8002601ae000982648002610de000982f48002609860009825f8002609760009825b800260966000981fb8002610aa))))
def a16 : List (Nat × Nat) := [(4,0x3880fe07802b015009c04901f4060029010007c032011), (6,0x1c407f03e41e40e105682480fa020), (11,0x3600f0070030016809004001900b0044010005), (12,0x3880fe07802b015009c04c02480fa030010007c030011), (18,0x5540e201c40d803001780b404001f00c8054022008), (47,0x3880fe07903041620ae056027813809804902400fa020), (51,0x3880fe07802b015009e04e026012409003e80c0040010), (74,0xe203f81580a804f027013007d018008003c011), (83,0x155015003e01d80e006002f014809804802000f806802c011), (84,0xe805540e2047c1fc0ae05402600fc07101c00c003e018), (110,0x7101fc0ae05602a013807e01780a003e011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ef0003c013c000f00630003c023c000f01690003c0364000f03a10003c001c01b70615006dc1c0c01b70701006dc00dc01b7006d02da4001e01ae0007842a8001e056a0007800d8001e1306000781c88001e099e0007801f8001e0012000781cd8001e0996000780908001e06fe000780698001e009e000784018001e0236000781f98001e10260007825e8001e0982000782648001e10de000780038036e077600db81c68036e13d600db84c78036e109600db84008036e072a00db80af8036e01ea079e806cc132c01b30051006cc0fcc01b304cf006cc034c01b303f7006cc05fc01b307c9006cc190c01b3017d006cc054401b303bb03f34028e023600a382658028e00a200a381f98028e099e00a380698028e10de00a381fb8028e09a200a381f58028e07de00a381ec8028e07ae00a384258028e0c2a00a382c68028e00ca00a380488028e02d600a384348028e0e0200a382ae8028e018a00a380378028e081a00a383928028e0816089e804cc046c013304cf004cc00fc013304cb004cc0144013303f3004cc034c0133086f004cc0fdc01330583004cc1344013304cd004cc0264014706ef0051c013c014700630051c023c014707150051c1ae4014703ed0051c0f84014706150051c1c04014707570051c03140147040d049f4026607d6009981ec8026607ae0099838a8026610960099830a8026600ca058c804ac0fac012b03d9004ac1c54012b084b004ac019410810081806b802060046008181a1802060996008182678020610aa0081815a802060036008180908020606fe008180698020609a2008182228020605120081817d8020606ae008182648020610de008182f48020609860081825f8020609f60081825a8020609620081827a80206095a008182708020610260081825e8020609820081800480206073600818266802060882008181868020600be0081819480206033e008180338020606c2008180f680206085e008184cc802061216008180ee8020608ba0081849980206048e008180e9815fa00cf04cb0033c00c400cf03f50033c133c00cf00d30033c134400cf02850033c014400cf08090033c15d400cf05b50033c185400cf00010033c019c010306f30040c01340103008d0040c1c0c010300c302fb4019e07d6006781ea8019e0e2a006784258019e00ca066c802fc132c00bf0031002fc133c00bf03f7002fc00fc00bf011b002fc197400bf03d1002fc1bbc00bf084b002fc013c10810023842a8008e056a0023806b8008e0036002382688008e099a002381038008e0046005f80e28017e0366005f80178017e0306005f80c48017e0c02005f824181a1a005f04cd0017c06cc005f01c50017c1344005f02070017c1104005f08550017c1a84005f06bb0017c223c005f04270017c0704005f060103434008e00120023806b8008e07360023842a8008e056a0023800d8008e133a002381948008e0236002382688008e088a0023817d8008e06ae002382648008e10de002382f48008e09860023825f8008e09f60023825a8008e09620023827a8008e095a002382708008e10260023825e8008e0982002382668008e0882002382678008e07ee002382658008e061a002381e88008e0046002f8142800be03da002f8485800be0346002f81c8800be1132002f812f800be0742002f8024800be02d2002f80bf800be0286002f83a0800be1336002f83ec82002004700d70011c2154004702b50011c006c0047099d0011c0ca40047030d0011c0f44004700090011c0e6c0047011b0011c1334004704d10011c081c004704cb0011c133c004701210011c0dfc004700d30011c0bec004703570011c13240047086f0011c17a4004704c30011c12fc004704fb0011c12d4004704b10011c13d4004704ad0011c1384004708130011c12f4004704c10011c0ec4004703a50011c134c004703f70011c0d84004709670011c0064004700230017c0e84005f09830017c0e44005f002f002fc09dc00bf0035002fc00cc00bf05b5002fc01b400bf0739002fc05cc00bf0049002fc023c00bf07ff002fc202c00bf07cd002fc002c00bf0395002fc0e3400bf047d002fc241400bf05cb002fc0704089d002f8437800be0032002f81e8800be0236002f8265800be099e002f8069800be07ee002f80178017e0002005f82da8017e00da005f839c8017e02e6005f80248211a005f03d10017c132c005f03f50017c046c005f04cf0017c034c005f086f0017c0fdc005f05830017c1344005f09250017c1bcc005f07150017c1ae4005f00490017c0234005f00b50017c059c005f03ed0017c0f8c005f07c30017c02cc005f00c30017c031c005f040f0017c178c005f07250017c1044113d002382658008e12ce0023800c8008e0236002382a98008e099e002381fb8008e02fe002380078008e001a00238019816d2003304cb000cc0fd400330005000cc0f8400330925038a400360996000d81fa800360aea000d800680066000205b48007c0f44001f04cb0007c0fd4001f04cf0007c034c001f006d0007c05ec0e71000d81e8800360996000d81fa80036099e000d8069800360aa6000d8492800360de6000d8419800360092000d80468003602aa00f68004c1334001304410004c035c001304d10004c133c0013002f0004c161c001307ed0004c110c0013046f0004c09940013020b0004c0024001b025b0006c02dc001b04930006c1904001b05f90006c122c001b05f50006c08f40d1500098017800260fda0009841d8002601ae00098004800360cc602f08004c035c001304c90004c21bc001305e90004c130c001304bf0004c12ec001304b70004c00bc001307ed0004c1344001304430004c161c001304cd0004c11040013046f0004c0a34001306610004c19640013083b0004c000c001304cf0004c0fdc001308550004c132c0013000d0004c017c001307630004c07a4001300670004c0254001300190004c0fd4001300310004c0024001f08a30007c2034001f031f0007c24041231) (ReplayFast.packedGroup 4 0x5181428014601ae005180038014606e20051817d8014606ae0051842a80146099200518437801460bd20051826180146097e0051827d80146096a005182588014609ea005182568014609c20051840980146097a0051826080146056a0051800d801460012005181cd80146099e005181fb801460996005181bf80146129a005184b38014601a60051802880206061a008184c880206005e008181ca8020604d60081843a80206012607ca8028c09f400a303df0028c132c00a303f30028c160c00a304cf0028c0f4400a300190028c0144010300010040c16d4010300410040c00440103052f049c4014604fa0051826580146124a07ca8003c2154000f02b50003c035c000f001b0003c1334000f04410003c1344000f04450003c0204000f00230003c0ca4000f00070028c0d8400a3018d0028c07b400a3042f0028c243c00a307710028c1b3c00a308990028c177400a305df0028c091c00a309990028c11940cf9002382688008e088a002384fb8008e033e002380de815aa000f04cb0003c035c000f08550003c0ad4000f001b0003c0484000f037f0003c0144000f00810003c008c000f03430003c133c000f00d30003c0bec000f03570003c1324000f086f0003c17a4000f04c30003c12fc000f04fb0003c12d4000f04b10003c13d4000f04ad0003c1384000f08130003c12f4000f04c10003c0e94000f04d30003c0024000f039b0003c0fdc000f003f0003c046c000f00990003c028c000f))
def a17 : List (Nat × Nat) := [(3,0x7101fc0f9079030015a09203e8100060020), (4,0x3880f907903840fa020), (6,0x1d00e046af2aa071015c0ad0540270130080038818407803001780a404c02000e806402c00a), (7,0xe806ed31a071015c0a8038817007802f010007403200b), (12,0x3811abc38809c03080c00520260100074032005), (17,0xe203e41e40ad04e8264124091), (23,0xe203e41e409f04c8248122088), (40,0x3880fe07c83c81800ae04f82480fa04001800a404001d), (47,0x1c08d5e1c407001f40c203e010007c03a019), (51,0xe046af2aa07101c009e04c018406002f014808003e019), (74,0x3811abc1c006101f00ec070030014809804001f00e805802a008), (76,0x3b51abcaa81c407002b813c07d03080c005e029010007c03a008), (81,0x3b51abcaa81c407002b813c07d03080c005e029010007c03a015), (108,0x1da8e806af2e807102f812e09402b812407d03881840b803001780a403e009)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c9007ac0e9401eb04d3007ac215401eb02b5007ac006c01eb03f7007ac160c01eb04d1007ac012401eb007b007ac023401eb00b5007ac059c01eb0611007ac1bbc01eb0739007ac194c01eb07b3007ac21d401eb047b007ac1c0401eb0391007ac031c01eb05b5007ac0e5401eb061b007ac0f1401eb0215007ac0e8401eb0571007ac07d401eb08f3007ac276c01eb02b9035f4039e07a200e782658039e07ea00e782678039e01a600e782668039e015e00e780588039e137a08468071c0634005d0051806b80146000e005181b88014605f6005181ab8014610aa005182648014610de005182f48014609860051825f8014609f60051825a8014609620051827a80146095a0051827080146074a0051826980146056a0051800d80146001200518266801460882005182688014600a200e381948038e088e00e384ce8038e01c600e78073803d613ee00f580e5803d6084a00f580de803d60eda00f582b5803d6033600f58238803d6030600f580da81aea01cf04cf0073c132c01cf00d70073c0d0c01cf00d50073c0f7c01cf03f30073c0a1401cf08130073c12f401cf04c10073c0e6c01cf04c90073c21bc01cf03f70073c160c01cf030d0073c00c401cf00550073c038401cf05750073c000401cf05b50073c011401cf00690073c036c01cf07490073c18e401cf084b0073c106c127100db82678036e099600db806a8036e07ee00db80268036e00fe00db80668036e0e8200db84228036e0c6e00db80af8200200ab03df002ac132c00ab03f3002ac154c00ab04cf002ac0fdc00ab0053002ac015401b708f3006dc039401b70005006dc16d401b700db0073c01a401cf084b0073c1c6c01cf007b042240396099600e5801880396099e00e5806a8039607ee00e582c18039609a200e5848d803960de600e5842580396009a00e5803d8039608fe00e5806181c6a01c700d70071c215401c702b50071c006c01c700510071c0ca401c7099d0071c0d0c01c704d10071c111c01c700070071c0dc401c702fb0071c0d5c01c704c90071c21bc01c705e90071c130c01c704bf0071c13ec01c704b50071c12c401c704f50071c12b401c704e10071c204c01c704bd0071c130401c703a50071c134c01c700090071c0e6c01c704cd0071c110401c702750071c019401c7030d0071c27dc01c701cb0071c06f401c7076d0071c15ac01c7019b0071c11c401c701830071c06d40d75006582678019609960065806a8019607be006581f9801960aa6006581fb801960b06006580188019607aa006581e98019610960065806d8019601c200658000801960b6a006580228019600d2006583a48019600ca00e3803f8038e017200e3838e8038e0e3600e380598038e081e08f28070c132c01c300310070c133c01c300d50070c0fcc01c307150070c018401c300650070c210c101500db82678036e099600db806a8036e07be00db81fb8036e00a600db802a8036e0b6a00db84798036e008a00db80348036e0e9200db803f81c6a00a300d70028c001c00a303710028c0f7c00a304cb0028c0fcc00a302fb0028c0d5c00a308550028c132400a3086f0028c17a400a304c30028c12fc00a304fb0028c12d400a304b10028c13d400a304ad0028c138400a308130028c12f400a304c10028c0e9400a304d30028c002400a3039b0028c131400a304cd0028c110400a304cf0028c0fdc00a305830028c046c00a300810028c0c3400a30051006dc0d0c01b700d5006dc27ac01b7003f006dc212c01b70095006dc09ac01b700e1006dc1e3c01b7004f006dc018c01b70503006dc200c01b7047f006dc0ab401b70801006dc02bc01b70299006dc036c01c7071d0071c223c01c704290071c0a9401c704f30071c09740d8500e1806b80386099200e1843780386073600e1840980386097a00e182608038606e200e1804a8038604d600e182658038607e600e181ef8038613d600e1842580386099e00e1801f8038601aa00e1804080386061a00e1808d803860aa600e181fb8038604ea00e181eb80386012600e1806d8038600c600e180328038610a200e1823f80386002200e1801b816d201b70813006dc12f401b704c1006dc035c01b7039b006dc132401b7086f006dc132c01b703f3006dc27ac01b7084b006dc133c01b700d5006dc131401b704cd006dc110401b70583006dc1ebc01b7071d006dc0e3401b702a5006dc08c401b706a3006dc09dc01b701fb006dc06dc01b70841006dc1b0401b7085d006dc02e401b70131006dc0ae401b704f3006dc02cc01b7040302e2402560996009581f98025607be009584f58025610960095826780256007e0095806a8025602360095826680256012a00db83c78036e009e00db80318036e08fe00db805781ef2012b04cb004ac0fcc012b03df004ac27ac012b084b004ac133c012b00d5004ac046c012b0553004ac0fdc012b03d7004ac024c012b0715004ac025401b70063006dc00dc01b70851006dc00440b69009382678024e09960093806a8024e099a009380578024e00a60093802a8024e0b6a009384798024e002205328028c035c00a304c90028c21bc00a300090028c0e6c00a303a50028c134c00a308130028c12f400a304c10028c0bec00a303570028c215400a305e90028c130c00a304bf0028c13ec00a304b50028c12c400a304f50028c12b400a304e10028c001c00a303710028c020400a3030d0028c0ad400a3001b0028c134400a304cd0028c081c00a300510049c06ac012701c50049c06cc0127002f0049c1a1c012701830049c062409050081813e8020607be008182658020607e6008182678020607ee008182c18020607a2008180408024e0002009380028024e0b6a009380208024e0022009380348024e0a5e09388040c0f440103011b0040c09f4010303df0040c132c010303f30040c154c010304cf0040c0fdc010304d10040c1334010309250040c1ef4010300af0040c0154010306f30040c23cc010300490040c01ec010306ef0040c030c0e35) (ReplayFast.packedGroup 3 0x3a5001ec134c007b0009001ec0e6c007b03f7001ec160c007b04cd001ec2674007b0329001ec046c007b00e3001ec0c34007b03f5001ec0f44007b0173001ec039c007b00f5001ec1d04007b0847001ec202c007b0801001ec1ffc007b0033001ec00f40083041b0020c03dc008305b50020c010400fb0011003ec1ce400fb052d003ec24e400fb007d0080c21d40203047b0080c1c04020303e70080c1aac020303950080c0aa40203061b0080c09c4020302a70080c26b4020302150080c219c020303a10080c093c0bdd00f781f2803de077a050e807ac002401eb00d7007ac0e6c01eb0329007ac046c01eb04cb007ac133c01eb00d3007ac0dc401eb0813007ac12f401eb04c1007ac154c01eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cb001ec133c007b00d7001ec2154007b02b5001ec006c007b0051001ec0d84007b01d1001ec0dfc007b00d3001ec1324007b086f001ec17a4007b04c3001ec12fc007b04fb001ec001c007b094d001ec0dc4007b02fb001ec0d5c007b04b5001ec12c4007b04f5001ec12b4007b04e1001ec204c007b04bd001ec1304007b0553001ec0ec4007b) (ReplayFast.packedGroup 0 0x7b))))
def a18 : List (Nat × Nat) := [(30,0x7101fc0f9079030013e09203e8100060020), (40,0x7101fc0f9079030012407d02000c0052020), (42,0x3a01c08d5e5540e203800fa06101800b4052027010007c032014), (50,0x1d00e046af2aa07101c007d03080c005a029010007c032015), (64,0xe8070235795503880ac03e818406002d014808003a019), (73,0x1d00dda5540e202b00fa05e01800b4052027010007c03a004), (74,0x3a01c08d5e5540e2038015807d03080c005a029010007c03a008), (109,0xe046af0e2047c0fa06101800b404802000f806402800b), (112,0x3811abc38806101800a404c024010007c032008), (113,0xe203e41e40a904f8264124091), (114,0x3811abc3880e003e81b00c203801800b404802000f8064028008), (115,0xe046af2aa07100c205c02d00f005e02d013808003a019), (123,0x6a01d00b805802a80f00700320168050012005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b70080c1174020302510080c27c40203067b0080c10e4020304330080c09bc020301970080c136c020300050080c1e6c0203088d0080c1c7c020305e70080c0a5c020302a50080c1b8c020306c30080c0974089d00f58265803d6099e00f5806b803d610aa00f5815a803d6003600f58090803d606fe00f58069803d609a200f58222803d6000e00f58146803d605f600f581ab803d6099200f58437803d60bd200f58261803d6097e00f5827d803d6096a00f58258803d609ea00f58256803d609c200f58409803d6097a00f58260803d6001200f581cd803d6099a00f58220803d607ee00f58303803d607d200f581f7803d604ea00f5801e803d6068600f5807a80406061a010180118040606520101808d80406007e010181ec8040607ae01018425804060c2a010182c6804060c32010180278040601220101805c80406019a010180988040602d6010181378040600a20101824d8040602be010184008040602020105821780416031a010584cc80416087e010583bf8041603ba01058235815f2020304cb0080c00e4020300090080c035c0203039b0080c046c020304cf0080c0dfc020300d30080c13240203086f0080c17a4020304c30080c12fc020304fb0080c2154020302b50080c006c020305830080c259c020301ad0080c1c2c020300b30080c0e84020302a90080c100c020307210080c11e4020302b90080c0a44139d00f5806b803d610aa00f5815a803d6003600f5801e803d6068600f5813a803d6099600f58267803d6024200f581bf803d601a600f58268803d6088a00f58003803d6051a00f58409803d6097a00f58260803d6099200f58437803d60bd200f58261803d6097e00f5827d803d6096a00f58004803d6073600f58266803d6088200f58303803d600be00f58194803d6033e00f5807a80406050a010182178040613320101848580406087e010180ee8040608d6045c807ac002401eb00d7007ac0e6c01eb0007007ac0a3401eb03ef007ac215401eb02b5007ac006c01eb04c9007ac21bc01eb0813007ac12f401eb04c1007ac132c01eb04cf007ac048401eb037f007ac034c01eb003d007ac0d0c01eb005f007ac0ca401eb019f007ac0bec01eb0357007ac17a401eb04c3007ac12fc01eb04fb007ac12d401eb04b1007ac13d401eb04ad007ac138401eb03d3007ac185401eb0031007ac0f5401eb084b007ac1c3c01eb016b007ac014401eb00b9007ac024401eb004d007ac0fa401eb0553007ac0e9401eb04d3007ac0fdc01eb0583007ac0d8401eb0967007ac027c01eb070b007ac0e8401eb02a9007ac15c401eb0983007ac0e4401eb0119007ac03d4020307250080c04fc0203014702f5403d6001200f5806b803d6073600f5808c803d6102600f5825e803d6098200f582a9803d6099200f581d2803d609a600f5842a803d6056a00f5800d803d610de00f58267803d607ee00f58265803d602ba00f580af803d60bd600f58405803d6028e00f58005803d60aee00f581c6803d6057200f581128273a00a304d10028c111400a304cf0028c0fdc00a302870028c031400a3067b0028c0a9c00a307250028c048c0e4d003d813a800f6099a003d8220800f610aa003d8268800f6040e003d84ce800f60652003d81e8800f6061a003d80e2800f60366003d8017800f61256003d84bd800f60312003d80e0800f60c0206868003c035c000f02fb0003c0d5c000f08550003c1324000f086f0003c17a4000f04c30003c12fc000f04fb0003c12d4000f04b10003c13d4000f04ad0003c1384000f08130003c12f4000f04c10003c0e94000f04d30003c0ad4000f001b0003c0024000f039b0003c1344000f04cf0003c001c007b0371001ec0144007b0361001ec0744007b037f001ec2534007b003d007ac0d0c01eb00f50080c01640203030d0080c0404020b06150082c02bc020b03290082c111c020b09f70082c072c020b04250082c0234020b01bd0082c066c0db500af8265802be099e00af8069802be099a00af808d802be007e00af83c7802be009e00af8047802be0e0600af805781c02020300d70080c0c34020303710080c133c020303f70080c099c0203008d0080c0ca40203003f02984023610aa008d826880236099a008d80e580236084a008d83d8802360eda0470802cc132c00b304cf002cc034c00b30553002cc21bc00b303f7002cc00c400b3007b002cc194c00b300590046c0404011b06150046c0344011b07010046c011c011b008d0082c1d04020b08450400404060996010181fa80406099e010180698040607ee010182c18040607ca0101838d804060e2e010184798040607720101837980406011a0101805a804060ae2047a802cc132c00b304cf002cc034c00b30553002cc0fdc00b300590080c015c020308f30080c1c6c0203089f0080c0f940203015d0080c16d4020308310080c0114020300cd024d401ee0996007b8018801ee099e007b803d8040600fe010183a080406108a010184218200201eb00d7007ac00f401eb0343007ac133c01eb04c9007ac21bc01eb05e9007ac130c01eb04bf007ac13ec01eb0007007ac215401eb02b5007ac006c01eb0051007ac0d8401eb01d1007ac253401eb037f007ac0dc401eb02fb007ac0d5c01eb04b5007ac12c401eb04f5007ac12b401eb04e1007ac204c01eb04bd007ac130401eb03a5007ac134c01eb0009007ac0e6c01eb04d1007ac133401eb0275007ac010401eb030d007ac01f401eb0329007ac111c01eb09f7007ac072c01eb01bd007ac1ec401eb076d007ac1b6c01eb019b0238401f607d6007d81f4801f60996007d8267801f601a6007d81fb801f604fa007d808d801f613d6007d801f801f607ae007d8425801f60c2a007d82c6801f60c32007d8048801f60022007d82db816d2008303eb0020c132c008304cf0020c034c008305530020c0fdc008300310020c0f54008303d30020c212c008306150020c1c3c0083007f0020c0244008306530020c18b4008307010020c01640bd5) (ReplayFast.packedGroup 3 0x6d80c2801b603a6077e8031c133c00c700d70031c215400c702b50031c006c00c701210031c0dfc00c7006f0031c132400c708130031c12f400c704c10031c132c00c703f50031c160c00c700070031c0a3400c703f70031c0a1c00c700f50031c134400c700c50031c111400c700090031c0e6c00c703290031c046c00c700c30031c1bbc00c709070031c106400c7089f0031c0a8c00c7086f0031c106c00c700490031c1d0400c708010031c0a6400c702ad0031c27bc00c700630036c020c00db006d0080c0bec020303570080c17a4020304c30080c12fc020304fb0080c12d4020304b10080c13d4020304ad0080c1384020304cd0080c11040203009f0080c0e84020309830080c1d940203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d8059801b60b6a006d8063801b604de006d8157801b604d2006d82ef801b6054e006d8128801b60e4a006d835f801b610da006d8156801b6057206c6800ec0014003b001d0036c202c00db0049039a4018e09a2006382228018e10aa0063815a8018e01ae0063800d8018e099a006382208018e050e00638031801b606c2006d84cc801b60bba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d8265801b607ea006d8266801b60882006d8267801b607ee006d842a801b60b06006d8268801b6108e006d8024801b6016a006d80b3801b60e72006d8377801b60e6a) (ReplayFast.packedGroup 0 0x1b60236))))))
def a19 : List (Nat × Nat) := [(3,0x3880fe07c83c818009203e8100060020), (14,0x70235781f40c205a02680dc05202000e8064028005), (30,0x7101fc0f9079030013e09204881f8080015), (32,0x7403811abcaa81c407002b00fa06101800bc05a02a010007c032015), (40,0x1c40be02c015a08c03e81d00c202b), (44,0x3b51d00d5e5540e202b00fa06101800bc05a02a010007c032014), (49,0x1c407f03e41e40c0056827012407d02000ac040019), (54,0x70235795503880f907903c41600ad04901f40c205a01f009804001d00c8058028004), (61,0xe046af0e204b40c203e010007c032014), (62,0x3811abcaa81c407002780fa06101800bc05a02a010007c03a015), (70,0xe202a413a0990490244108018), (87,0x7100fa06101800bc05402000f807402800e), (122,0x7101fc0f9079030015a09203e8100040015)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81cd8002e0992000b84378002e1026000b825e8002e0982000b81ea8002e099e000b82658002e10aa000b815a8002e0036000b801e8002e0686000b806a8002e0062000b80038002e003a000b81b88002e07de000b84258002e0046000b80238002e1002000b80848002e0ffa000b81e88002e0652000b81e98002e04ea000b81f58002e07ea000b817d8002e06ae000b82f48002e0986000b825f8002e09f6000b825a8002e0962000b827a8002e095a000b82708002e0aa6000b81d28002e09a6000b82668002e0882000b81fb8002e0b06000b82688002e012e000b80528002e1022000b81d08002e040a000b80148002e008a000b80268002e00fe000b805c8002e1016000b80598002e0332000b8005800560002001581578005611e6001581c6800560b6a0015838c8005604920015842e8005604de0015800a8014e089e0053847680e42008b08010022c132c008b00310022c133c008b00d50022c154c008b03f70022c1344008b08030022c1c3c008b00c70022c011400a709970029c02d400a701670029c066400a708f30029c1c9400a701230393400a6061a002981a1800a6006200298141800a600ba00298029800a60c9a002982a7800a60b6a0029801480e52004704cf0011c132c004700d50011c0fdc004704d10011c030c004700c50011c01cc004707490011c05ac004707250011c048c0e4d001d800380076051a001d806b8007605f6001d81ab8007610aa001d82648007610de001d82f4800760986001d825f8007609f6001d825a800760962001d827a80076095a001d827080076056a001d800d80076099a001d82208007609a2001d8222800760242001d807a80076003a002380118020e0652008380178020e01060085821780216031a00858487802160ede008583b8802160f0a0085848a802160bba0085823880216084e06d28041c133c010700d70041c0d0c0107003f0041c00240107039b0041c132c0107037f0041c034c0107011b0041c1e3c0107004f0041c200c010700cb0041c023c0107028d0041c204c010704bd0041c1304010705530041c1324010703a50041c134c0107086f0041c17a4010704c30041c12fc010704fb0041c2154010702b50041c006c010703f70041c1344010703610041c259c010703f30041c027c010703a10041c01bc0107049b0041c05740107015f0041c2004010709eb0041c0a04010703e10041c0f8c010709f10041c18540107086d0041c13740107058d0041c1c2c010704eb0041c0494010702a90041c094c010703950041c086c0d5d006f8267801be0236006f83c7801be009e006f8265801be01a6006f8268801be088a006f81fb801be0b06006f8143801be018a006f8042801be13de006f82c6801be13d6084a8017c2154005f04d10017c1334005f02070017c0714005f01b30017c00bc00df01830037c062400df04830037c18040d0d001d826880076088a001d814480076000e001d81468007601ae001d82648007610de001d82f4800760986001d825f8007609f6001d825a8007610aa001d815a800760036001d8266800760882001d800e801be033e006f80378020e085e008384cc8020e0efa008380dc8020e03ba0083844c8020e0cfa008384998020e048e008380e9815fa00df04cb0037c035c00df030d0037c215400df02b50037c006c00df001d0037c267400df03430037c00c400df019f0037c03d400df04cf0037c048400df037f0037c034c00df00070037c0a3400df02fb0037c0d5c00df04c90037c21bc00df05e90037c130c00df04bf0037c13ec00df04b50037c12c400df04f50037c12b400df04e10037c204c00df04bd0037c130400df00090037c0e6c00df03f70037c134400df03610037c259c00df009f0037c0e8400df09830037c0e4400df01190037c018c00df00610037c185400df00470037c01b400df004d0037c059c00df08310037c1c0c00df066d0037c16d400df00c70037c212c00df02690037c106c00df05df0037c0a9c0e49006d83a0801b6108a08008023c0fdc008f015f0023c011c00db08430036c0334093500618265801860062006181fa80186099a0061822080186099e006181fb801860b06006180028018607c200618379801861236006180268018600c2006d805a801b6025a006d8283801b61096006d8421801b60e3e006d8059801b6055a006d8400801b6054a006d8157801b60212006d8363801b6057207208031c132c00c700310031c0fd400c704cf0031c034c00c704d10031c111400c7028d0031c215400c705830031c133400c702870031c030c00c700850031c19ec00c707030031c094400c7004d0031c02e400c7054b0031c21b400c7089700594007601ae001d8186800760996001d82678007610aa001d815a800760036001d80908007606fe001d80698007609a2001d822280076000e001d81468007605f6001d81ab800760992001d8437800760bd2001d826180076097e001d827d80076096a001d82588007609ea001d82568007609c2001d840980076097a001d8260800760012001d81cd80076099a001d82208007607ee001d8194800760236001d80318007602e6001d800e801b6050a006d8485801b60346006d81c8801b61132006d812f801b60db2006d81d0801b60092006d8097801b602d2006d80c9801b602fe006d80a1801b60fb208e0800ec133c003b04cb000ec035c003b0855000ec0ad4003b001b000ec0484003b037f000ec034c003b030d000ec0ca4003b0063000ec05cc003b0009000ec0e6c003b011b000ec0fd4003b00f5000ec001c003b028d000ec0bec003b0357000ec1324003b086f000ec17a4003b04c3000ec12fc003b04fb000ec12d4003b04b1000ec13d4003b04ad000ec1384003b0813000ec12f4003b04c1000ec0fdc003b0583000ec0d84003b0967000ec027c003b03a1000ec260c003b0391000ec007400db006d0037c00d400df00330037c200400df05b50037c106c00df010d0037c1ce400df00490037c19540a05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c30005c12fc001704fb0005c12d4001704b10005c13d4001704ad0005c1384001708130005c12f4001704c10005c0ad40017001b0005c00240017039b0005c1334001704410005c1344001704cf0005c132c001703ef0005c09d40017003d0005c0f44001703d50005c0f4c001703430005c0ca40017084b0005c0354001700310005c111c001700230005c011c001708010005c04240017000b000ac0d84002b01d1000ac0dfc002b009b000ac1854002b03a1000ac19b4002b054f000ac092c002b0131000ac09ac002b06cf000ac1b44002b043b000ac10c4002b01f9000ac074c002b06c7000ac11c4002b02b9000ac06ec002b0195000ac1c84002b029b036f4002e01ae000b81868002e0012) (ReplayFast.packedGroup 2 0x56051a001582668005608820015842a8005609a2001582678005609960015814380056018a00158039800560d62001582e8800560d7e001580fc800560c1e0015815c81242001700d70005c0c340017001d0005c0dc4001700070005c0a34001702fb0005c0d5c001708550005c13240017086f0005c17a40017))))
def a20 : List (Nat × Nat) := [(5,0x7101fc0f9079030013009203e8100040015), (10,0x1c40be03e41e40f105f02bc11c07d02e00c405a02b), (14,0x3880fe07c83c81800ad04901f4080020), (17,0x7100fa074030817806202d015808003e019), (20,0x2aa03f81e20c005f02bc13c09804881f80bc05802000f806e031014809c040004), (23,0x7101f20f204f8264124091), (34,0x7403811abcaa81c408f01f40e806102f01680a802d013008003e019), (35,0x7d030816c07c03b015008003e016), (48,0x3811abc3880f907001f40c205c01f00a404c02000f8064028005), (49,0x1c407c83c81e20ad04c023007803101780ac052026010007c032014), (54,0xe046af08c01840b4037010007c032014), (55,0x70235787101c00ad04f02440fa06101c00c405e02b010007c03a014)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3710000c001c0003028d0000c0bec000303570000c2154000304c90000c21bc000305e90000c130c000304bf0000c13ec000304b50000c12c4000304f50000c12b4000304e10000c204c000304bd0000c1304000303a50000c134c000302b50000c006c000300090000c0e6c000304cd0000c1104000305830000c1344000304cf0000c132c0003030d0000c0fd40003000b0000c00cc000303430000c0354000300310000c017c000303290000c111c00030001000fc0d84003f01d1000fc0dfc003f094d000fc026c003f0047000fc0e84003f006d000fc092c003f004d000fc02d4003f0005000fc0a6c003f0119000fc045c003f0391000fc212c003f07fd000fc0684003f0221000fc1d24003f070f000fc09ec003f0271000fc021c003f06df000fc1acc003f00b3000fc10f4003f042d000fc0644003f02af000fc1af40d85000582658001600da000580b380016025a0005805a80016009a0005801880016099e0005806a8001607ea000581fb800160b060005826880016000a001f820d8007e0a0e001f81f28007e00ee001f830a8007e0e4a001f806381c0a000b04cb0002c00c4000b04cf0002c0354000b03f50002c1334000b04410002c160c000b084b0002c2004000b070f0002c0424000b00870002c1c84000b00b30002c0114000b02b90002c0abc000b02ad03634000609a20001806b800060012000182648000610de000181cd8000610260001825e80006098200018267800060996000180198000606860001806a80006061a0001802f800060652000182238000600160001803d800060062000181fa80006003a000181b880006000e000181468000605f6000181ab8000610aa000182f48000609860001825f8000609f60001825a8000609620001827a80006095a0001827080006056a0001800d80006099a000182208000607ee000182c18000607be0001804b80006014a000184088000607420001800080016008e0005803680016009a0005805a80016025a0005828380016055a0005820d80016109600058400800160ffa000583a4800160e1e000580848001604f60005813880016000a001f814d8007e0246001f808c8007e113a001f81c88007e0522001f80d08007e138a001f828d8007e0d66001f836f8007e049e001f82168007e089e001f800f800a6016600298157800a60d860029835e800a60422002980c3800a60d9200298109811c2003f04d1000fc1334003f0205000fc132c003f0283000fc02c4003f064d000fc1e9c003f00fb01ca4001601ae00058186800160012000581cd800160992000584378001610260005825e80016098200058267800160996000581a18001601aa0005801880016008e0005820d80016100200058084800161096000581568001609a200058266800160bd20005826180016097e0005827d80016012e0005840880016040a00058052800160742000581ef8001607ea0005842a80016056a0005800d800160882000581fb800160b060005823c800160e420005815c8001602ca000584e2800160e32000581c880016003e00058081800160052000581c68001601660005815781ba2000304cb0000c00c4000304cf0000c0354000303f50000c1344000302870000c030c000300690000c1914000303950000c123c0003004d0000c1bcc000300010002c00140b6900338005800ce09960033806b800ce061a003381fa800ce003a003381b8800ce000e00338146800ce05f6003381ab800ce10aa00338264800ce10de003382f4800ce09860033825f800ce09f60033825a800ce09620033827a800ce095a00338270800ce10260033825e800ce0982003381d8800ce056a0033800d800ce0012003381cd800ce099a00338220800ce099e003381fb800ce0b06003384ce800ce06520033808d800ce00a6003381b0800ce03a2003381bf800ce129a00338069800ce0136003380b9800ce074200338125800ce006a00338400800ce0ffe0033820d800ce021a00338024800ce108e00338405800ce0066005d81358017601ee005d8367801760b6a005d8140801760a0607388024c133c009303f70024c160c009304d10024c012400bb09bf002ec031c0ddd00358265800d6099e00358069800d60236003581fa800d6099a00358220800d607ee003582c1800d60e8200358084800d6006a005d802480176025a005d84de801760e6a005d815780176080a005d803a801760b8a005d8283801760572005d815681b1a00a700090029c035c00a7039b0029c0ca400a7011b0029c133400a704d10029c081c00a704cb0029c0c3400a703f50029c204c00a704bd0029c130400a704c90029c21bc00a705e90029c130c00a704bf0029c13ec00a708550029c0ad400a7001b0029c131400a704410029c0ac400a704cf0029c0fdc00a705830029c0f7c00a700970029c029400a708110029c0e8400a701ab0029c014c00bb00bd002ec030400bb00bf002ec02b400bb09b1002ec1bbc00bb0391002ec012400bb0503002ec271400bb0221002ec1d0400bb06f3002ec1fec00bb0745002ec106c00bb024f002ec09ac00bb0297002ec0e3400bb0555002ec1a9400bb025d002ec083c09e50053806b8014e014a005381d08014e0992005384378014e0bd2005382618014e097e0053827d8014e012e005384088014e07be005380048014e0736005381948014e0236005382658014e07ea005381ab8014e10aa0053825a8014e09620053827a8014e095a005384098014e097a005382608014e056a0053800d8014e099e005381fb8014e0b06005384c38014e002a005380b98014e00a6005d8024801760a06005d83a080176083608008029c035c00a700a50029c0e8400a704c90029c21bc00a705e90029c130c00a704bf0029c13ec00a700970029c204400a700090029c0e6c00a703290029c046c00a708550029c0ad400a7001b0029c133c00a703f70029c134400a706110029c1bbc00a707350029c0e4400a700c70029c01e400a709c50029c0ae40d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cb000fc035c003f0855000fc0ad4003f001b000fc0004003f002f000fc0d0c003f00d5000fc0074003f0371000fc001c003f02fb000fc0d5c003f04c9000fc21bc003f05e9000fc130c003f04bf000fc13ec003f04b5000fc12c4003f04f5000fc12b4003f04e1000fc204c003f04bd000fc1304003f03a5000fc0024003f039b000fc0fdc003f04d1000fc0a1c003f00c3000fc0314003f094d000fc01cc003f0069000fc01c4003f01d1000fc0d84003f00a5000fc0e84003f0645000fc0e54003f0125000fc002c003f0169000fc05ac003f0803000fc11fc003f0037000fc14d4003f05b5000fc0ca4003f03db000fc27dc003f029904004002e0e4a000b809181c9a000300d70000c00740003) (ReplayFast.packedGroup 2 0x29806b800a6014a002981d0800a6099200298437800a60bd200298261800a6097e0029827d800a6012e00298408800a6099e00298265800a601aa0029842a800a6056a0029800d800a607ee00298420800a6009e002980b5800a610a20029803c800a60042002982bb800a607220029815c82712003f03ef000fc133c003f))))
def a21 : List (Nat × Nat) := [(0,0x3880fe07c83c818009804901f4080020), (2,0x1d00e046af2aa07101f20e807001f40c205c02d00c405e02d010007c032014), (5,0x5f00fa07a03a01b00c203c), (15,0x7101fc0f9079030012407d02000ac040015), (20,0x1c407f03e41e40c003e81d00bc05c02000c405a029010007c03a016), (26,0x15503880f907403800fa06102b80c405e02d0100074032014), (36,0x38811903e81700aa038016808003a014)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2b9000dc21540037099d000dc071c0037083d000dc079c003701ef000dc00440037001b000ec1304003b04bd000ec12e4003b04b5000ec12c4003b08e5000ec0f441345001b81f48006e0992001b84378006e099e001b82658006e0aa6001b84388006e117e001b82698006e09be001b80a28006e0036001d8191800760b9a001d8426800760272061a800dc0514003703ef000dc0fdc0037011b000dc0f4400370577000dc0c1c0037016f03df40046060a001181e880c82000f07730003c0ae4000f04d10003c110c000f05870003c0eb4000f03150003c0f44000f03310003c2674000f065b0003c0d2c000f058101c34000601ae000182648000610de000182f48000609860001825f80006001200018266800060882000182678000607ee0001815a8000610aa000182c1800060996000181cd8000606ae0001817d8000600360001827d8000610260001825a80006097a000182588000609820001827a80006095a0001827080006000e0001814680006003a000181b8800060002001180178004606860011806a8004600220021800f8008606520021808d80086007e0021837780086009e002180658008602d200218401800860042002981b0800a603a2002980c6800a60ede002981bf800a6129a002981c6800a601360029824d800a60742002980af800a6049600298400800a60d9e0029820d800a6021600298140800a60a06002983ce800a6015600298078800a60c2a07028010c133c0043003f0010c0024004300d70010c0e6c004304cb0010c0354004308030010c046c004308130010c12f4004304c10010c13240043086f0010c17a4004304c30010c12fc004304fb0010c0fdc004304d10010c1334004303f30010c0f7c004300970010c0294004308110010c0e84004302050010c27ac0043084b0010c1c34004308010010c09c40043015f0010c00540935001f8212800c2002304cf0008c132c002300d70008c2154002302b50008c006c002300010008c00bc002303430008c03540023001d0008c0dc4002300070008c0a34002302fb0008c0d5c002304c90008c21bc002305e90008c130c002304bf0008c13ec002304b50008c12c4002304f50008c12b4002304e10008c204c002304bd0008c1304002300090008c0e6c002303f70008c0fac002303ef0008c09d40023001f0008c00c4002303290008c046c002303d90008c0f5c0023084b0008c00cc002308410008c00a40023004f0008c01fc002300910008c05ac002303610008c2144002301d10008c0044004300790010c0084006f037f001bc16d4006f0737001bc15dc006f0391001bc1854006f0057001bc0e84006f02b9001bc0884006f070b001bc092c006f02a90348400ce099e00338265800ce01aa0033801c800ce006e00338400800ce0b6a003380af82702006304cd0018c1104006308550018c1344006304470018c27dc006301cb0018c06f40063076d0018c1b6c0063019b0018c11c4006301830018c06d40d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4bb0018c12dc006304b30018c215400630031001bc0cd4006f031d001bc24d4006f09a3001bc134c006f04f7001bc12c4006f0881001bc12d4006f04b9001bc12f4006f04c1001bc0194006f0067001bc13fc006f01210280400c607de0031806b800c6099200318437800c6099e003181fb800c610aa0031808d800c607b2003181e8800c607ae0031801f800c611ca0031843f800c6062e00318258800c6096a0031825c800c6097a00318260800c6109600318014800c6024200318008800c6028a00318019800c60aee003180b5811fa005304b50014c12e4005304bd0014c13040053027f0014c21bc005305e90014c130c005304bf0014c12ec005300a30280400760b0e001d82648007610de001d82f4800760986001d825f800760976001d825b800760966001d842a80076003a00298010800a6066e00298498800a606720029827c800a607a2002983ba8176a004305870010c13440043099d0010c071c004307b70010c0c7c004303d101814007607d2001d8268800760886001d82c3800760992001d8437800760bd2001d826180076097e001d825d80076096e001d82598007610aa001d8267800760996001d8142800760036001d842f80076069e001d849880076069a001d82588007609a6001d81e880076096a001d846e800760972001d8427800760cb6001d825e8007603de001d819e8007612ca001d8260800760676001d82e6800760ab6001d82a9800760272061a800dc1dcc0037) (ReplayFast.packedGroup 1 0xde098200378425800de0b1a00378048800de02d6003780be800de029e060c8018c09fc006300d70018c13240063086f0018c17a4006304c30018c12fc0063))))
def a22 : List (Nat × Nat) := [(0,0x1c407f03e41e40c004901f4080020), (3,0x7101fc0f207803801820b804c024812207e0300100060015), (8,0x3f815809c04c01f8058015), (13,0x1c407f03c81e00c105c027c13009204881f80fa06102000c0052015), (14,0x1c407f03c81e00c105c026012409103f01f40c204001f00c003c015), (15,0x7101f20f204e8264124091), (16,0xe203f81e40c104f826012409103f0100050015), (20,0xed45f92aa07101c00ae03e8184060029010007c03a015), (24,0x3880fe07903c01c009c04c024812208003e818407c030014808003e015), (25,0x702357955038807d02e015005a02000f807402e004), (27,0x76a3a01c08d0e55407002b813c08003e81c40d406102e015007c03c01d80c005e02000f807401c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1280 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1280 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1280 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1280 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1280 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1280 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1280 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1280 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1280 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1280 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1280 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1280 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1280 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1280 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1280 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1280 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1280 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1280 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1280 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1280 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1280 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1280 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1280 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1280 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1280 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1280 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1280 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1280 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1280 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1280 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1280 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1280 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1280 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1280 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1280 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1280 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1280 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1280 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1280 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1280 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1280 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1280 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1280 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1280 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1280 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1280 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1280 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1280 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1280 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1280 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1280 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1280 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1280 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1280 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1280 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1280 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1280 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1280 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1280 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1280 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1280 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1280 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1280 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1280 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1280 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1280 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1280 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1280 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1280 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1280 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1280 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1280 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1280 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1280 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1280 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1280 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1280 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1280 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1280 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1280 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1280 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1280 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1280 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1280 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1280 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1280 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1280 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1280 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1280 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1280 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1280 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1280 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1280 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1280 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1280 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1280 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1280 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1280 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1280 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1280 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1280 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1280 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1280 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1280 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1280 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1280 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1280 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1280 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1280 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1280 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1280 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1280 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1280 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1280 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1280 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1280 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1280 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1280 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1280 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1280 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1280 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1280 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1280 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1280 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1280 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1280 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1280 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1280 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1280 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1280 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1280 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1280 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1280 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 4, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1280 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8516) : outRef i%2≠0 → outRef i/2<1280 ∧ newAt (outRef i/2)=i := by
  by_cases he0_67 : i<4288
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
    · by_cases he33_50 : i<3200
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
      · by_cases he50_58 : i<3712
        · by_cases he50_54 : i<3456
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
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
        · by_cases he58_62 : i<3968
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
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
            · by_cases he64_65 : i<4160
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
  · by_cases he67_100 : i<6400
    · by_cases he67_83 : i<5312
      · by_cases he67_75 : i<4800
        · by_cases he67_71 : i<4544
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
      · by_cases he83_91 : i<5824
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
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_95 : i<6080
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
    · by_cases he100_117 : i<7488
      · by_cases he100_108 : i<6912
        · by_cases he100_104 : i<6656
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
      · by_cases he117_125 : i<8000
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
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
        · by_cases he125_129 : i<8256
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
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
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
              · by_cases he132_133 : i<8512
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8516 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8516 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8516 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8516 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8516 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8516 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8516 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8516 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8516 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8516 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8516 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8516 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8516 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8516 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8516 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8516 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8516 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8516 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8516 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8516 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1280) : newAt i<8516 → wantedMask (newAt i)=get4 s23 i := by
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
