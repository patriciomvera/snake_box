import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc4828c3b1c28a3b082883af60398058e7b083820d34fcd8e057cd860574d837f208c52364a6d22d8ba60e787500e5c95e0e6c7492a243080c306e50c1c95b0c246e2258027b257027925648f508146db07fc74608046d71d0c7530554748054c7440e801440c340c6030c2520944206 else 0x81713f80e143840edc3b60ee43b581b831e0c760a60a4d47d51e9479517c215500a0487f7816950013ff4f493d14600bb5412a07681ae05980f496c3b389653b36075816071d1d80d941d60d9345ecd913994e703dcce5c81a605780ee02e4114ec50ea0d87815a03a80b60170c54ec1) else (if page < 3 then 0x466519f821607b81c605e55c567b418106c54fd06e550505f41bd54241ad67041b568a3e68f9d3e8d4d9596cfa23a2ce893a3d4683a28e9151aa05d3178c573168c583175ff32f2cbd62f6604b2a7caa15334aa7534559c2a994cf575090c518090d5179456515545a51654c75152079 else (if page < 4 then 0x6da58196d8187161d586e6661994664d80864f593864d97a15e8179f62f18ba620587c61ed7955e517935ff57fc5fed63b59016d083ae0e8837a0c4824208881fa074818604680e20225a9e0e783760be823e08781f6073818204580de02157915e8579d69957a56f349b127849f9197 else 0x7535d537541f8f7549f5d71a1f26719df2571adc2b7c45f606f3dbd67ba5ee66f55ee87d49a7d69dda7669e9a7969d1a7c69ed5077ac5ead4db5df8715ddad77ddbde4a0d2864a012824a05b5246951a24691a5e69a5a68695da6c69ad8e66391d606389d1360ad8296371bed6fa18d6))) else (if page < 7 then (if page < 6 then 0x17d0b7e2da8b2b2be05e02b98a402844a0427505d217448411e357565d197335c697165be56f45b5d6a95a7168e5a05674598964257fd5ea57715cc56e15a555cd4da523141243590743e94ed43a58d9b3540c602f709721d986f616283bf0c8421d03c5f87791de49794ddfd780de06 else 0x2b60ac82b10ac22914a3d28e8a0227fc9fe27f49fb27e49f8273c9ce27249c126f49bb26d09af26a89a6268499e264098225f4977222888121f883e20e883920d483120c082e200c8021fec7f31fc07ef1fa87e61f887d61f3c7ce1e8077e1dcc6354cdc6314c4d3094c00fd4183c603) else (if page < 8 then 0x31c0c2029a12d4cd932d4ca13214c7931c4c4930f4c3930d4c213044c0d2fe4bed2fa4be12f73f48fcf3f38fcd3f30fcb3f28f123c3cf0e3c34f0c3c2cf0a37e4df637d4df337c8df137c0dbf3694ccf3330ccb3298c982d98b632ca0b252c90b222c84b1f2c74af42bc0aee2b74adb else (if page < 9 then 0x5f0dce95ec5b3a5ebdb365eb9ac26ad1ab260057fa5e6579263498135e715a259816dc5b6cd9859b0d4c35353e859bd65a595896d521c6f11bc95da56d55af568159b493490339fc6f5353c6e84754d490394d47038cd430388d413250c851b980d41b7c0d31b64263097425304b00d5 else 0x4b350566995c7406841cb7c09cac6abdaa06aac93e75e59867c81d7a3925a0d65ad777729103d5d80d624b410934b550974cb9b4d684175c7d39f957469d1c72b5f9a7e35bfa7bf5bf96de1f516d19aac6c61b177d51b167d25f457085d8878d5df56ca9b4773d9b3d799db4173bdceb)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3b2105c773980d5de1c0662d45a131f0c7a31e0c7331c001b24d46b11b046b91ae06b71b086b440ccf6839393842ab0c83320963755fd51d298164e59514c316f16ac5b3004f04094515b656da78cd24277c51715d1213384aa123848a121847e120847a11d847211b846a1198459186 else 0x6610e5d00ddf1e6449cfb0b841014234bb8647d76a16797bc5df90ea41f87514291067423d29b464164d3a6072a54e907125052a324e0bc01c8c9343a712d81c9d0723dd435b0dd03728494bc54dc8bb431893591c5d0840b904db24f071c24f46ac0034d550dd89365cd1ca246858ee) else (if page < 13 then 0x75dd921680d5f768f518e34192512e21ad023e5b203458fa084b8d284148a913a68ea0694d04c6998e6a5924d26495dae000f8f8868042854960d276c412496c8506601a9aaa72952be01812ce61a1deb2e19ca66a7d9155dd97550da5a7059321274fdd7e129888a62ab924373f998a else (if page < 14 then 0xbc82f34b4833b0d91096557509e42683620db83f25ea1e0c783d9746cbdb256d5990d6421da25f7d791617dce562d93fd08d5929787de1a7859e185775e6d79d184708dc1ca7005f036609cfc70f82e861a585160ed83663cd8397731dcf7735e17612de7165dd97065f18597495f05 else 0x3ae0d7c255073f3adcd38254c6d304a0eb42efdbd96340f7a328d84149d19255ed5d8a6089bc56339a28685d7ef6671296420cbbb378595f729d24e4248a950a192d306601d903d80f70f60b4707682f150b12d94b5d29d4a682b728500430da004455701c43440d230b7c1c607082e3))) else (if page < 18 then (if page < 16 then 0xce92d46ca01d21c5471a60e1a18560d0344e1545254794c43da8e5058d938640d558036d4db642852460a4575e55ed5822f487ba4059aba3469a603e34aa20398f7763c0d594988f780ae01c74d6170d34340ad025cd7635ccd7235c0eb33ac0eae3ab4d3434bcd2e1b3494e2530949 else (if page < 17 then 0x16408076a24e3384b1a965f94b874611055461524f01794d635292a17081a99592dbb15948a59346153d2100a03017cb2a0b896393a8cf833594e5b55d9a8f3f55d045f541cf544c6695ba212f72bdca354512cc346564555f15872e29e0b075152e704dcd4426135d396017c49bd270 else 0x6594d96365472e684d25549e883867c59016049aa949f4ecf242d3323ee4bb70b04ac55265606074531d73e4e6c39d128b1ec86c823f4f713a652722a396353a0d52c421dd9037e8fd33944bd45b3508e1c5132f594118c60550776eed98076c5b1f22892a62ea958142055395f59245)) else (if page < 19 then 0x67e1a9767bcbaf69199e6692162c67f13272c8c83728212da46c59e820bc7fa2c812632c389fa4b1883463f4e8e27f12504140a906794fa43e314d03e2d9e91bdda2d67fd6ed1dec771345c9c634b0f0926cd2753a34780562173169fda4767a87ca42883701b146c43958832073087d else (if page < 20 then 0x2400d251ac8dbe39b87182ea126e09b82711ba4e6d599cf632eace486ac4e45391c42639a4e6b4d443503968e596788ec0678c6f005699fd024590273719f067cd0a0678595e08999fa67b573b678191823f174b68918f563d1a501e680906a70bd767d5a2b412d18d23e06de68d5318 else 0x84d800067919fb39987783054e68259c71907942831b70e63347d9fe36c07cd84a0d0a342066a64a0da41f303d91e587cb1b90f6d3d8899c6094ac01f407d11fa4abf)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3915d0384d21341a599e684d0f602e981c884d0712679e13484d190f070213484d06b03968aa784d019784d08b839ce13484d17346ac88f684d0e7136c213484d213484d21345d161342a0d31e84d08eb34661343f4613484d0ba968e08f884d213484d009c00009a837c8d1a22e5320 else 0x84d1a2c84d02bf398213484d213484d213464be13484d213484d213484d0aa529e613484d080284d0bd484d0b9d391d9f084d213484d213484d213484d2134600613484d213484d21341aac6c384d21342a2213484d2134657213484d0e4884d21341f307c54a14e9784d078e5894f96) else (if page < 3 then 0x84d213484d213484d213484d213484d213484d21341c7613484d213484d091c84d213484d213484d213484d213484d213484d213484d213484d0bcc2f359f73a40aa384d213484d213484d213484d213484d21341c7cf8a84d213484d2134399e1342e7a134318213484d213484d2134 else (if page < 4 then 0x84d213484d213467b0ba05d1a13484d0aa684d213484d21340b9213484d213484d213484d07c284d213484d213484d21341c7a13484d21342a2ca8484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d12481c3613484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134256613484d2134355213484d0e7284d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d21341eb613484d08d284d213484d213484d2134))) else (if page < 7 then (if page < 6 then 0x84d213484d213484d213484d213484d21342a9213484d213439c213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d080384d213484d2134687e13484d213484d213484d213484d213484d213484d2134) else (if page < 8 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else (if page < 9 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134) else (if page < 13 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else (if page < 14 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134))) else (if page < 18 then (if page < 16 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else (if page < 17 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134)) else (if page < 19 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else (if page < 20 then 0x84d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134 else 0x213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d213484d2134)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xc405a02b006eb01d80ac017ac07602f015f602f015802f580ec05a02bec05a02b005f602f01680ae5211f948467881a4062029d2029012802710148094013880a404e025ce037017809f7017809c00f9c06e029013ee029013801f701780a404f21084e101080740338404201f00ce1010807c03b0807c03a019c205f010807ef808403e00fbe02100f805e100f805c01f7c04201f00dc201f00d803e100f806c02f840ba02100edd00e805401b7404201d006dd010807402b0807402a00dba02100e806e100e806c01b08074036015b603b00f806fb00f806c0176c07601d00df601d00d802fb00f8074037840b202100cd901080640136404201900ac201900a8026c808403201784032017004c201900b8056100f806402f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805e780bc03e00f9e02f007801e680b403a00d9a02d0068016d00e803400b3403a00d005da01d006802e480a4032009,0xb1c0aef0ac10a930a660a380a0b09de09c809b209840956092908fc08ce08a1087308460819080307d507a70779074c071e06f006c206950667063a060d05df05b105830555052804fa04cd04a004720445041703ea03bd038f03610333030602d802ab027e0251022301f601c8019b016e0140011200e400b60089005b002e0000) else (0x14f094d3819c06e02f014009e04a02353819c06e02f014009e04a00753819c06e02f014009e0460076f027812c01f7c09e04b007df028813c01f4409e04b007d3425b740a204d006dd026812c01b4b0a3db026812c017ac0b604d025eb02781340976c09e04d025f1034814409344092045004e9028812408f47090d1c21b9c0ae047003e7027812408f5c09e049023e5026812408b5409a049022ff01f80ec06ff80ec06e01ffc076037017cec25f3b096cec2533b08fdd81ec07601bbb03d80ec0577603b015806eec07e03b015cdc25f37094cd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc07e037013db81dc072037b701c80dc04fc406202d014f101880bc053c406202f016e202f01680a65e12d9784a65e11f978477881bc06202fde03101780af101780ac01f880bc0560279684a65a11f9684765a119da0310168037680c405a02b,0xa950a7f0a1b09b70953092508f708c9089b088508570829081307e507b70789075b072d06ff06d106bb06a506770649061b05ed05bf0591056405370521050b04f504df04b0048104520423040d03f7039303640335030602d702a80279024b021d01ef01c201ac01960180016a013c010e00e100b4009e00880072005c002e0000)) else (if page < 3 then (0x7f03b815c06ffc0ee06701bdc426f71097dc425b71094c081c40de0518103881bc0d3fc0de04f017ff037819c05ffc0de067027ff03781ac05ffc0de06b027f1037813c05ffc0e206f017ff03881bc09fc40de067017ff03881bc0cfc40de06b017ff03881bc0d7f40da04d016fd036819405bf40e206d016fd03881b409bf40e206d032fd03681ac05bc40d2049014e90328124053c40d2065014f10348194093a40ce049014f1034819c053c40d2067024d842530206102e8087081740a2021c205d02c80870817c0a2021c205f02e8086be10ffe05f027807ff817c0ae01ffe05f02d807eba121fa05d0268077e81740aa01dfa05d02a8137e81840ba01dfa06102e8137e81840ba055fa05d02d8077e81740b604dfa06102e816ec8154092019c205902a8126c815c092019e206102881278814409a049c205102681278814409e049c205102781278814409e04da204f02681269e12f,0xac30a950a670a510a3b0a250a0f09e009b109830955092708f908cb089d086f0841081307e507b70789075b072d06ff06d106a306750647061905eb05bd058f05610533051d04ee04c0049204640436042003f203c4039603800352032402f602c8029a026c023e021001e201b401860158012a00fc00ce00a00072004400160000) else (if page < 4 then (0x35c16e09f04bdb827c12e087d705b826412fa209104682274412208f044c8823c11a089cf057824411f9e09f048823ebc13e091047e7824411e087cd056824411b9a09d0488236b413a091046e6824411a085ad048823410b3a09104682173412208d045ce824411a08bc90548244113920990488226a4132091044e48244112085a9048822410b32091044821724122089043d4824411208799048822410f0207d0388186040fe07d030c081fc0fa071bf85f6fe171bf8586fe14fbf84eefe137bf84befe12dbf84a6fe11fbf8476fe1198103f81dc0df7d0b8df42c37d0a6df42777d09bdf425f7d096df42537d08fdf423b7d08cfd03a81b40bb0207d03a8177e81ec0ea05dfa07b03a81b6040fa07b02ec081f40f6075fa07b02d80efe81ec0d603bfe07d03d80efb819c0ae037,0x97a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f05700541051204e304b404850456042703f803e203cc03b603a0038a0374035e03480332031c030602f002c102ab0295027f02690253023d0227021101fb01e501cf01a101720144011600e700b8008a005c002e0000) else (0x1f20e906482a7e41e20e9054fc83a41ca0a9f907883a41cbf20e907382a7841be0dd06cff837c19e09fff06f835c19fc20df067827f841be0d7067f0837c1b609fe106e833413bc20dd06a8336020f90708367e41b20c904cfc83841b2099f90708364193f20d906a8327e41b20d704cfc83641ae0c9f907083641afe20e10688247c41a20c9048f08344192091f10688334123c20d106682474419a0c9048f8834419e091e1068833c123bc0d0067832818c08e0277283541920c5d5066832418b820be05e02e01600a00207f82fc1760b7bf05d82dc13f7e0bb05b82bf0417e0bb05bfd02f81780bb05902a8135f60bb04d80efec1760ab01ddd82ac13603bbf05d826c0777a0bb04d80efd817c0b805b82c814c096f705b825c06f6e0a704b80defc16e09701bf882c4152091f105882b4123820b10568246c415a0a9048f882c415e091c105882bc123d60bb055822eec15e0ab045f582ec15a0abbb05682ac117ce0b7057829edc15e0a7043db82a414e087db05d826c117b60bb04f826f6c17609d04ddd827413608b,0xc5d0c2e0bff0bd00ba10b720b430b140ae50ab60a870a580a2909fa09ca099b096c093d090e08df08b008810852082307f407c5079607670738070906b30684065505ff05d005a10572054304ed04be048f04600431040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1800a802000a0027fc09e04981f803de009e04981c003d8009e049810003d5c09e04980b803d5c09e01700780275809e04980b003de009c04981c00399009c04981200398009c04981000395c09c04980b80395c09c01700700275809c016007002780098049810003138098049807003101040ff81fff40fbf607bf903cfb81dfd40ebe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3ae057d502ae881473409b9604bc7023d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e6c0372e0179500ac880463c01f1a00d89004c28016020f90788387ec1d60db05dff83ec1b60bbff07d83ac177f20f706b82dfe41ee0e705bff83e41ee0b7,0x841080507c9078d0751071506d9069d0661062505e905ad0571053504f904bd04a70492047d04680453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a02850270025b02460231021c020701f201dd01c801b3019e01890174015f014a011a00eb00bc008d005e002f0000) else (0x5702b013c02e016007b0015009e02000a003d5c0a804f00b805001eac054027805802800f7f02700fc07300e7f03c013807e0380073c01380730380073f818009c03f01000398009c0398100039e00c004e01c008001ce006002700c004000e67030013804e02000733018009c0260100039900c004e012008001cae04e01cc05c01cf005702700e002e00e6002b81380400170073f815809c03f00b00395809c03980b0039e00ac04e01c005801cc0056027008002c00e5702b013802e0160073f815009c03f00a0039e00a804e01c005001cc0054027008002800e5702a013802e0140072b813802e0118073c013c09c03800780398009e04e010003c01cac04f027005801e00e7f02600fc07300c7f03c013007e0380063c01300730380063f818009803f0100031800980398100031e00c004c01c0080018e006002600c004000c67030013004e0200063301800980260100031900c004c0120080018ae04c01cc05c018f005702600e002e00c6002b81300400170063f815809803f00b00315809803980b0031e00ac04c01c0058018c0056026008002c00c5702b013002e0160063f815009803f00a0031800a804c0100050018ae054026005c02800c5602a013002c01400630013c09802000780318009c04c0100038018ac04e026005801c00c7f03000fc040009e0024c0e6040e00600180080013ce060024c09c040cc060024c098040c8060024c090040c0057024c08002ec0057010005c013c00560100058013,0x112f10e6109d1054100b0fcf0f860f4a0f010ec50e7c0e330dea0da10d580d1c0cd30c8a0c410c050bbc0b730b2a0ae10a980a4f0a0609ca0981093808ef08b3086a082e07e507a90760071706ce0685063c060005b7056e052504e904a00457040e03c5037c033302ea02a10258020f01d301a40168012c00f000b40078003c0000)) else (if page < 8 then (0x8a00d002d401a005e005e2c703fe06001f80e6040fe07803000fc0700207803000e60700207f038018007e0300103801800730300103c01c00c00380180081fc0ce06001f809c040ce06001cc09c040f006703000e004e0207003381800600270103f81980c003f0130081e00cc06001c0098040e006603000c004c0207f032018007e0240103201800730240103c01900c00380120081c00c80600180090040ce064030009c0480207f030015c07e02000bb0015c07302000bbc01800ae038010005dc00c0057018008002ece06002b809c04001766030015c04c02000bb201800ae024010005dfc0c005601f808002cc005601cc08002cf006002b00e004001670030015806002000b3381800ac0270100059980c0056013008002cc806002b00900400167f030015007e02000a30015007302000a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051800ae054010005c028c005602a008002c0147f03000fc040011f803000e0040011f003000c0040011e002b808002e011e002b008002c011ff03c013c07e038007bc013c073038007bf818009e03f010003d8009e039810003de00c004f01c008001ee006002780c004000f67030013c04e020007b3018009e026010003d900c004f012008001eae04f01cc05c01ecc057027809802e00f6002b813c040017007b3015809e02600b003d800ac04f010005801e,0x10b4109310741064104c10100fc70f8b0f420f060ebd0e740e380def0da60d5d0d140ccb0c820c460bfd0bb40b6b0b220ae60a9d0a540a0b09c20979093008f408ab0862081907d00787073e070206b90670062705de0595054c050304c7048b044f041303d7038e0352030902cd0284023b01f201a90160012400db009200490000) else (if page < 9 then (0x1520a5042d682a414baa095042ea827412b3a095042ea826412b32095042cd824e5c1272a093a7044821e3c112087a504482163411208593045c9821e2c10bf40ea055fa075032f7039f5039e9033809f781a40cf9408a025d2065012e903281175819f5819738196d812c0377c0b604baa04500ad902a80579816f9815ed815f98156d8157e80f4077c80dc033c80dc053d402bd404b28057a80e79012e50128017280b404b6809400b94052025a404a005b4052025ac0472808ea807402bd00a8016a806402b900a8017a01900acb007802f600f005d600d005f802400f1402a005,0x71106ef06cd06ab0689066706450623060e05f905e405c205a0057e055c05470532051d04fc04db04c704b3049204710450042f040e03fa03e603d203b10390036f034e033a0326031202fe02ea02c902a9028902750261024e023a0227020601e501c501a4018401640151013e011d00fe00dd00be009f007e005f003f00210000) else (0x2fc08003f81e80ec04f01f5f80fe07d03d01c40bc03e017f8833c17c0af0550247f81f80f007083781b80d006002823005502480e00320160044a00ca04901c00a404c0088003f01c20de06d03601a80d00667f83c81de0e4067828be41e40e106d0364125fe0f206f835013e092ff079037c1a80cf0494e80f403e01e00ec05401afc076839c1980acee05f02c015e0a60477f03c01de0ea073033bf01e00ed0750330159500930146782ec16e0a004f824c1237c0a004f824c11d5e0a2049024411e084f2077839019e0af0515c0100071034018409e030017dd828813e09b04302125c06e01f00c005e02a0135f80fe07a03b01b80bc03eb801f40ea07103701740a0030bf02000fe07a03b017807d7004001c40d806802800c3c018008a04302100e0040de05f028013e09a04b54828013209604a02468812408a0430213e41ea0d5f907a83979c18e0a7ef073829fc81d40e6072028bac1cfce0e5df06d826f7c1b60cbdd06d826f7c1ae097df06c835f741aa095f206d03581a8092db049eb824f6c1afaa093db06aeb8356f417609dbd05d82b70417a0bbf905c82dfd01780b80590290129ea095f5052d28257d417b7a095e50568297941520a5,0xdee0d970d330cea0c7a0c230bcc0b5b0b120ac90a800a3709e009a4095b091208c908a70851081507cc0783071f06d6067f062805c4056d051604c00477042e03f203d003ae038c036a032e0319030402e202c0029e027c025a023801fc01e701d201bd01a80193017e015c013a011800f600ad00980083006e0059004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x75639683341780ad052023007602f015f5638183900de06402780bfe41e20ee0760340161700b0054829011e087cf051024812208f0427e03801ba0da06a0273a81b40ce065822b901a80cc06402d01580a802200957c0e406a03301900455903901a80cc06401152c0e406a03301900452103901a80cc06401143c0e406a03301900452101100480140060027203680f407403601a00ca05e02e016c094044012006b900e806c034019408803c01c00c8048014be81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c8048014bf81d007803801900900291903a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060db46af06b03500ac054d60687067013ad415fc13801ce5c70307303900cc064e587030720193581a1c19804cafc555049004bb51cfc1e40f003901c3ab1d041e0070aa808a0420028009550114086005001b441974190048ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07eeac72fe046dbd60689d5c687d1065fd0c65dd0c65fcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57fbf02000fe07d0370178076037,0xe9b0e1b0dc20d790d300ce70c9e0c620bf30ba90b5f0b150acb0a810a37098608fc08a5084e07f707a0074906f206c0068e065c062a05de05ac057a054804fc04ca0498044c041a03e803b6036a033802f902ba028802560231021b020501ef01d901b4019c0184016c0154013c0124010c00f400dc00c400ac0094007c00640000) else (0x1dc0be05782a814c08efa07103400ec07003701780b40535500140060027f03801be0da06b033b701780a004e82681199e0be05802bc1540a6f005602000e206e0360140078030016809001955010a00a0035c010007f03881b009e04d0185f81fc08003f81e80ae03e01b807ef01600ad0550290119a00c805802a014009804882301097e07f02000fe07d03901b80c805e02a00f806e0220096e02f014009d04d0217c81c80cf064831c1760a204e8248122084e200ce000fe07d03b01c40dc05002680f8076030e406a03301900b405401b808803e017f007403001700ae05602a414c0a401875638181c40de064017dc010007103701a009a030be02000fa07403601700797e04001fc0f407103380f806fd58e0606a03301925807103280f006002d0154d80de06701f00e006e03200b75638181c40de064027f5638b83940e206f017db82000fe06e03580f807803b01b80c005e01abe02000fa07a03881940796e08003f81e80dc03e01e00ec06e03001780a80357e04001fc0fa06e02f00ec03f0007f03d01b80ce03e01b80c8052016f406c01f00ec06002d01500900357f04001f40f406c01e00c005a02abf02000fe07303700fb8813603f819c07c038017805bab1c5c1d40e603881bc05f2c038819407602f016cb815c06e01b80c005e02900f803aec15c08003e81d00e206e03601a007c03b01800bc01d5c08003e81c40dc05001f00ec06002f016803b761abf8019a0be05c02b813c09c030010003fe20c105f02f01700a002070033417c0b8057027813806002000bc03fe00e406a03481980c8048014008a000c105f02f01700910205401d80d003e01b80c8060029013009002d0007d03d01d00e206e03601a0078030a803400f007003001680a80520260066803341600a205002641240910470043f010007d03d01d00d803e01e00ec05401a8003f81e80ec06e01f00e006e032013005a000fe07a03b01b807c03c01d80a80355007403400f007003201800a404c02400a7203881a80d202901100480140060025402000fa07a038819407803801800a404d2e05701c40d603e01d80c005e00ef406e01f00f007603001780a804c01a8003fc1e40e406a033c17c0b705102480fde40ed073033415a0a2e805c02dc1600a90500264110037d006682a41440a0049024411c08c,0x1a851a3c19cd199b1952190918c0182917f71793172216d9166915b7156e14e414ce144413c8134b12ff12a8125111ed11ae115710f310a7105b0fc40f6d0ec90e650de80d790d080cbe0c5a0c010bb70b460a9509fe09e6096909130889081a07c3073906bc063f05c2053804ae043103a7032b02a1023001b4012900e000700000)) else (if page < 13 then (0x7e03b41d40e406602b3b01780ad0550290119b00b804c824c123ac41aa07f030817e000f107083701b00a0048df810007f03d01840ae03e01bf03079008efc08003f81d80c205b01f00ef880fe070030413e093048807b8809d049fe02000fa07a03601540780380190090033ac4127d58e061c40bf82a00e206401680a4049d58e0607d036819805bd00e070007d03a01ac0760300168092fc0fe04001fc0fa07603580f807602f8003e81d00b603e01e00ec05401d9602b00fa06501e00c005a02a9702b80e206701f00dc06002f01578833c17c0af0530246fc0fe04001fc0f406701f00dc05fc4078833c15e0aa048f1025c07103580f806002f014eaf04981a80cc0649601c40d603c01d80c005a024bf03f810007f03b01b80d603e01df101fe0f9053024e50072035019006e03001680a402400a0040012f808003e81d00d603c01d80b7e41920b704c824c1233a09601e807c03c01d80c005a024005df81fc08003f81f40ec06e01f00ee5807d03580f00760300168093880e406403141277c07e02000fe07d03a01b007803bd805c028013209604a74037681c40de064017d54017807c01e004f2070837c1a80cf0497903c41de0e4057828a000fe07d03701b00bc05b02680fbab1c0caa812e05701c40dc06401f00ec06002f0070012000fe07a03881b80d806802f014007df20e8070833c1920c6044710167e40d406782f814009f04d024811c01eff07903bc1c80af0517903841be0d404f824bd41b80a004e82328813e092048823c109c404982065c03e01b80c005e02a014803a000f107703a01c20af048f4037681a80cc064e046b1e2031408b5a0a2049024411a086b4c09c00e5a604c0062e8028813c02200f4001fc0fa076036017009e03e01e00efb41d60be05802bc14ddc0be05802bc15408e,0x14c3147a143113f513b6135f12fb12d61272120e11eb1161114910c9107d106510020f840f140eb00e3f0df60d850d3b0cd70c980c340bc30b860aee0a8a0a4109c3095208ee08b1084007f707ab076c072306da066a05b6053904e304cd0450040703be03820339031602b2025b021c020401e101980173014e010f009200490000) else (if page < 14 then (0xa601b00b805002681100194c03601700a004d0250032fc08003f81e80dc05e01f4780bc03e00f806802c00e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701b00d0030b802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a0074800c00400108078038010d0062828012208e042fc83d81ca0d806482e2000f907b03d01920b8e105f027c1340960477a03701b00d50620253701780a004e8268129ec0de06c035c18c096dc05e028013a0940465e028013a09a04a0233f81de0ea073033815d9c0ae04f023c114086c40520250118088042f402e01600a90520223d01d80e80728310149940aa04d023811808ba301980ac04e024011e9406a027013009600adc06803341940c40464001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e2000f907b03a01b00b8be02000fa07a0360173fc1f40f6077037817d0007f83e81ec0ee05f5c028013209604a02229406a02d013809600a9401a00600290130023f01ba0da06a0330139f80e006e83681a80ccbe05802bc1540a60477702f81600af055029bf81be0da06b033813d2c03600c005a02a0067403601a00c90630223601700a004c8258111a00b0050024411c088d0050024411c08c0446802c01400910470233401600a004882301110007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f40740360171b00b805002641280888003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede05f028013e09a0475c02c01520a60520223c01d20e60720320151f80f007683a81c80cc,0x12f812a1124a11f3119c114510ee109710400fe90f920f3b0ee40e9b0e520e080dbf0d760d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a520a0809bf0975092b08e20898084e080507bb0772072806de0695064c060305ba0571052704de0495044c040303ba0371032702dd02930249020001b6016d012400db009200490000) else (0x2fe07a03701b00d604a0155fc0ec06e034019c08c026bf81e80bc05c02d81280357f03b01780b0057023005afa07a03701b00d604a0155f40e806c0340194088024be81e80bc05c02d81280357d03a01700b00550220052fa046013005801c008003d840f406e03601ac09402abf01fc0fa07102780ec03faa0c505e028013a09abb05802b4148091045f100fe07d03880bc05b2c03600f006002d011dc02b41520a60488222f807f03e81c40ca03be506682f015a0aa0466c03141700a004c8217fc1d60cf06682ec15b6e0b005482901320878003fc1f20d505b8266ec14009d04a0244117c20cd05e0274134091e106482e0132096048f302b81500a70436f826012e08ffc04001f40f407403881b80d806802800f3f010007d03a01c40dc06102680f00610007f03e81d00e206c02780f007601fe806c02e016e0a905002641100370146803341600a905102801240910474001f20f107403601a00b8058028afc07f03b01b80b604f01f00eee008003881b00d004f0185f010007d03a016c07601d9701b807c03001780980177e03f81e80ec07102f00fa3005801c006402c0140045200d0058028012408800887013803c010007802800d0e02700b802000f005001a40060020008403c0180085780c005f02d015809c01ea401a00b005002481180114c036017009a04a0220032b007803001640ac0540245f810007f03d01d80dc03ebf02000fe07a034819c07d7c04001f40f407402e00f2f807d03d01d00d805c01e4700b803c00e806802800cae01800ba05a02a01300390802400a003001000480125c06e01f00c005e02600743005801c0080034014004b002000c205e02e01600a12803400e005202601200225006801c00c00520260124b00d803c01800b40540249601b007802d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800c,0x15a2154b14f4149d144613ef1398134112ea1293123c11e5119c1153110910bf1076102c0fe30f9a0f510f080ebe0e750e2c0de30da70d780cee0c710bf40b770b070a960a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 18 then (if page < 16 then (0x4001fc0f407602f00f803e01a00b003afc08003f81cc0bc03ee106d82ec14009d04a4a00e206501c00c0052008e202b810007f037013c06002f014807c02dc405401fc0e206701800a4048016e1058024411c08c04470833c17c09f04b024758835c0b4054bf60ae01763706001032f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1c0060cb80c002063405700bb5883581a805602a5d105602a0058028bf40ac05400b00518d03880ae05602000fe07d03880c2f808003f81f40c205501e00ee7406b02d80f807803b005d540450218109c08d5e05a02b0153811abc1ae05a02a70235783500fe05f02a007ee802b813002e0110063a083c81e00ae03800bb241820a004c824e5007103380dc0600290124001e20eb0740384152091be02000fa07a03280f005b7c07e02000fa07a02a80765006802480e0060029002f1025c07103380f805e02de106782c013209104702325007103280e00600290135f010007d036016c09a03bb802000e204f02680bc05b1c02e00f003e01d00a00325003701800b40520260046082f81760a905002440810007f83e41ca0b705481e25004901c00c00520260124b408802400a0030010005af819005802801280880094903b01b80d0067023009a6e07603701a00ce0460134bc0ec06e034019c08c0269481d80dc068033811804d4f03d01b80d806b02500aa7607a03701b00d604a0154bc0f406e03601ac09402a9681e80dc06c03581280554903a01b00d006502200925a07403601a00ca0440124a40e806c03401940880249781d00b805802a81100294d03d01780b805b025006a7607a02f01700b604a00d4a40f405e02e016c09401a,0x133f12c21278122f11d8114d10dc1093104a10180ff30fce0fa90f840f5f0f3a0f150ef00ecb0ea60e670e280de90d760d120cbb0c890c4a0c0b0bb20b660b1a0ade0a870a3009d90982092b08d4087e082707d00779072206cb0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 17 then (0x2fc0fe04001fc0fa06e03001680a804e01f00ec06e01e00955505702881300920170063e41e40e105d82dc14409f04c824ba083c81e00a803800a39f1bb7f01f20f2078838419e0cc0500274125f80f907003301760b805902b41440a004e8250124086e203e41e40e8067832414009f04d024811c01ebf02000fe06e0358178076037bf02000fe07d037017807602ffc04001fc0fa07403701b00bc03b01bf5638185f81fc08003f81f40c805e02780f8077d58e0655409701b80c803e01800bc05200e00275638181f40da066026df01780ad05502300fa07a02e00f004bac438812907e01fc0fa06101e4001f20e8070835417009df907903c41c20c905c028013e092ed46af03501980c9c408003e41d00e10500267971c0c38810007c83d01e207f03b8192e8028813809200e4a009203801b80c005e02901274037681fc0de064027d5506002881300920200062aa830014409c0490100039d58e0655409701b80c803e01800bc05a00e002555060028813c092020007bab1c0c10007d03d01a80cc03c01800b404800cd621c40bf05f01f808003f81f40cc061e205f825c0fe04001fc0fa06b01800bc055d58d621c40be03f010007f03e81980c205401800b78808003f81f40d605e01800bc04dd58e061c407f02b810007f03e80c005e02d014eaf07001800b405602a7c83c81b40d904c824ad3830015c0a202000bb9818e0ae054029fd01b80d806a833410bda8d5e12803501a007003001780a4011e40ee06a034019e0cd06482bc13e092027702357804f811abc0e7da8e07f20f207883a81d20a2f907903c41c20cd05802bc145f20f207703841b40d4068033c1940be05b82c81620af049013afc08003f81cc09e03e9401a007003701800bc052024ed46af03901a80cc064d6205a02b01535881fc0c205f02a5d0051027812401ef907b03a01aa0c905c4a02000f906c02e00ea03801800a4011c08d5e07f02f815009ffc0fc07803841bc0cf066830014009de2028ee008103e81c40dc06802800c3880ff07c8304122040dc06c01d80dc06002f01680a7e81c40d003c01c00c005a0290060022f808003e81c40d605c01ddf010007f03e81b00b803b,0x18f6183717de176e1722170a168d15dc154414e0147c13ff136512cb127f1201119b114410d41095103e0fbe0f7f0f1b0ecf0e760e1d0d830d2a0c900c100b850ade0a6d09d30987093e08f208b6086d07ed0763073e0719070106b80655058a054004dc0490045e041f03e00397031902cd0250023a01d6018c012a00ae00570000) else (0x7101e40f107202bc14c09104763405702a006e027c6c5d105702a006e027e205f826c0c0055027811c08003f81e80e206f02f815008003800b7083341780a004e8250123c0c2fc17c07902000fe07d038817807c03beac7030be01fc0fa07103780efc01980c004c01f40da04000c7c83c81e20e106e028013e092048f903701ac0bb050027412408cd805b8280132091043f903841ba0d6066824b4485f01f20f207803841ac0d4068033c1800a004902000fe07d03880ef1a02b815803b015f102fa07403281840b805501e0067a083c81e00c00380102fc0c0057027810007f03d017c0a804001f00dc05dac42fc08003f81e80be05401f00dc03fd007803801900c005a02a0120050019c407903c01820b1057027812408003f81f40e0030014007b4383c41c20d10270133811abc38817e0be02000fe07d03701b00c10007f03d01c40ce03e01b80c0052008c6a1c405801cc0c0040f907282e01600a90537030e203c80fe07d03881900c205501800bc053fc0fa0710328140076030014c001fc0fa073037017007c03cba40a204f026003c018e201fc0fa071037019407003000a71010007f03d01b80ae02600cf4037687101fc0fc04001fc0fa03001780b6000fa07a03280f006002d0157f03c013c09c03f81f40e607003080eff010007d03d0154078038019009003bac41c0060fe07d03881b00ca04401d80a75783800fe05f02a013f880e006002b813c0800388180080030f907283341920adaaa0c0054028812404001455506002b814409202000bafc03e41ce0b805b82c015a0a901470235781fc0be05400ff56381871023207f03e81d00e3ac43880fc03f81f40e204f02680c3f810007f03d015c07c03801b80c804c01f00b55507903c01800a204901c0081d58e0607f03881bc0c9ac42fc08003f81f40f406e02a013c07c037f907382f816e0b204b021ef817007c836016e0a004c825010007d03881b80d603b01b80c3880f906b82f814c099e203e41ee0f2072033c15e0a20477c839c19e0c905b82bf811abc12774014409800c5f010007d03981b007936033815c07c03801b80c804c01fd620f203501980c805a02a5f02e00f907b036017008003e81c40dc06b01d80c3b51abc0e206f032013fe41b80d806a833410babc2f80f907903841a80cf066828012408003e81c40cc06402d015007803b,0x1adf1a7b1a3c19f0191718c1183417ce176b16fb1698164f1606151e14df146e1422137d12fd128111c2117610e9106c10200fd70f3d0edb0e780e2c0dbb0d570cca0c670bea0b6d0b480ae60a9a0a1c09e00987092e08bb086f0809079606ff0699064d05c0056a049e045403e3039a0375034302f90288022f018a013e00f50000))) else (if page < 19 then (0x8003e41e40e106e033c140092048f903841ba0d604e824a000f9079038419a0bb04e82481237e08003e41e40f0070830013a09204881fc0f407002b810007c037017807e000f907903c41dc0d005682881230007c83c81c20cd05c02641240918003e41e40f106682bc1440918003e41e40e1066827c1240910306362e887101f20f207882bc15a092048eb0066030015807d0368103ab1c0c3880f907903c418009e04902440fa06d033010003dc0c3880f907903c418009804902440fa06d03301000319783880c004e01000397e07c83c81e20e106d02e013e09204882000fe07a01f7560e205f826c0f0060027c12208003f81e80e006a03201800a804001c7101e409f04e8248123c407c83c81c00c004e82440c004c0200063880f9079038418009d04902440e004c02000b8031f80f9079033018009e04e8248122070030013808001ebe02000fa07102d8134077c0c38817e079030015a09e04e824812208003f81f40e205b02000e003dc407c83c81c20da060027c12409102701000397e04001fc0fa07102d813c07dc407f03f01f20f2070030013e0910300100031780ad05502a412208ceac7030e205f02500bc05682a811808003e81e80e206402e00a7ab1c0c38817c094030015a09c04882000fa07a03881900b804000e7030bf03c810007f03e81900c204f01f00eefc08003f81f40c204f01f00ec05fc404001f40f405501680a403bc407c83c81e20cf06482b4132092048f5638198d8bf21c40bf03e41e20d004882000fe07d03680b7a085f01e40f004001fc0fa05c01d80b78187102f80f205e02c015a08c04001fc0fa05c026df00fe07d030813407602df206b03341760a004e8248123c409b03e41e40c004c024812207f03b019c08003800c005b880f2066827c13a091e203e41e40f106682b4124091d121c40be03e41e40f1056824812208003f81f40e98d83880f2078030413809204882000fe07d0380100038018bf40c105f02f014409c049024408002c00e0063ab1c0c38817f038819005a0290127030e205f41e40c0049024410007f03e81c40c205a02a010007002d00e5f809402c415a091038819c06e024d601c409703b01800a404881b809804001f00b388099049824408002c00e75638185f010007f03e81d00e206601df102fe08003f81e80e206e033815c053ab83880dc049024409801c00c70234383380fe05f02a75631b17443880f006082c412208003f81f7e41e40da06a02dc14009904a024be41e40f1070833415e0a2048fc83c81e20e106f028013a092048dd10e203e41e40f106002601240650200094031d58c6c5d10e203c015c0ac04001fc0fa030e205f825c08003f81f40e202f015003bab1c0cbf45d10e204b81a00cf050027412409103f81f40e206e03300e005e02600a756381871025c07f03e81c40dc06601c00c005e02600a4b80e206e01f00dc05e02a014f102fe0f907903c01c20c004882000fe07d02a81000317e8ba212805602a006e0300130023c015c09803f81cc0de018,0x227021ff21b6214520521fe11f701f0c1e9b1e1b1dc21d011c4d1c011b4f1a671a1d199218ed183c17e516fd16651601156915201452137712ea12791215119710d610560faf0f580ef50e360dec0d880ce10c200b860b130a2b09b8091e08c7084707c907630717068a061a05b7054704ad042003a2029301df017b00c900560000) else (if page < 20 then (0x3ab1ac438817c05701f40e807103081700a803001780665807d03880ec05e02d0124001f40e806c02e00f00700320120053880f9079030015c09103e81c40da04001700a38808003e81d00e206b01800bc053c4038819c0ae03e01800a404c02400b75635887101e408003e81c40b805a02a00c005e029012007fab1c0c2f808003e81c40cc05c01df101fe0f9079030015c09c03e81c40c205c02000c005e02900e0050017d58e061c405702000fa07102e00c005e0290120050017d58e061c405702000fa07102e00c005e02900af56381871010007d03a01c40cc05c01800bc053d58e0607d03881b40cdc407c83941600ad054824812202ceac7032aa071023a0ae03880c005e02900fdf80e203e41e40cd0568244051c407f83e41e40f10497101f20f207882b415209204880a2fc07101f20f206682f015a0910145d00e203c813a09200f0042e012e09402f015c0ad04602000e206701f00dc06002f014dc0100071033814006002f014f101820af04c8244081c404001f40e805c01800bc05201b00774037687100fa07101800bc05a029e806ed0e201f40e203801800bc05a029e203e41e409d04c8248123c40be03e41e40f105f02bc11c07d02e00c405a02be203e41e409f04c8248123c407f03e41e40c004f824812207e02000565003801b80c005202400c801f880fe07902bc15a092048f6a3a01abcba01c409702b812407103200c005e02900f8013c81c20d605d828013a0920467c839c16e0b005482934015a0a9051028013e092048f101fc0fc07c83c81e20e105702a413e092048eb034387102e00fe07e03e41e40e106c03341920c004f824812208804001c40d8030e203f81f80f907903c41c209c04c8248123a00ad0548288140092048823aaa071014009d04881f40f406c01800a404801900a802b880f907902bc152092048f101f20f2070836019a0af04e8248123c407f83e41e40e104901fb8810007c83c81e20e1057827c1380980490247880fe07e03701b40d006703341880be05e02a813e08ce204d80ce05701f0098033c408003e41e40e105e02a8132091040f101c20d805c02c0152099048e802c01520a2050027c1240910466802c015e0a205002641240910467883ac1760ad0520247880f907903841800ac049010005801e00c756381955038807f03e81bc06002d014809c04801f0027101f20f207882bc15a09f0497102fc0f207082c015e09d04902440fe07a02b807f880f207083501a00b0057827c1240918003f01c20d0067833017c0bb04f82701237e03f81e80ae04f01f00dc05f7e03f81e80dc05702780f806ff40f406c02a81340780380190090033c408003f81f20f2078838415e09d04902440fa07a02d015808001900ac001fc0f9078838419c0c905b828013c091e205f82000f907903c01c20af04e824812207f03e81c00ae040,0x20821fce1f771efa1e621df11d731cb21c3f1b591aa51a0b1971192518b4182717c1177717061693163a157b151714cd144f13dc135c130512601209117e111a10c310020f9f0f560ef30e5b0d4c0cc10c5e0baa0b530ad50a7e09e6093408dd085f07fb078b071b06d206470593052f048a040c0381031d02b9023d015700cc0000) else (0xe203e41e409204881f40e206102e810003fc407c83c818009204881f40c205d020007fc419a0af0510280132092048f101e40f005782b4124091aa808003881b00ca05001e00e005a029e203c81800a004c024812205a02a013008001c00c7101f20f204881f4080020eac7032aa071015008003e81c40b802d014f1010007d03280c005a01be202a0100071036019c07c030014809002d5500520190050027d01b007c03b01800b404801f005d540e202000fa07a03600f806002d014806402bd58e061c404001f40e206402e00c005a029eac7030e2046410007d03881700600290127101fe0f205782b4124091bf01c407c83c813a09204880b0051c407c83c818009d049024408002c0140063ab9ac758808eaa008f58804f880f207603981600ad0466b00e203e41e40c0048813008002c0147101f20f20600260124091046010005802800c5f80e203e41e40920140078030010e203e41e40c0058024812204c02000b005001e00c7101f20f20600260124091026010005802800c7102f80ff07c83c818009f04e02000fa07103081680a804001800bc05a01c00af5638185f025808003e81c40cc03b01800bc05bc407c83c815a0a904e824812202ce203e41e40c004e024409804001600a0039c407b02f81700a904f821f880f9079030013a092048810005802800f71025c12c07c83c81800ae04e824812208003e81c408003001780a0031c40be03e41e40f0060027412409104001f40e205c02000bc050018e203e41e40c0054827412409102000b0031800bb055027812208c02000b005001e,0x123011a5111a10b710600fe00f3b0ee40e570e000d750d360cc70c2d0ba00b130abc0a4909be09a6098e0976095e0907088707ef077c06d7063f053f04a5043403a9035202c701e10108007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1318 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8502 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000204000000000000000000000006000020020002200000010000000080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8503 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8503 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8503 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8503 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8503 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8503 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8503 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8503 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8503 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8503 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8503 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8503 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8503 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8503 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8503 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8503 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8503 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8503 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8503 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8503 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 38, refAt (1280+i.val)<8503 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1318) : refAt i<8503 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8503, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1318) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8503, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1318
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x319018dc0c7c06370765018d40c9e101a0327844780c9e0a4a0327829080c9e01920327821980c9e065a032782a880c9e064e0329819080ca60652032f828580cbe0a52032f80c180cbe02c6032f828780cbe09fa032f828a80cbe036e032f80e180cbe0a32032f82d880cbe1002032f838e80cbe0c22032f802580cbe13ce032f821581fd2065b03430196c0cbc065b0529019640d0e0a420343821780d0e101a0343844780d0e0a0a0343828480d0e0a1a0343828980d0e0a2e034382d580d0e139a034383b280d0e0a3e034381a1814aa065b080d0196c223c065b05050196c154c065b087d0196c143c065b0a3d0196c1454065b0611028c40356039200d5809d80356147e00d5802b8035600aa00d58150803560a4600d5824880356101a00d58293803560a4200d583f5803560a1600d5819680356062a00d584b38035610aa00d583058035606de00d58426803560a2a00d58294803560a3200d5830880356118200d5841b803560b6600d581ab8035601aa043981a7810e603ae0439810d810e608fa043983b0810e60ece043983ab810e6044a043983e6810e608e604c2806ac0cb401ab0a3f006ac015401ab013b006ac072401ab080d006ac213401ab036f006ac14a401ab0967006ac145401ab0519006ac184401ab060b006ac1fac01ab050b006ac215401ab08c1006ac20dc01ab05b3006ac0d5c01ab0829006ac014401ab0525006ac148401ab00c9006ac10cc01ab02dd006ac0a9c01ab042f006ac017401ab00a1006ac03540873051f021cc060c08730861021cc13f40873058d021cc070c129500d5809d80356039200d583f5803560a1600d5840680356147e00d5802a80356065a00d5842a80356109a00d581b7803560a5200d584b3803560a2a00d5828c803560c2200d58460803560c1600d5841b80356014200d584f5803560a4200d5802e80356085e00d58153803560b6600d581ab8035600ae00d5818a8035600a200d5829280356019200d5815080356086600d582f0803560a4e00d5829180356050200d5811e8035613de00d5806a810e608ba043984f4810e602be043980a0810e60b220439820d810e60c66043982fd810e613a2043982d8810e6002e0439804b81be201ab00a1006ac148401ab005d006ac10bc01ab02a7006ac149c01ab0495006ac184401ab02d3006ac149401ab00c9006ac10cc01ab0523006ac124401ab0625006ac0354087304390241c0afc090701870241c00cc090708390241c1634090708eb0241c1764090705890241c01ec090705d10241c0b240907074d0241c225c090707d90241c12fc090704750241c1afc0907048f0241c1a3c0907048303ccc07640d0500d58050803560a4200d5802e803560c2200d5840d8035613e600d5821580356083a00d5820d8035613d200d582ec803560c6600d582fd80356028200d580c0803560b6200d5806a81e620b67052502d9c14840b6700c902d9c10cc0b67015302d9c027c0b670a0502d9c27f40b6705b30425c10ac1097041f0425c1764109705d50425c18cc1097019f0425428160a4a0a05804d82816033a0a0583da827c2140702a7051e4230605a608c1852282306135a08c182a882306147a054e8196c1fac065b050b0196c0724065b02d30196c04ec065b0a3f0196c0144065b05250196c1484065b00c90196c015c065b04330196c0b74065b080d0196c149c065b09cb0196c125c065b033b0196c223c065b05290196c1414065b05090196c1534065b05150196c1464065b06110196c0cb4118305510460c28a411830a030460c079c11830a450460c10bc1183032b0460c23ec118300a10460c2304140b033d0502c060c140b08610502c20fc140b04fd0502c1634140b05d10502c06dc140b01c104eb4230605a608c1840682306147e08c1802b82306139608c18447823060fd608c1828582306027608c180e482306065a08c182a882306148a08c1851482306065608c1819d823060a5208c18282823060a1208c182a6823060a2a08c1828c823060c2208c180508230613d608c1829082306140608c1847d82306085e08c180f382306109e08c1829382306092e08c1802a82306054208c1829282306086608c1816e823060bc208c185028230611820a07822e8281e13d20a0781648281e02be0a0780a08281e0e8e0a0782c88281e06660a07820d8281e123a0a0783198281e04220a0782d88281e096e0a0780bc8281e11620a0784ea8281e021e03308502c0284140b05210502c10bc140b080d0502c223c140b05050502c1424140b054d0502c1454140b05190502c1844140b033b0502c14a4140b01c90502c0b4c140b05250502c0324140b04330502c061c140b00330502c1634140b05d90502c1624140b02a90502c01ec140b05d10502c0b24140b01410502c2474140b03330502c23c4140b07af0502c06a40bad091d8050824760a42091d821782476101a091d8293824760eba091d82c282476096e091d833e824760eb2091d815182476066a091d840f8247602ea04d48460c02841183080d0460c223c118305050460c14241183054d0460c1454118305190460c18441183033b0460c14a4118301c90460c1494118304330460c0b7411830a410460c27cc1183042b0460c1074118305d903a340cb61396032d819d80cb60a52032d840680cb6109e032d816980cb6065a08c1815382306135a08c1819582306013e08c1850282306033a08c180cf8281a065b080d0196c223c065b05050196c1424065b054d0196c1454065b05190196c1844065b0a3d018e404ee147e013b802b804ee00aa013b8150804ee05ba013b8291804ee0922013b8293804ee0582013b809d80cb6023e032d848e80cb60b56032d852480cb60926032d811b80cb61012032d82d380cb6047e032d815780cb6042e032d810e80cb61496032d819280cb61396032d81ba80cb606c2032d81b980cb606b2032d846080cb60a5205328192c0b74064b03410192c0cb4064b033f0192c0c94149b08c10526c14a40a65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b83d38012e0926004b82928012e0a42004b80648012e0866004b84068012e05d2004b84968012e06b6004b81ae8012e06aa004b82858012e0a52004b80c18012e02c6004b82878012e09fa004b828a8012e036e004b80e18012e0a32004b82d88012e1002004b838e8012e0c22004b802580c6e13ce031b821581fd205d305210174c10bc05d3080d0174c215405d305050174c142405d3050d0174c144c05d305170174c16ac05d302e9018dc273406370765018dc147c06370377029540ba6101a02e9842a80ba60a0a02e982a980ba60fda02e981a580ba606c602e9817480c6e0a1e031b828380c6e0a92031b829480c6e0a2a031b829f80c6e0a32031b829b80c6e147a0610818cc0c9c0633) (ReplayFast.packedGroup 2 0x25c04ec00970a3f0025c0144009700570025c0154009702a10025c148c009704910025c2034009705270025c0724009700d50025c124c009702370025c2024009707a70025c08fc009702af0025c085c0097021d0025c0c64009709cb0025c21540097004b018dc1f5c0637034d018dc1d9406a5004b82918012e0a4e004b811b8012e0542))))
def a0 : List (Nat × Nat) := [(37,0x3880f9079024812207d038818408001f), (157,0x3880f9079024812207d030817408001f), (372,0x7101fc0f205702a013809204001f40e205c01800b405201c), (402,0x6ed0e203f81e40f005702b013008003e81c0060018), (406,0x7101fc0f205702a013009204001f40e205c01800b4052018), (1120,0x1d58e065fa2e895503880f907902bc12409104001f40e205c), (1166,0x7101fe0f207303341800bc05682a813008c04001c40d006102000bc052018), (1281,0xeac7032aa071010007d038817005a029), (1282,0x1d58e061c409682000fa07102e00f805e02d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31f843280c7e0c1a031f844580c7e11d6031f840d80c7e057e08388028c28fc00a300550028c035400a3004b0028c0db400a309df0028c0dbc00a305290028c0dc400a301c70028c259c00a305150028c146400a306110028c0c6400a3080d0028c182c00a308370028c1fac00a3050b0028c215400a302a10028c015c00a303150028c0c6c00a3054f0028c03dc00a303570028c24cc00a303670028c149400a301830028c0144063f0521018fc0324063f02dd018fc1bec063f0947018fc1954063f0169018fc0da4063f0865018fc1744063f0845018fc250c063f045b018fc1074063f0365018fc0524063f00cf03ba40c6e0a46031b824880c6e0a42031b80eb80c6e04fa031b81108160a06330525018cc28fc06330055018cc03540633004b018cc0db4063309df018cc0dc406330183018cc071c06330967018cc145406330519018cc203406330855018cc015c06330315018cc1fac0633050b018cc04ec06330051018cc1484063300c9018cc0a8406330527018cc148c063309c1018cc26b406330219018cc08e406330a47018cc15440633054f018cc0d9c0633042f018cc10640633093b018cc055c06330199018cc070c063304cb018cc1bec06330675018cc02bc063302d1018cc0c64063702a9018dc02e406370601018dc0a540df1031980d180c66033a031980d380c660a4a0319829080c6601920319821980c66101a031982f080c6609d20319838380c6600660319814980c661036031984cd80c6608ba0319815b80c660abe0319821f81c3a01ab07eb006ac142c01ab004b006ac04ec01ab0a3f006ac014401ab0525006ac148401ab00c9006ac015c01ab02c5006ac0a8401ab0433006ac0b7401ab0523006ac124401ab080d006ac189401ab05e1006ac149c01ab09cb006ac125c01ab0339006ac0cec01ab088f006ac277c01ab0529006ac141401ab033d006ac142401ab01c7006ac060c01ab054d006ac145401ab0519006ac184401ab00d5018cc0cac06330319018dc154406370a29018dc079c06370933018dc087c0637042f018dc0ccc0637093d018dc070c063706fb018dc251c06370655018dc05a406370335018dc174406370249018dc24440637045b018dc1a6c0637055f018dc07b406370299043940c660a4a031984e580c6613be0319819e80c6603060319829080c6601920319851f80c6608660319803980c660632031b80be80c6e00ca031b80b680c6e0caa031b82c980c6e036e031b802381bda06330525018cc01cc0633080d018cc272c0633088f018cc141406330509018cc153406330515018cc146406330611018cc277c0633033d018cc060c0633033b018cc14a406330a3f018cc0a8406330433018cc178406330523018cc148406330969018cc2004063301c3018cc0674063301a3018cc132c063306fb018cc13a4063300a7018cc05a4063305d1018cc24440633045b018cc094c0633029902af403de013a083c806ac203401ab0a3f006ac015c01ab09cb006ac223c01ab0505006ac142401ab054d006ac145401ab0519006ac184401ab0525006ac012c01ab0339006ac277c01ab033d006ac060c01ab01c7006ac04ec01ab0051006ac148401ab00c9006ac015401ab02a1006ac10cc01ab05e1006ac149c01ab0523006ac270401ab09ad006ac086401ab0239006ac0c8c01ab031d006ac106401ab042f006ac035401ef00f7018cc1f440633045d018cc0664063301c3018cc0674063301a3018cc157c063304cb018cc1bec06330299018cc02bc0633017d018cc0b4406330969018cc094c063304e9018cc1be4063302a9018cc0a540c01025382938094e092e025382928094e053a0253805c8094e0dae0253814981c1a01ef080d007bc223c01ef0505007bc142401ef054d007bc145401ef0519007bc184401ef0525007bc060c01ef01c7007bc0cec01ef0529007bc148401ef00c9007bc10cc01ef00f70129c200404a7093b0129c199404a700810129c290404a7017d0129c19c404a700330129c06ec09d100f78293803de0a4600f7811c803de101a00f78447803de0a0a00f78284803de0a9a00f7828a803de0a3200f78292803de0a4200f78064803de033200f780e1803de034600f78265803de0df600f7833a803de015e00f7840d803de006600f783b9803de09d200f7837c803de01ee025381548094e09f60334806ac148401ab09cb006ac28fc01ab0057006ac26b401ab031d006ac10bc01ab004b006ac0ce401ab09df006ac270401ab0323006ac106401ab0219006ac0b7401ab0525006ac10cc01ab033d006ac203401ab088f006ac141401ab0509006ac153401ab0515006ac146401ab0861006ac184401ab0183006ac071c01ab084f006ac1fac01ab050b006ac04ec01ab0051006ac032401ab02a1006ac178401ab0527006ac148c01ab0253006ac25a401ab00d5018cc200406330a35018cc117406330199018cc070c0633019d018cc27ec063304cb018cc1c2406330701018cc0ff4063300ad018cc02bc063300b9018cc17ec06330903018cc100c0df1025382908094e063a025382178094e06460253820c8094e05ba025382928094e0866025384068094e111e025382828094e0a12025382a68094e0a2a0253828c8094e10c2025380c18094e038e025383f58094e0a16025380be8094e00c2025382658094e1206025383d18094e0386025381488094e06620253849d8094e04a60319819980c6603d20698806ac28fc01ab0057006ac26b401ab031d006ac012c01ab0339006ac277c01ab09c1006ac0c8c01ab0419006ac149c01ab0523006ac08e401ab0219006ac203401ab088f006ac141401ab0509006ac153401ab0515006ac146401ab0611006ac149401ab033d006ac060c01ab01c7006ac0cec01ab0529006ac014401ab0521006ac032401ab0433006ac0b7401ab0969006ac210401ab0199006ac070c01ab019d006ac132c01ab06fb006ac1c2401ab00af006ac0b4401ab02a9006ac02e401ab06f9006ac0a540c01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13b807b804ee125e013b8308804ee0a1e013b828c8145201ab080d006ac223c01ab033f006ac0d0401ab0325006ac14a401ab090f006ac16ac01ab050f006ac145c0a210051802580146027600518292801460a420051806480146147e0051802b8014600aa0051815080146086600518406801460bc200518293801460a46005183f5801460a160051806a80146062a005184b38014610aa005183058014606de005181b6801460a2a005182948014613be0051828c8014606e20051830880146038e0051818c80146106e0051818d801460a9e0051847d80146085e0051807b8014606ae0051824a8014612660051810f8014606ce0051802880c7e0372031f80e180c7e0fa2031f840080c7e127a) (ReplayFast.packedGroup 2 0x4b851f8012e00ae004b802a8012e0542004b82918012e0922004b82938012e009600518028804ee0926013b811b804ee0b42013b8404804ee0b4e013b83d3804ee047e013b8170804ee055e013b810b804ee043a013b806a804ee1396013b81b0804ee06e6013b81a8804ee06b2013b81ba804ee0a52))))
def a1 : List (Nat × Nat) := [(37,0x1c407c83c812409103e818408001f), (106,0xe203f81e40f005702b013008003e81c0060018), (123,0x1d58e061c407f02b810007f03e80bc05a029), (297,0x38812c050027412806c01e00b404801b), (397,0x7101f20f10548280132091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18d845f8174202770397009dc1d9402770393009dc149402770073009dc060c02770521009dc031c02770801009dc24ec02770665009dc0e3402770065009dc05b402770655009dc07a40277024f009dc06dc0277069b009dc0a540ded01358025804d612c20135806e804d6072e01358290804d60a4a0135802a804d6070a01358063804d60a4e0135851f804d605420135814b804d613b201358282804d60a12013582a6804d60a2a0135828c804d600a201358308804d6072a01358294804d613960135818b804d6092e013583f5804d60a1601358162804d605ba01358291804d6092201358406804d60c4a0135807b804d60aa2013580f3804d6026a013b81c9804ee1266013b810f804ee0fca013b849e804ee0386013b84a3804ee071e013b8124804ee0d36013b82bb804ee03da013b823b821ca026b01e7009ac1484026b0961009ac0e14026b005d009ac0a9c026b02dd009ac1494026b0433009ac0a5c026b09d9009ac1414026b0509009ac1534026b0515009ac1464026b0861009ac060c026b00c7009ac1844026b0395009ac14a4026b0431009ac149c026b0497009ac058c026b00a1009ac1634026b08c3009ac2334026b081b009ac2064026b0957009ac20fc026b01b7009ac0704026b09d702e8403760a4200dd829280376009600dd84b08037600aa00dd81c280376018e00dd829380376147e00dd815080376052e00dd84ec803760a0a00dd8284803760a9a00dd828a803760a3200dd8028803760c2200dd833180376072a00dd829480376139600dd818b80376086200dd840680376109200dd824b803760fd600dd8285803760a4600dd82488037613be00dd84708037600ae00dd82a880376141200dd80f38037600ba00dd80508037601ba013580d4804d60336013580cf804d60f6201358328804d613ae05d0806ec015401bb004b006ec148c01bb0491006ec1fac01bb050b006ec0a5c01bb09d9006ec203401bb0961006ec212401bb0395006ec14a401bb0505006ec142401bb054d006ec145401bb0519006ec184401bb0527006ec28fc01bb02a1006ec014401bb0385006ec277c01bb0663006ec238401bb0057006ec282401bb00a1006ec27ac01bb0521006ec017401bb0551006ec079c01bb0a0f006ec149401bb00c7006ec272c01bb0317006ec00a401bb0497006ec10cc01bb02dd006ec27c401bb02c9006ec057c01bb0141006ec04d401bb02a3006ec10ac01bb05d5006ec1d1c01bb071d006ec27fc01bb02cf006ec0e3401bb00bb006ec19f401bb0907006ec084401bb0179006ec026401bb0787006ec12dc01bb09d5006ec1ac401bb00dd009dc22c40715013580a0804d612c2013581c2804d602be01358293804d605420135814b804d613b201358282804d60a12013582a6804d60a2a0135828c804d600a2013581ca804d60a5201358308804d60142013584f5804d60a420135802e804d603ce01358292804d6018e01358014804d6086201358406804d610920135824b804d60866013582f0804d60f7e01358517804d613da013582c8804d602ea0135804c804d601660135851b804d608ba01358378804d60bae013584ea804d609aa01358483804d60e26013584d1804d60e66013580c6804d6071a0135815b804d6021e0135809a804ee071e013b8154804ee0172013b814a804ee1036013b8009804ee1272013b81c5804ee0f02013b8138804ee0eba013b82f8804ee0bc6013b81598091200af0521002bc149400af00c7002bc10cc00af02ab002bc280c00af0153002bc027c00af0073002bc281400af054f002bc173c00af09fd002bc176400af02a3002bc10ac00af05d5002bc06a400af019f002bc1bc400af04d1002bc0b2c00af02a502ed401560a4e0055851f801560542005580258015612c20055814b8015613b200558282801560a12005582a6801560a2a0055828c8015600a20055830880156072a005582948015613960055818b80156005200558406801561092005583f5801560a160055829280156086600558460801560726005584ef801560432005584b780156072e005581c08015600ae005580df801560386005583e88015612760055840c80156071a005583878015603d20054802bc258400af004b002bc26b400af037d002bc0a5c00af09d9002bc1fac00af0527002bc28fc00af02a1002bc141400af0509002bc153400af0515002bc146400af0051002bc184400af050b002bc203400af0849002bc0e5400af0529002bc230400af0393002bc25bc00af0381002bc106400af02dd002bc149400af0433002bc277c00af0397002bc218400af0183002bc148400af00cb002bc086400af09cb002bc0c5c00af0431002bc015c02770447009dc01840277071f009dc25240277070d009dc0e3c02770291009dc0924027701f3034f4015e12c2005780258015e135a005781be8015e052e005784ec8015e0fd6005782938015e147e005781508015e0a0a005782848015e0a9a0057828a8015e0a32005780288015e0c22005782858015e101a005784248015e072a005782948015e1182005781c98015e12de005781c08015e0832005782928015e13be005781cb8015e03060057810c8015e0a460057811c8015e13960057818b8015e0052005782908015e0862005782198015e05ba005782f08015e12d6005784228015e0cd6005780d38015e033a0057840c8015e0e1e0057802a8015e0526005780ee8015e03c2005783838015e0f9a0057826c8015e05520057810581aaa00ab02b7002ac1a6c00ab0699002ac136400ab01f3002ac075400ab038f002ac041c07150051808f80146023a0051808b80146071a005183f7824e200970a3f0025c0a84009705230025c1244009705270025c1494009705210025c0154009700570025c012c00a3046d0028c11bc00a3066d0028c0bb400a302e30028c1f0400a309230028c130c00a304930028c08dc00a305a70028c274c00a302ef0028c137c00a302f10028c0bac00a3014b0028c10bc0bf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55830880156072a005582948015613960055818b80156005200558290801560862005583f5801560a1600558292801560866005582918015609220055802a80376070a00dd80638037601ba013581cb804d603060135809a804ee0a9e013b8504804ee0eca013b8039804ee0726013b813e804ee0442013b809d807b6032a01ed80e1807b6033a01ed80d1807b6128e01ed832a807b609d201ed81c7807b612d601ed8124807b603aa01ed8151807b6085201ed8210807b60d9e01ed82e8807b6052201ed80b4807b60c9601ed805781cca03ab080d00eac094c03ab070700eac11dc03ab029300eac15dc0d35018d8292806360306018d829080636018e018d832a8063600e6018d8219806361086) (ReplayFast.packedGroup 2 0x28c012c00a302970028c258400a309d90028c141400a305090028c153400a305150028c146400a306110028c20a400a30051002ac071c00ab01c9002ac147c00ab09df01c9401460a4e0051851f801460542005180258014612c20051814b8014613b200518282801460a12005182a6801460a2a0051828c8014600a2))))
def a2 : List (Nat × Nat) := [(37,0xe203e41e409103e818408001f), (40,0x3880f9079030013a09204881f40c2040), (43,0x3ab1c0cbf45d12aa07101e00c005c02b810007d038817005e02d), (198,0x3ab1c0c38817e09703f810007f03e80c005e02d), (234,0x7102580d006782c014009d04902440d803c01680a804801b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7590175c07ac05d7075d025b40b8e014202e3851380b8e0c2202e3829280b8e13e202e384f480b8e033e02e3822d80b8e0ca205d08138c0d1c04e309c7018a405ee054e017b802a805ee147e017b8025805ee00a2017b80f6805ee0a2a017b828c805ee0fd6017b8406805ee0a4a017b8290805ee0272017b8021805ee023a017b808b805ee068e017b842a805ee06be017b840d805ee138e017b847d805ee018e017b8050805ee062a017b8125805ee13aa017b80bd8268a049700a10125c14840497042f0125c289c049706110125c279c049702450125c051c049707b10125c05d4099102458050809160a420245829280916018e02458513809160c22024582ec809160ba2024583778091602f20650809bc1484026f042f009bc0a9c026f0525009bc10cc026f0a3d009bc054c026f00a3009bc04e4026f0043009bc290c026f035f009bc1764100d0055851f801560096005580288015603da0055828a801560a3200558308801560cc6005585138015601ba00558511801560fd600558150801560a4a005582198015605ba00558406801560bc200558293801560a460055829080156135a0055811c8015600aa0137809d804de05be01378065804de030601378430804de085e013784e0804de026a0137820c804de048a01378299804de043201378125804de138e013780f7804de026e0271813880b8e005202e3802c80b8e10aa02e3828280b8e05c602eb80e180bae034e02eb80ce80bae05d602ef80ab80bbe128202ef812780d9a05d702dd0175c19ac05d708190175c1bec05d7070f0175c0b4405d702b70175c180405d7069b0175c0aa405d70293038340b8e083202e3829080b8e085e02e3829280b8e100202e3849d80b8e0cca02e381b380b8e00c202e3812780b8e0d3602e3834f80b8e03be02e380f280b8e052202e383e680b8e0e1a02e380e780b8e028603648138c28fc04e3004b0138c014404e300dd0138c288c04e301ed0138c145404e305190138c184404e300550138c148404e309ad0138c04ec04e3042f0138c0b7c04e309c10138c04d404e304190138c198c04e30a270138c091404e305330138c092c04e301ef0138c271c04e302190138c149404e301830138c032c04e305270138c148c04e302390138c10cc04e302dd0138c178404e303150138c22ec04e308190138c09c405c701c30171c068c05c706fb0171c19d405c702d10171c206c05c706010171c00bc05c702a90274409c6147e02718025809c600a2027180f6809c60a2a0271828c809c60c220271802a809c605ba027182f0809c60a4a02718219809c60a42027184d6809c6027602718217809c603060271816f809c613820271809a809c608320271806e809c6144602718331809c6144e02718122809c60a6602718125809c6138e0271818a809c611760271840c809c60432027180f7809c6026e02718065809c60a4e02718291809c6047202718150809c610020271849d809c60e3a02718332809c6066602718216809c602fa02718127809c609960271834d809c6035e027180dc809c605260271849b809c60e320271814d809c6053a0688809bc1484026f042f009bc1494026f0183009bc032c026f0a27009bc1844026f02a1009bc10cc026f05e1009bc04dc04e300430138c047c04e3011d0138c045c04e303150138c0d9c04e3081b0138c093c04e300150138c05fc04e306750138c1a7c04e301ad0138c06e404e301c30138c0a4404e300b10138c1eec04e307330138c018404e305d10138c10b40c89024b82928092e0306024b82908092e0196024b82938092e0a46024b811c8092e0a32024b83f58092e0a16024b82838092e0542024b82198092e05ba024b84068092e0bc2024b81a38092e0a96024b80908092e00b2024b845d8092e0c12024b840c8092e148e024b83f28092e1276024b80ab8092e0016024b80e18092e033a024b833a8092e0e0e024b840d8092e0552024b805c8092e0ee6024b827d8092e01c2038e8122c1064048b05210122c10bc048b02dd0122c1494048b04330122c2184048b0a270122c1844048b0a3d0122c028c048b07bf0122c010c048b011d0122c045c048b09290420407b601ba01ed8511807b6101a01ed82a6807b612ce01ed8284807b600b201ed8282807b6111e01ed84e38181a00ab0a3f002ac012c00ab0051002ac26b400ab013b002ac20a400ab0055028f404ee0fd6013b8285804ee101a013b81a7804ee0a9e013b81be804ee00b2013b84e38223a00ab0663002ac277c00ab08e1002ac28fc00ab004b002ac014400ab0a2d002ac04d400ab0153002ac149400ab0433002ac178400ab0521002ac10bc00ab0419002ac028c00ab0055009dc14a402770457009dc22340277036f009dc157c0277019d009dc00ec0e01013583f5804d60a1601358406804d606ae013582a8804d607020135802c804d6138e088e802ac148400ab042f002ac198c00ab09df002ac238400ab0523002ac0a0400ab09ad002ac28fc00ab004b002ac014400ab00dd002ac149400ab0433002ac124400ab0527002ac106400ab0153002ac028c00ab0a3d002ac04e400ab0043002ac047c00ab0055009ac290c026b0347009ac0d9c026b00a9009ac02dc026b0709009ac05dc026b008b009ac1bbc026b04c9009ac1e8c026b02d1009ac172c026b02cb009ac0d94026b0369009ac2054026b024b041740376101a00dd842680376109200dd802c80376138e084e802ac198c00ab09df002ac238400ab00a3002ac054c00ab0419002ac148400ab042f002ac149c00ab0523002ac08e400ab09ad002ac014400ab004b002ac28fc00ab02a1002ac149400ab0433002ac203400ab0139002ac010c00ab011d002ac045c00ab0347002ac259c00ab084d002ac271c00ab01ef002ac145400ab0a43002ac0c5400ab0519002ac206c00ab0015002ac28e400ab0889002ac061400ab0077002ac193400ab0661002ac16f400ab0177002ac133400ab029d002ac172c00ab0687002ac09cc06d1) (ReplayFast.packedGroup 3 0x10f808780cc205df01410177c0cac05df015f0177c0b2405df00a10177c149c05df04950177c148405df01750177c026405df06f10177c196405df08f10177c0aa405df01eb048e40bae0a4e02eb824a80bae009602eb829280bae086602eb816e80bae101a02eb829080bae070a02eb805080bae05c602eb816480bae02be02eb80a080bae05d602ef83df80bbe054602ef821580bbe0e8e02ef81c680bbe03d602ef82c280bbe0cfa02ef815480bbe042202ef848380bbe096e02ef80bc80bbe116202ef84ea80bbe021e038a8175c0e1405d7015f0175c0b2405d705270175c125405d7080d0175c148405d701750175c026405d704d50175c175c05d706590175c0e3c05d7038d0175c0aa405d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f85138043e00aa010f809b8043e026a010f824a8043e0a4a010f82198043e05ba010f84068043e0a42010f81758043e138e010f81958043e0142010f81718043e0592010f80af8043e0282010f81778043e0f7e010f82158043e0e8e010f81998043e03d6010f848e8043e0552010f81088043e120e010f825b8043e02f2010f84588043e13aa) (ReplayFast.packedGroup 1 0x43e147e010f80258043e00a2010f80f68043e0a2a010f828c8043e0c22010f83318043e13be010f84708043e02f6010f82938043e01ba))))
def a3 : List (Nat × Nat) := [(42,0x7101f20f206002bc12409104001f40c2040), (110,0x2aa87101f20f20600270124091030810004201e), (135,0x3880ff07c83c818009204882000fa06102000f8052018), (154,0x1c407c83c81800ac04e024812206102000b004201e), (157,0x1c407c83c81800a804e024812206102000a004201e), (189,0x1c407c83c818009204882000fa0710308174080029), (246,0x32f07101f20f20600270124091030810004201e), (290,0xd621c404001c40d8066032014005e029), (293,0xd621c404001f40e206602800bc052026), (312,0x7101f20f206002701240910200078038018), (369,0xd621c404001f40e206602e00f805e029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3834d8078e0c1a01e380fe8078e08d601e383458078e045201e381618078e05ae04ca80dfc148c037f052700dfc08ec037f093300dfc1f94037f021f00dfc1254037f052500dfc1464037f061100dfc20a4037f051f00dfc060c037f052100dfc032c037f0a2700dfc10cc037f080d00dfc2004037f093d00dfc24c4037f086500dfc0a4c037f01e300dfc1834037f042d00dfc1954037f061b00dfc07f4037f01af00dfc1a24037f029d038c4044e019a0113851f8044e0096011380288044e03da0113828a8044e021e0113828c8044e144e011383088044e10520113828f8044e00aa011381758044e01ee0113809a8044e0cc60113816e8044e0a4a011382198044e10c20113809b8044e02f6011382998044e1266011383f28044e043e011382938044e092a011381508044e0a46011382488044e101a011381388044e005201138089806fe037e02ef80e180bbe0fa202ef849e80bbe103202ef80f180bbe0c1a02ef838780bbe0c3602ef815b80bbe021602ef834f80bbe039e03648089c148c022705270089c08ec0227021f0089c1494022701830089c1484022700cb0089c2034022706250089c251c022703690089c0924022701f10089c1a7c0227069b0089c1834022701fd0089c11ac0227068b0089c08a4022702c30089c0b5c099500cd851f80336009600cd80288033603da00cd828a80336021e00cd828c80336144e00cd830880336105200cd828f8033600aa00cd81758033601ee00cd809a803360cc600cd816e803360a4a00cd82198033610c200cd809b8033602f600cd829980336126600cd83f280336043e00cd829380336092a00cd80c1803360a4200cd80658033601ba00cd8511803360fd600cd8285803360a0e00cd815080336101a00cd829180336068e00cd82a58033600b200cd830480336019a0113832a8044e037e011380e18044e0fa20113849e8044e1032011383068044e11d60113815e8044e04c6011383878044e0216038a8066c2034019b0a3f0066c012c019b00510066c0374019b0a230066c1fac019b050b0066c141c019b054b0066c0d1c019b00590066c1824019b01ed0066c1454019b010f0066c1464019b0a270066c1844019b08290066c147c019b00550066c0bac019b00f70066c04d4019b06630066c0b74019b05250066c10cc019b08610066c04dc019b017b0066c14cc019b09330066c1f94019b01830066c1484019b00cb0066c25ac019b08010066c070c019b019f0066c068c019b09470066c19d4019b038f0066c250c019b038b0066c0bbc019b02f10066c1174019b04130066c044c019b00cd03b840bc6030602f1821980bc6103202f1840d80bc610da02f1801780bc6012204e88177c148405df005d0177c10bc05df06110177c20a405df051f0177c289c05df05250177c1e8c05df041d0177c174405df007b042140bae01ba02eb851180bae0fd602eb82a980bae070a02eb828280bae138e02eb81af80bae00b207c480bdc149402f7018300bdc148402f700cb00bdc10cc02f700a100bdc0b8c02f705d300bdc1efc02f701c300bdc10ac0e390137851f804de009601378028804de03da0137828a804de0a3201378308804de105201378087804de0a3e0137802a804de0cc601378513804de00860137808f804de02f6013781af804de06ce01378299804de01ee01378499804d2021f00550087c28fc021f004b0087c0144021f01ed0087c1454021f05190087c1844021f06630087c289c021f00dd0087c1fac021f050b0087c148c021f04910087c2034021f05270087c0a04021f023d0087c277c021f08e10087c043c026f013b009bc04dc05d702eb0177c282c05df02ef0178c016405e308550178c0d7c05e300570178c04d405e304950178c086c05e3047d0178c279405e3060d0178c26ec05e304b70178c0844129d02ef829180bbe092202ef829380bbe047a02ef814080bbe147e02ef802580bbe00a202ef808780bbe027602ef817580bbe141602ef84e380bbe026e02ef80f680bbe0a2a02ef828c80bbe0c2202ef833180bbe13be02ef847080bbe00aa02ef851380bbe01ba02ef83f580bbe0a1602ef840680bbe065602ef844780bbe00ae02ef850d80bbe0c1a01348175c04dc05d70a3f0175c012c05d700510175c043c05d7013b0175c07b405d705150175c146405d706110175c198c05d709df0175c238405d700550175c289c05d700dd0175c288c05d707eb0175c142c05d705070175c0a8405d705230175c124405d7080d0175c149c05d705210175c0d1c05d7054b0175c181c05d703850175c016405d706090175c015c05d701d70175c04d405d707610175c086c05d7047d0175c089405d702090175c1d9c05d704c30175c11cc098101378087804de147e01378025804de00a2013780f6804de0a2a0137828c804de0c2201378331804de13be01378470804de00aa01378513804de0a4a01378290804de027201378021804de023e0137808e804de022e013781a3804de06be01378138804de141a01378063804de013e01378218804de02a60137809b80bae084202eb82ec80bae0dde02eb80bb80bae02f202eb80d480bae0f6a0a10809bc054c026f009f009bc1494026f0433009bc1784026f09fd009bc05dc026f019d009bc1bbc026f0a13009bc1764026f045b02ad4043e147e010f80258043e00a2010f80f68043e0a2a010f828c8043e0c22010f83318043e13be010f84708043e0a4e010f82918043e047a010f802a8043e144e010f806e8043e0fd6010f81508043e101a010f82928043e0a42010f81538043e085e010f80bd8043e021e01378014804de00b2013781a3804de10aa013781af804de11f601378063804de0142013784f5804de05c6013784f7804de02be013780a0804de146e01378358804de00de013780ba804de013201378399804de09aa01378389804de0536013781b4804de052a0137813981a2a021f00550087c012c021f05250087c1484021f010f009bc031c026f032b009bc271c0709) (ReplayFast.packedGroup 3 0x8290089c043c0227051f0089c198c02270a270089c0a840227080d0089c010c0227011f0089c0d1c02270a0d0089c0d9c022707650089c14cc022702210089c093c022707410089c2674022701e5030d40336147e00cd80258033600a200cd802a8033605d600cd816e803360a4a00cd82198033603da00cd828a803360a3200cd830880336105200cd8087803360a3e00cd843080336030600cd829080336019600cd833180336144e00cd8150803360a4600cd824880336101a00cd8312803360a4e00cd809b8033601ee00cd80bd80336026a00cd829980336043e00cd80668044e138e0113811d8044e022601e3802c8078e037e01e380e18078e128e01e3819a8078e049201e380f88078e0d3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1378248804de101a01378293804de068e013782a5804de0c0e0137802c804de0c120137818d804de11c20137802b804de026a0137810d804de08fa013784f2804de0eae013784dd804de096e01378306804de04220a008089c28fc0227004b0089c0144022700cd0089c04ec022700550089c0bac022701ed0089c1454022705190089c18440227) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x137809d804de00aa01378175804de03da0137828a804de0a3201378308804de0cc601378513804de01ba01378511804de0fd601378285804de0a0e01378150804de0a46) (ReplayFast.packedGroup 0 0x4de02260137851f804de009601378028804de019a))))))
def a4 : List (Nat × Nat) := [(102,0x7101f20f2060024812208003e8184080029), (135,0x7101fe0f9079030012409104001f40c2040), (137,0x7101f20f2060024812208003e81840ba040), (155,0x7101f20f2060027812409104001f40c2040), (189,0xd621c409402000fe07d038817005e029), (223,0x6890e205f01fc0f907903c415a0a004f824812208003e817005e01d), (373,0x1c407c83c81800ae04e024812206102000b804201e), (376,0xd6217e09d02000fe07d03081580a803e01d80c405e01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298025800a6147e00298150800a60a4600298248800a60a4e002980148010e09260043811b8010e0b42004384048010e0b4e004383d38010e047e004381708010e055e0043810b8010e043a00438021801460c220051828c801460a2a00518287801460a16005180288033600aa00cd8282803360aa200cd8284803360aa600cd8286803360a2600cd828b803360b5600cd84158033610ee00cd829480336123200cd828f803360a6a00cd8295803360a9e005782908015e085e09cc802ac203400ab0817002ac271c021500518308801460a320051828a801460a1e00518285801460a0e0051810e80146042e0051815780146052e00518406801460a42005184e58014612c2005184ec80146118e00518282801460a9e005182a880146086200518284801460aa600518286801460a260051828b801460b5600518415801460a520051848c801460a3e005181cd801460a5609cc8021c0874008702170021c0a840087080d0021c198c008708290021c19cc0087051f0021c014400870043002ac21e400ab0055002bc1d9400af07d7002bc0de400af09c70085401560fda005581a68015606f6005582a78015600b2005584e381f12008702a10021c0144008705250021c1484008708290021c147c008700cb0021c19cc008706630021c0874008702170021c0abc008704330021c2034008700550021c010c00af00cd002bc271c00af010b002bc015c021f05290087c2324021f01630087c2404021f005901b94042e111e010b802c82152019b05250066c1484019b00cb0066c10cc019b080d0066c181c019b00570066c14a4019b08c90066c058c11790043809c8010e008600cd809980336023a00cd808b80336019a010b84e38042e0216010f82998043e06e605288085c14840217005d0085c20fc0217042f0085c1494021701830085c032c021704330085c1d94021701630085c1634021704fd0085c0d6c021702e70085c0c4c021708c30085c0704021709d502b840336069200cd83b280d1200ab0829002ac147c00ab0663002ac1f0c00ab00cd002ac0154021709c70085c042c021f02e90087c01640659010b81aa8042e00b203208066c1494019b01830066c1484019b00cb0066c04e4019b00430066c04cc019b08cb0066c0d54019b03630066c1064019b05290066c199c019b089f037d4014610520051828f80146043a0051810b80146055e005184b08014600a200cd846c8033606f200cd83b280dea00a302970028c276400a309610028c149400a305210028c20a400a3051f0028c032c00a306630028c087400a302170028c10cc00a300510066c0154019b00570066c14a4019b08c90066c058c0731005782928015e08660057816e8015e1232005782998015e0a1e0057828a8015e0a3200578430805ea00ab0673002ac198c00ab080d002ac1fb400ab07c3002ac0dfc00ab0389002ac0bd400ab0507002ac14a400ab054b002ac280c00ab0503029b40146052e005184ec801460a0a005184b08014610520051828f80146043a0051810b801460a4e0051808f80146023a0051808b8014600a20055802a8015e0a320057828a8015e0a1e005782858015e1232005782a88015e0a52005783b280e6200ab0527002ac258400ab0297002ac276400ab0505002ac014400ab0829002ac147c00ab0a27002ac1fbc00ab00f7002ac24e40705005182a980146070e005182878014612720051828a801460fde05188014c012c00530a3f0014c0144005301ed0014c1454005305190014c184400530a270014c198c005308290014c00a400ab01c7002ac072400ab051f002ac277c0a650029851f800a6009600298028800a603da0029828a800a60a3200298308800a6105200298513800a6054200298292800a6086600298293800a60a4600298290800a600aa00298087800a60a3e00298065800a6030600298175800a6019a0029809d800a602260029809b800a6138e0029811d800a600520057802c8015e00ae010b80398042e0216018d80e180636033e018d80d180636128e018d833a80636031a01a782748069e066a01a781788069e053a01a780f88069e057206228085c198c021708290085c147c021707650085c14cc021702210085c1494021700730085c060c021705210085c032c0217080d0085c20040217093b0085c1994021703330085c01940217016d0085c19540217024f0085c1d04021701b70085c0a540ded005784e38015e0276005781508015e0a46005782488015e101a0057809a8015e1436005784dc8015e0c1a005780fc8015e041207608014c148c005305270014c04dc0053023b0014c044c00530a3f0014c012c005300510014c03340053013b0014c0154005302eb0014c1494005301ed0014c1454005305190014c1844005308290014c043c0053051f0014c060c005305210014c032c00530a270014c0a84005304330014c2034005302710014c00a400af00570085c09f4021702210085c2774021701350085c01cc021701e30085c070c021701a70085c068c021709470085c13a4021703690085c0a74021702490085c07c4021706230085c21c4021707410085c19e4021703650085c1f940217010b03874078e0a4a01e380398078e044201e384148078e0a3e01e380c18078e0a4201e380658078e101a01e384008078e127601e383328078e06ce01e380328078e02da01e3832a8078e049e01e380db8078e0e8201e3814a81bda00af004b002bc014400af0271002bc203400af0855002bc044c00af0a3f002bc033400af013b002bc015400af02eb002bc149400af01ed002bc145400af0519002bc184400af0829002bc043c00af051f002bc060c00af0521002bc032c00af0663002bc289c00af00dd002bc1fac00af050b002bc10cc00af0523002bc124400af08e1002bc015c03c70a0d00f1c04d403c7015100f1c086c03c7047d00f1c279403c7080100f1c26ec03c704b700f1c070c03c702cd00f1c174c03c704fd00f1c174403c7081900f1c116c11c5) (ReplayFast.packedGroup 3 0x4630021c11840087046d0021c11c40087004b0021c28fc008702a10021c148c008704910021c149c008705250021c1484008707dd0021c0be4008702ed0021c0c3c0087054d0021c144c0087023b0021c136c008704dd0021c0484008700590021c14a4008705170021c1314008701ef0021c0c2c008702e50021c2244008702c30021c17e4008703050021c19ec008706430021c130c008706b50021c1924008702bd0021c0c1c008704df0021c23f4008702910021c07dc008701f50021c1d34008701070021c10bc008704b30021c12d4008702c90021c1c3c0087063b0021c15cc0087013d0021c1b14008704f50021c0c240087064f0021c15f4008708650021c038c008701850021c01ec0ed9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298248800a60a4e00298162800a60096002980148010e00860051824980146046e00518404801460b4e0051811f801460cde0051810b80146043a0051817e8014605f60051817b801460eca02f28021c00a4008706690021c1464008705150021c19b4008702c50021c1274008702dd0021c128c008705750021c1864008704a10021c11bc0087) (ReplayFast.packedGroup 0 0xa6147e00298150800a60a46))))
def a5 : List (Nat × Nat) := [(20,0x7101f20f204881f40c2040), (42,0xba01c407c83c8138092048818404201e), (43,0x74037687100fa07101800bc05a029), (133,0x174014409c04c02480c2021)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9390090c18a4024301dd0090c0784024303bb0090c0adc0243010d0090c1304024304d90090c1a7c024301cf01dc4047e0bc2011f82908047e02ba05be808ec00a4023b0043008ec2704023b0a3f008ec26b4023b0829008ec147c023b09cb008ec045c023b03bf008ec1474023b0525008ec060c023b0521008ec0324023b0433008ec0b74023b0523008ec1244023b09e7008ec0474023f042b008fc1074023f0745008fc18e4023f089f008fc0ef4023f01c3008fc1674023f063f008fc052c023f02d7008fc0ee4023f0893008fc097c023f06e5029e4047613ce011d84e5804760086011d84e080476147e011d84d6804761052011d828f80476022e011d8191804760a42011d8217804760a4a011d80c1804760866011d816e804760bc2011d833580476023a011f83af8047e08b6011f80a38047e0336011f82af8047e00460704808ec279c023b0043008ec2704023b07e3008ec1424023b054d008ec1454023b0519008ec1474023b0525008ec20a4023b051f008ec060c023b0521008ec0324023b089f008ec0474023f06bb008fc070c023f08dd02e0404760086011d84e0804760fc6011d8284804760a9a011d828a804760a32011d801480476077e011d8414804760a3e011d816e804760a4a011d8290804760582011d808f8047604ca011d84d5804760776011d808c804761036011d809680476023a0121816a821aa023b0043008ec2704023b02dd008ec20a4023b051f008ec1f8c023b0509008ec1534023b0515008ec1464023b0029008ec0efc023b02c1008ec047c023b0265008ec26ac023b03bb008ec2294023b03bd008ec0b4c023b0525008ec060c023b0521008ec0324023b0a3f008ec0a84023b0523008ec0474024302d70090c0a0c024302850090c1c84024305df0090c14f4024301c30090c0adc0243010d0090c239c024303b90090c11e402430243036f4047e0fc6011f82848047e0a9a011f828a8047e0a32011f80148047e077e011f851f8047e0542011f816e8047e0a4e011f84bd8047e12fe011f81dd8047e114a03bc808ec010c023b09c1008ec1f8c023b0509008ec1534023b0515008ec1464023b0029008ec0efc023b0525008ec060c023b0521008ec0324023b0523008ec1244023b06bf008ec26ac023b02cb008ec0eec023b06f1008ec0464023b01c1008ec17b41035011782908045e085e011782928045e0306011780648045e0866011784068045e0bc20117820c8045e0146011780a98045e0226011780668045e021e011783af8045e08b6011784278045e0336011782af8045e004607f88089c1064022705210089c111c0227092b02e94043e02a6010f80518043e0832010f82908043e085e010f82928043e0306010f82198043e019a010f82248043e116e010f822d8043e028e010f82c68043e108e010f81ff8043e132a059c8066c028c019b04190066c1494019b05210066c0324019b089f0066c1744019b092b0066c01dc019b086f0066c01240b79004384d68010e0a4a004382908010e0192004383ee8010e0a260043828b8010e0b56004380148010e147e004382198010e0a46004382488010e101a004382f08010e05be004384d48010e0502004384ef8010e145a004383ef8010e1172004381868010e07de004381d08010e0a8a004381d88010e07da004381df8010e0a32004382948010e085e004380a98010e0832004380518010e0a2a004382a68010e0a12004382828010e0a8e004382818010e0a6e004380218033605c200cd804280336009600cd81b580336005600cd8029803360b7a00cd819b8033600ee00cd83aa80336019a010f80838043e05aa010f822d8043e08ba010f83608043e0ba2010f812d8043e00c2010f83df8043e0a86010f80598222a020f071b0083c0164020f019d0083c00ec0e0100cd80c880336007a00cd801f803360ab607008025c1494009700a30025c1064009701530025c1484009700c90025c28d4009702e10025c10bc009702a10025c10cc009705230025c12440097080d0025c1784009709cb0025c223c0097001b0025c012c019b0a370066c26bc019b00510066c0164019b064d0066c0b54019b045b0066c1b04019b05d10066c0af4019b07bf0066c01bc0e6500858051802160832008580a9802160a4e008582918021604720085829280216086600858406802160a420085816d802160176008580c2802160d6e00858384802160c420085804580216058e008583df8174200b3055f038d40146010a00518045801460ab60051839980146057a08128025c028c009704190025c054c009705210025c10bc009705250025c0324009704330025c1784009701910025c062c00970a350025c28dc009709af0025c15640097055b0025c1efc009707f90025c19340ba1004380148010e061a004381d08010e101a0043845c8010e0a320043828a8010e0a9a004382848010e0a0a004382a38010e0a060043829b8010e0762004380518010e0832004380a98010e0a42004382178010e07de004382948010e0fba004382898010e0a2e004382d58010e0a8a004382928010e01920043851f8010e0866004382f08010e147a004380218012e066e004b84e58012e06d6004b80158012e007a004b808d8012e024a004b801f8012e1076004b83808012e0032004b82ad8012e1472004b822d8012e031e004b82e88012e00ee05bc8021c28f4008700a30021c1064008701530021c14840087042f0021c1494008700c90021c10cc008705e10021c149c0087001b0021c28e4008700430025c02ec009701850025c063c009707090025c17440097008b0025c156c0097002303fc4010e01460043820c8010e02a6004382908010e085e004382928010e0192004382198010e0a46004382488010e0bc20043851a8010e14660043851b8010e0086004b82e88012e08b6004b82af81712008700a30021c1064008704330021c1934008706610021c02140087008b0021c0b54008707330021c1c14008702bd0021c0b2c0d7d) (ReplayFast.packedGroup 3 0xa3f0099c272c026709c10099c26b4026701170099c0c8c0267001b0099c047c0267011d0099c01b4026702af0099c279c0267042f0099c149c026705230099c08e4026704330099c0b74026705e10099c19ac026701210099c0b440267089f0099c0584026708f30099c116c026703bd0099c066c0267055f0099c07cc026700230099c1394026702a5038640486005201218021804861382012181df804860a4a012180c1804860a420121806480486147e012181508048602420133815f804ce025601338277804ce0c5a013384d580eea024307e30090c14240243054d0090c1454024305190090c1494024305210090c03240243080d0090c149c0243081b0090c1fbc0243012d0090c26f40243))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67808f8019e13ce0067808e8019e055e006780368019e0266006782148019e08560067820e8019e00ce00698034804860e8a0121845380486113e012182ca804860e66012181de8048602420137816b804de057a0137808a804de077201378449804de0dca053c8099c1494026705210099c0324026700430099c20a40267051f0099c060c0267) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6780218019e10520067828f8019e0306006784e08019e135a006780648019e147e006782198019e0a46006782488019e0bc20067828e8019e022e006781918019e0036) (ReplayFast.packedGroup 0 0x6782908019e085e006784e58019e0a4a))))))
def a6 : List (Nat × Nat) := [(33,0x7101fe0f9079030015e09204881f408001f), (37,0x1d58e065d02aa07101f20f6079027412409104081f40f407101680a404201f), (40,0x25a10007c82e007803801900c005202400c8058028008), (44,0xfa07a03a01b00b803c01c00c8048014), (51,0x3ab1c0c3880f9079030015e09d049024410007d038810005201f), (66,0x75638187102000ff07b03c815e07d03d81c405a029), (102,0xeac7030e202000fe07a03881b00cc06401680a404201f), (131,0x7d03d01d00d805c01e00e0064030016809004201d), (135,0xeac7032aa071015008003f81f40e206601680a404201f), (137,0x1d58e061c404001fc0f407103380f805a029), (139,0x3ab1c0c3880c0054026012408003f81f40e204001680a404201f), (143,0x1c404001fc0f407103380f8052016)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c981608072605aa01c9815780726056e01c9827c80726039201d581d780756021201d5808280756075601d581d68075604be09aa80e4c149c0393049700e4c148c0393023900e4c14940393097f00e4c17d40393063100e4c09940393022f00e4c11e403930769036f4069e05ba01a782928069e030601a782908069e139601a784d68069e063a01a782188069e086601a782f08069e0cd601a783f08069e0a1201a782a68069e0a2a01a7828c8069e008601a784e08069e0fd601a782858069e0faa01a784068069e115e01a780148069e076201a782938069e092e01a782918069e047201a780648069e147e01a781508069e0c4a01a781638069e0ebe01a7822d8069e038601a780ce8069e0abe01a783a28069e0bda01a7846e8069e053201a782068069e075e01a7840d8069e0ea601a781298069e0ff601a7847b8069e048e01a780f98069e09ae01a782cb8069e075a01a781548069e00ea01a7808c8069e0c0201a782988069e0ee601a780f08069e056601a784de8069e0932082280c8c14a40323052500c8c20a40323051f00c8c060c0323067300c8c1484032300c900c8c10cc0323089f00c8c17440323013300c8c23740bcd01338292804ce00ee01338293804ce036a013380dd804ce0efe01338383804ce09d201338222804ce0526013383f7826f200cf09cb0033c149400cf00430033c20a400cf051f0033c060c00cf06630033c270400cf05210033c032400cf07dd0033c144c00cf00290033c28fc00cf02a10033c10cc00cf05e10033c10bc00cf00670099c2384026701390099c04cc03230a2700c8c14a40323054100c8c10ec0323043d00c8c115c032303ef00c8c0f0c0323033b00c8c20840323028d00c8c10640323098502ab404ce147e01338150804ce0cc601338033804ce11c20133809c804ce0432013384e5804ce0a4a01338021804ce10520133828f804ce0306013384e0804ce0a4201338064804ce053e01338014804ce101a01338291804ce0266019181de80646077e01918191806460fc60191809780646104a0191814680646003601918284806460776019184c1806460a9a019181dc806460a2a0191828c80646038e0191843280646034e019080e3c1784038f052100e3c05ac0b7d01a784148069e0a3e01a782198069e05ba01a782158069e083a01a7831c8069e0386086880c8c14840323042f00c8c14940323082900c8c147c0323018300c8c10cc032302dd00c8c17840323098700c8c06340323045b00c8c0524032300cf00c8c1dd40c71018d8081806361052018d828f8063610d2018d82e880636037a018d80e18063602ce018d8071806360f5e018d807e8063601a2081a8099c28fc026702a10099c198c026700670099c2384026701390099c0864026705250099c010c026708290099c147c026701830099c1484026700c90099c1f74026705130099c00a4026705e10099c04cc031b02cf00c6c055c031b066500c6c06340323001b00c8c16fc032302d100c8c05ac0323057b00c8c235c07c9018d84e58063612ba03368099c1064026706630099c019c026708e10099c0864026705210099c10bc026705250099c010c026708290099c147c026701830099c0324026707dd0099c144c026705170099c00a402670a3f0099c0a84026704330099c0b74026705e10099c04cc031b001b00c6c19ac031b013d00c6c062c031b013700c6c05f4031b006100c6c132c031b01b900584062e0a4e018b82918062e0472018b82928062e0a42018b80648062e0866018b816e8062e101a018b82f08062e058e018b822d8062e0f76018b83178062e0332018b80ce8062e0abe018b814c8062e04a6018b82cb8062e0df2018b81548062e052a0600809ec0b0c027b0913009d404de043201378021804de10520137828f804de00520137851f804de054201378292804de086601378291804de092201378406804de0a4e013782e8804de059a0137803b804de104e0137809b804f604aa013d8489804f6051a013d8161804f60d26013d839f804f605a2013d812b804f60b82013d84de804f6036a013d814981c1a026f05d1009bc04e4026f0829009bc147c026f07dd009bc144c026f0517009bc04ec026f03e5009bc059c026d0139810c804e60a4e01398291804e6047201398406804e60492013980f9804e60cae01398329804e60d3e0139834d804e6041601398109804e608ca04c0809bc0864026f0829009bc147c026f02dd009bc1494026f0521009bc21ac026f0139009bc0b54026f013701ef404ee025a013b8095820ea02730525009cc174402730077009cc20a40273051f009cc060c02730521009cc032402730433009cc0474027305c1009cc0f94027301b5009cc06ec02730249009cc075409d10137810c804de0a4e0137824b804de101a01378312804de03d201378127804de0d360137834c804de09b20137823b804de08ce048e8099c198c026700670099c2384026702190099c272c026705250099c010c026708290099c147c026701830099c1484026700c90099c0a7c026700290099c28fc026702a10099c10cc026702dd0099c2034026705230099c0cdc026708250099c2574026709130099c0a34026708750099c0b0c026709830099c0cd4026703310099c0484026708690099c04740267017d0099c01840267016b0099c034c0267014303be4048608320121822d804860f76012180a480486019e0774808ec20a4023b051f008ec060c023b05d1008ec21a4023b0077008ec059c023b00e303bf401a60bc200698290801a602fa00698030801a60b7e006982298167a00cf05210033c10bc00cf09cb0033c149400cf00430033c20a400cf051f0033c060c00cf09c10033c032400cf029f0033c28fc00cf04330033c019c00d305290034c10dc00d304570034c0f0c00d3033b0034c106400d300a30034c054c00d3001b0034c223400d307450034c070c00d3019d0034c068400d303e90034c1ff400d305b90034c1c2400d301f30034c0aa411f1) (ReplayFast.packedGroup 3 0x825009bc0a34026f013d009bc062c026f03af009bc0eb4026f0983009bc04dc0393086900e4c0eac0393017d00e4c05ac039300d300e4c18b40393081b00e4c04440ef101a7816e8069e0a4a01a780218069e105201a7828f8069e030601a782908069e139601a784d68069e063a01a782188069e086601a782f08069e0cd601a783f08069e0a1201a782a68069e0a2a01a7828c8069e147e01a7800d8069e076a01a782948069e138201a783f58069e0a1601a783ea8069e05fe01a780148069e076201a783318069e019201a781508069e11c201a780d380726113e01c980c88072602fa01c982e9807260b2a01c980e080726038601c981528072608aa01c98400807260c7201c98378807260de6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31d009bc006c026f0521009bc10c4026f03b5009bc14a4026f0043009bc2704026f07eb009bc142c026f07d5009bc00a4026f03b1009bc1494026f0829009bc147c026f0183009bc0324026f029f009bc1f74026f0513009bc145c026f02a1009bc10cc026f02dd009bc2034026f05e1009bc148c026f066b009bc069c026f0219009bc04e4026f) (ReplayFast.packedGroup 1 0x26f09ad009bc1f84026f0509009bc1534026f0515009bc1464026f0a3f009bc272c026f))))
def a7 : List (Nat × Nat) := [(51,0x1c0c3880f9079030015e09d049024410007d02000b805201f), (52,0x71015008003f81e80ce03e01800a4048016), (142,0xeac70307f02000fa06c03301900bc04f02680f807602d), (144,0x10007d03d01b00ca04d02480f005a029), (153,0x6b10e205fc1e40e1050027412407a03701b00d605401f00f005a024), (155,0x38187101f20f206002bc13a09204882000fa06c02000a004801f), (156,0x7101e20cf0578280124091), (157,0x1abc1c007f030017c0a801f), (158,0x6af07c83c81e20a004e824812207f030017c0a801f), (197,0x3880f207882c015e0a004e82000fa07a03601940bc038016809003e016), (198,0x7563819ac41fc0ce04001f40d806603201780a804f026812407c03b), (200,0x70335887101fc0f2070828013a09204001f40e407103601980c8054016809003e012), (227,0x1c404001fc0f406702780f8052016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb816e8036e0bc200db82918036e120a00db822e8036e024a00db82098036e0f7200db845d8036e0ed600db82cb8036e032e00db80d48036e033600db820e8036e083600db81de8036e0e3200db844f8036e048e00db80f98036e052600db82028036e10d600db83908036e0f6600db834e8036e0bf600db80268036e009e00db80568036e055e00db81488036e03b200db83b78036e0d6200db83778036e01b603b88090c010c024309c10090c1f8c024305090090c1534024305150090c1464024306630090c2384024305230090c28fc024302a10090c014c024303230090c00a4024303bf0090c0984024308eb0090c0c04024306730090c2034024307eb0090c142c024305510090c151c024305030090c14dc024305250090c00ac024303c30090c14a4024305210090c10bc024308290090c147c024301830090c03240243029f0090c10cc024302dd0090c178402430121009bc0ef4026f012f009bc1dac026f0745009bc06ec026f01c3009bc116c026f04e9009bc2004026f05d1009bc0aa4026f02c1009bc049c026f011b009bc01f4026f03bb009bc1fbc026f081b009bc0934026f0019009bc05fc026f04f9009bc228c026f07ff009bc1a9c026f005f009bc0a54026f04b1009bc12bc026f052f009bc077c0d9501218021804861382012183f1804860a12012182a6804860a2a0121828c80486147e0121802980486064601218292804860056012181e1804860a5201218180804860052012181df804860a42012182178048610520121828f80486030601218293804860a460121811c80486135a01218064804860fba01218289804860a2e01218150804860866012180f9804860242013781dd804de024e0137835d804de0386013780d1804de11ba01378274804de0b8201378265804de055201378168804de113e01378056804de0c020137815781632024301f30090c091c024305250090c00ac024305210090c10bc024308290090c147c024301830090c149c024305230090c08e4024309ad0090c0324024304330090c0b74024302970090c2034024305990090c0abc02430121009bc0b1c026f045b009bc1634026f04d7009bc165c026f02a5009bc0aa40bfd01218294804860a4a01218414804860a3e012180c1804860ce6012182908048601920121844f804860ba201218090804de03860137846e8179a024302610090c1494024301830090c1484024300c90090c10cc024305230090c20040243011b0090c206c024308810090c17b4024304750090c0704113100eb8331803ae008600eb8014803ae147e00eb816e803ae101a00eb80758048602ae012180a98048611c201218090804de13660137848a804de06ce0137802980cca024302a10090c0dac024303df0090c014c02430a47019b403ae008600eb8414803ae0a3e00eb8331803ae135a00eb8292803ae0a4200eb8064803ae0fba00eb8289803ae147e00eb8150803ae086600eb809b803ae11c200eb809c803ae024200eb807580726144e01c98294807260a8201c9844680726038608208090c28fc024302a10090c04e4024305250090c060c024300430090c1484024300c90090c00a4024302dd0090c20340243017d0090c0484039309b300e4c2454039301c900eac006c03ab005300eac071c06d101c9821980726062a01c9819a80726066601c9809381812024305210090c05f4024305250090c060c024300c90090c1f74024305130090c145c024304330090c0f940243036b0090c071c024306050090c2514024300190090c046c107500eb851f803ae054200eb8331803ae135a00eb8021803ae105200eb828f803ae026e00eb8470803ae027200eb810c803ae083200eb8290803ae085e00eb8292803ae030600eb84e0803ae0a4e00eb8291803ae047200eb814f803ae005200eb8219803ae05ba00eb8406803ae0bc200eb80e4803ae136600eb812a803ae122a00eb8146803ae130600eb807580486058e0121822d804860f7601218317804860336012182af804860af601218349804860cfe01218165804860c0601218152804860e1a012180118048606660121809080cc201d7051d0075c149401d708290075c147c01d701830075c148401d700c90075c10cc01d7080d0075c174401d702cd0075c01dc01d708270075c1a4c01d702d10075c18bc01d704bd0075c215c01d7064b0075c164c01d701b50075c070c01d7077f0075c00ac01d707070075c200401d700eb01b340726054201c9809c80726083201c9829080726085e01c9829280726105201c9828f80726030601c9806480726086601c9829180726092201c98406807260bc201c981f28072606d601c980978072600a601c9819b80726148e01c981ef80726024e01c9808e80726024201c9835d8072608b601c981eb807260abe01c981318072603b201c9814c81a3a026f0419009bc1484026f042f009bc1494026f0183009bc10cc026f05e1009bc028c026f0041009bc14a4026f0457009bc0dbc026f088d009bc041c026f003d02af4010601460041820c801060a4200418217801060a4a004180c18010601920041821980106101a004182f08010602260041806680106021e00418224801060ebe0041822d80106109a00418423801060abe004180208041a00cf06630033c010c00cf09c10033c26b400cf07eb0033c142c00cf00290033c203400cf0067009bc0ec4026f07d5009bc04dc0393015700e4c054c039303ad00e4c245411c1013784d6804de076a01378294804de0086013784e0804de0fd601378285804de0faa01378014804de076201378414804de0a3e01378331804de0a4a01378290804de01920137851f804de054201378219804de05ba0137809b80726085601c98210807260c7201c980e180726034e01c9847080726027201c9848980726075e01c98161821a2034f052500d3c10cc034f02dd00d3c18e4034f01c300d3c060c034f052100d3c0324034f089f00d3c174c034f086b00d3c1744034f004900d3c01dc0b2d) (ReplayFast.packedGroup 3 0x12182e98048600c2012180a080486023e012180d98048603860121848f80486120a0121814d80486103601218350804860e7201218148804860856070c806dc010c01b709c1006dc1f8c01b70509006dc153401b70515006dc146401b70663006dc238401b70301006dc19cc01b7080d006dc1fac01b7050b006dc154401b70547006dc140c01b70537006dc149401b70829006dc147c01b70183006dc148401b700c9006dc036c02430121009bc174c026f015d009bc070c026f091f009bc2004026f011b040d4036e0cc600db84708036e147e00db80298036e064600db82928036e005600db81e18036e0a5200db80148036e077e00db82908036e085e00db80c18036e019200db81508036e0866))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb828f8036e030600db83318036e138200db82908036e019200db80148036e147e00db81508036e05ba00db82918036e092200db82178036e01d600db81df8036e078600db81ab8036e0fc600db82948036e00a600db82848036e064600db82a68036e04c200db84d98036e0a2a00db84708036e0a3200db806d80486029e012184f380486113e) (ReplayFast.packedGroup 0 0x36e0a4a00db80218036e1052))))
def a8 : List (Nat × Nat) := [(32,0x75638187101800a804e024810007f03e81c40d804001680a404201f), (51,0xe061c407c83c81800af04e824812208003e810005c01f), (109,0xe061c407c83c81800af04e024812208003e810005201f), (211,0x756381871010007f03e81d00e206c03200b404201f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb80148036e039200db84b98036e147e00db81508036e027200db810c8036e0a4a00db80218036e105200db828f8036e030600db82908036e019200db814f8036e086600db816e8036e0bc200db82918036e085e00db820c8036e01b601f580fb807d6130601f584d9807d603ea01f98106807e60a5201f980fc8085e02fa021780308085e04260217800d8085e00a6021780588085e06d2021780dc8085e025e021780b58133a042703350109c04bc03a9020d81b78083600a6033a80fac095403eb02dd00fac010c03eb09b300fac148c03eb029f00fac28fc03eb02a100fac04e403eb098300fac106403eb052100fac10bc03eb080d00fac00a403eb01c900fac25cc03eb021900fac149c03eb023900fac0b1c03eb045b00fac18bc03eb061500fac1a5403eb02cb00fac209c03eb060300fac0a9403eb01f50106c014c041b03670106c0d94041b00010106c033c041b07890386407d60a4a01f580c1807d6101a01f5818a807d6066601f58427807d6066a01f58005807d6024e01f58097807d203f3051d00fcc203403f3097300fcc149403f3052100fcc032403f305d100fcc0b3403f3007700fcc209c03f3061500fcc0b4403f3062f00fcc12f403f3085700fcc07e4041b00530106c0da4041b03670106c04bc041b00e30106c1dfc099d01f9818a807e6066601f9819a807e6001601e280fbc106403ef052500fbc060c03ef067300fbc148403ef00c900fbc10cc03ef080d00fbc22e403ef030d00fbc0fbc03ef03e500fbc0dac03ef03df00fbc146403ef052900fbc04bc03ef000b00fbc049c03ef051500fbc153403ef050900fbc141403ef054700fbc140c03ef053700fbc078c03ef01f500fbc174403ef017d00fbc05ac03ef04cf00fbc06bc03ef01c300fbc1eac03ef042d038d407d60a4a01f58015807d6083201f58290807d6085e01f58293807d60a4601f5811c807d6019201f58219807d6101a01f582f0807d6058e01f5822d807d60c5e01f5838d807d600b201f580cc807d6033a01f58208807d60e0e01f58154807d600ea01f58300807d60bf601f5814a807d6002e06f880f1c01dc03c7016700f1c038c03c7078f03834072612e601c9810c80726059e01c980ab8072607be01c9812a807260d2a01c9834b8072604f2062e806dc272c01b70419006dc148401b7042f006dc203401b70973006dc28fc01b702a1006dc04e401b70525006dc010c01b70829006dc147c01b70183006dc032401b7029f006dc00a401b70433006dc178401b70523006dc036c0393091300e4c260c039302c300e4c04dc039301c900f1c14a403c7012100f1c05f403c7006100f1c075403c7001b00f1c02c403c701b900f1c02cc03c704cf00f1c05ac03c7045300f1c0f5403c70001038640756066a01d581988075602d601d5806980756028601d583be8133a0393052300e4c010c0393029f00e4c28fc039302a100e4c04e40393098300e4c272c0393052100e4c10bc0393052500e4c10cc039305e100e4c10ec0393043d00e4c115c0393033b00e4c0f6c0393098500e4c006c0393000100e4c01640393055500e4c1ccc039302c100e4c0af40ced0137812a804de0a4201378217804de043201378293804de0a460137811c804de0a4a01378219804de101a01378163804de08b601378317804de01d60137830a804de0af6013784de804de0d3201378165804de104e0137812b804de052201378301804de0cee01378152804de058201378386804de0336071a8090c1474024309130090c0b0c024302550090c0864024305230090c12440243080d0090c149c024305250090c1744024302cd0090c01dc024308270090c18540243073f0090c0b440243062f0090c095c024304bd0090c26f4024308570090c0a4c024304cf0090c06d40e0d00db820c8036e0a4200db82178036e054200db809c8036e0a4a00db80c18036e019200db83ee8036e0a2600db828b8036e086600db82f08036e07de00db81f28036e07be00db819b8036e0a5200db80978036e130e00db800d8036e01b601218090804de0ba2013780be804de00c2013780b5804de0162013780dc8133a024305270090c125c024304190090c14840243042f0090c0864024305230090c08e4024305250090c0324024304330090c2034024305e10090c0b1c0243045b0090c18bc024300eb0090c0484026f071b009bc0164026f0199009bc0674026f0299009bc094c026f06d7009bc1be4026f022f009bc0a540c010121816080486023201218476804860576083a8075c203401d705230075c077401d701e10075c136401d704c10075c082c11fd00db82928036e0a4200db80648036e00ee00db80b38036e01c600db83bf8036e0f2600db84c48036e09d200db8019820ea00cf05250033c010c00cf08290033c147c00cf01830033c198c00cf09c10033c26b400cf05210033c032400cf07eb0033c142c00cf00290033c28fc00cf02a10033c10cc00cf02dd0033c0a5c00cf080d0033c019c01b700db0075c0ec401d703b50075c0d3c01d707e10075c1f5401d705290075c00ac01d700530075c142401d7031d0075c153401d709b30075c145401d708e10075c146401d701530075c048401d701a70075c03ac026f042b009bc1174026f017d009bc174c026f01b5009bc070c026f0801009bc049c026f011b009bc00fc026f03ad009bc206c026f0701009bc0934026f012d009bc0064026f02af009bc1ffc026f029502cc404860052012181d88048604c20121829280486030601218293804860a460121811c804860a420121806480486147e012181508048608660121816e8048609220121840680486058e0121822d804860e8a012182cb80486075e012181548048603e60121826b80486112a012182ff80486044a01218106804860e9e0121831b804860d060121824681afa01d701530075c149401d701830075c148401d700c90075c10cc01d701a70075c174401d7045d0075c01dc01d704e90075c06ec01d701a30075c237411e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7e1007cc142401f3054d007cc145401f30519007cc04bc01f303b5007cc14a401f30219007cc149c01f30239007cc178401f309cb007cc0c7401f30431007cc006c01f301f7007cc174401f3017d007cc05ac01f300d3007cc133c01f301b9007cc06ec01f301bd007cc02c401f300f900fcc0a9403f3029500fcc011c03f306ab00fcc0aa409d101f78290807de086201f78292807de086601f78406807de0bc201f78293807de058e01f7822d807de084201f78067807de0c5e01f78075807de130e01f7830a807de137a01f78165807de093e01f783f7807de006601f7808c807de01c2056280fac04bc03eb007700fac059c03eb00e300fac1e5403eb079300fac03ec03eb004702744036e101a) (ReplayFast.packedGroup 2 0x1f30525007cc10cc01f30a3f007cc148401f300c9007cc010c01f30829007cc147c01f30183007cc0a8401f30139007cc203401f30029007cc072401f309ad007cc036c01f303af007cc25cc01f303ad007cc148c01f3029f007cc0ec401f30983007cc0eac01f30103007cc07d401f3))))
def a9 : List (Nat × Nat) := [(51,0x7030e203e41e40c0057824812208003e810005c01f), (109,0x1c0c38810007c83c81e20c0057824812207d02000b405201f), (117,0x1c407903c41c80af04e824812208d), (124,0x1c0c38810007c83c81e20c0057827412409103e810005a01f), (144,0xeac7030e204001f20f2078838415e0a004e824812207f03d01b00cc06401f00f005a024), (155,0x1c408003e41e40f107082bc14009d04902440fa07a0360194052024), (228,0x10007c83c81e20c0057828812207d036818008002d), (234,0x19c0c806002600fe07a03b019c0bc04001f00a404c018), (241,0x1fc0f406c035813c09a03c01d80b404800c), (250,0x19c07f03d01b00d6050027813407c03c01d80b404201f), (265,0x19c0c806002600fe07a03b019c08003e014809803e018)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41900dec261c037b08a900dec149c037b052300dec08e4037b00c900dec0b74037b010700dec1eec037b086b00dec0aa4037b00b900dec0664037b055f00dec0b44037b06f900dec28cc037b029500dec0abc0c0100e582f0803960a4a00e5821980396030600e5829080396085e00e5820c80396130e00e5845480396019200e5803b80396020e00e5817080396037a00e581578039603f200e5801980396023200e58072808360f0604e880fcc149c03f307cb00fcc1f2403f3099100fcc26f403f301b500fcc0a4c0e0d01bd820c806f60a4201bd8217806f60a4a01bd8064806f6086601bd8291806f6092201bd82f0806f6146a01bd831e806f6146e01bd84d780142020f05250083c060c020f05210083c0324020f04330083c041c037b003300dec1ebc037b01a302744041e0a4a010782908041e0192010782938041e0f96010783e48041e0bda010784de8041e036a0107814981c1a01f305e1007cc149401f30433007cc060c01f30521007cc10bc01f30419007cc261c01f308a9007cc20b401f3082b007cc032401f3080d007cc149c01f301c5007cc028c01f307f5007cc28d401f301ad007cc041c01f30417007cc02e401f30547007cc140c01f30537007cc28cc01f30a37007cc03e4037b056700de407de0a4e01f784bd807de04ca09aa80dec0b74037b052500dec060c037b052100dec10bc037b043300dec1784037b01c500dec19ac037b08a900dec0324037b01bd00fbc06c403ef01b300fbc070403ef06f900fbc270c03ef05ef0396406f6115201bd80e2806f60a4a01bd80c1806f60a4201bd8217806f6019201bd8291806f60e6a01bd82f6806f6015a01bd83e5806f60e0601bd80cd82562035b052500d6c060c035b052100d6c0324035b043300d6c16f4035b05bb00d6c00cc035b05ed03e54041e038a010780c18041e08660107803b8041e02b2010782dd81702004706110011c1464004705150011c1534004705090011c1f8c004707e10011c1064004705210011c10bc004707dd0011c144c004705170011c20ac004700290011c16ac004705450011c1494004700c90011c28fc004702a10011c10cc004705230011c1244004705e10011c149c0047051f0011c0fd4004700a30011c054c004700230083c0dc4020f002b0083c014c020f033d0083c0984020f010700d6c02ec035b018500d6c1c24035b008b00d6c1efc035b085b00d6c116c035b07f900d6c156c035b029100d6c0a640d1d010780a98041e01460107828f8041e0832010782908041e085e010783ee8041e0a260107828b8041e147e010782928041e0866010782918041e0922010782f08041e0b7a0107803b8041e01b60107822d8041e103a010783df8041e0116010780cd8041e0e02010780058041e007e010781f18041e0d7601078170825d201b70107006dc00f401b7003f006dc156c0e01002383088008e0a320023828a8008e0a9a002382848008e0fc6002381fa8008e02a6002383f08008e01460023828f8008e0832002382908008e085e002383ee8008e0a260023828b8008e147e002382928008e0866002382f08008e0a4e002384e58008e067a0023806d8008e0176002380c28008e0e12002380458008e0f7e0023842d8008e08b6002383fc8008e0046055a806dc28fc01b709cb006dc0cf401b7001b006dc1f7401b70513006dc145c01b7082d006dc184401b70519006dc145401b7054d006dc142401b70505006dc203401b703a5006dc151c01b70503006dc14dc01b707e3006dc0fd401b70153006dc1f8401b700a3006dc147c01b70419006dc148401b7042f006dc20ac01b70525006dc032401b702a1006dc10cc01b70523006dc124401b705e1006dc28d401b70a37006dc26bc01b700db00d6c03e4035b081d00d6c0184035b014100d6c28e4035b07bf00d6c1644035b059f00d6c0b84035b006f00d6c0b54035b02d700d6c1ccc035b02bd0360403e608b600f982ac81fe201b70611006dc146401b70515006dc153401b70509006dc1f8c01b703f5006dc028c01b70a3f006dc0a8401b70419006dc1f7401b70513006dc145c01b7082d006dc141401b7080d006dc0e9401b70547006dc140c01b70537006dc054c01b709cb006dc0cf401b70525006dc148401b700c9006dc28d401b709af006dc28dc01b7001b006dc149c01b70497006dc10bc01b70029006dc16ac01b70545006dc10cc01b702dd006dc148c01b70491006dc178401b702cd006dc01dc01b7064d006dc16f401b7008b006dc156c01b70051006dc0a7401b70033006dc1c1401b709c3006dc0b5401b7045d006dc099401b70751006dc1f2401b702cb006dc17ec01b706bf006dc0f8c01b704e1006dc25f401b70009006dc1e8401b70283006dc1b7401b7060f006dc12dc01b7048903664019e0086006784e08019e0fd6006782858019e00520067851f8019e05ba006784068019e0cc6006784148019e0a3e006780338036e05c200db80e28036e11c200db806d803e6077e00f982a8803e601f201ad84d9806b610aa01ad802980c8a01f30043007cc270401f300db007cc148c01f3029f007cc28fc01f302a1007cc04e401f30029007cc0efc01f30983007cc0ee401f30829007cc147c01f303bd007cc04bc01f30521007cc26b401f303a7007cc10bc01f303c3007cc14a401f3080d007cc25cc01f303bb007cc149401f30183007cc032401f309cb007cc0c8c01f3001b007cc000401f30167007cc219401f30137007c4059e0a42016782178059e0bc2016780be8059e00c2016780b58059e01a6016780a18059e0f3600b0809bc1074026d00f9828e803e604aa00f9810c803e60a4600f98248803e6101a00f98293803e60ba200f98166803e602ce00f98413803e60c2a00f9839f803e60c5e00f9815e803e609de00f9825e803e60ff600f9842b803e6053200f98267803e6035a0732806dc010c01b709ad006dc00a401b70a3f006dc0b7401b700db007cc0ec401f300f900dec0d3c037b09b300dec014c0639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21d011bc0a64046f040d011bc1d4c046f07fb011bc17ec046f0531011bc13bc046f005f011bc0784046f09bd011bc1b64046f0285011bc0b04046f06bd011bc1c6c046f02cb011bc066c0e19021d8292808760306021d8014808760b56021d82a2808760866021d82f08087600b2021d82ab808760232021d84c081f2a042f05e1010bc1494042f0433010bc060c042f0521010bc10bc042f0419010bc261c042f00c9010bc0834042f02af010bc07e4042f0033010bc0464042f04e9010bc068c0e35020d820c808360a42020d8217808360a4a020d8064808360866020d82f080836146a020d838480836135e055a80dec116c037b05e100dec1494037b043300dec060c037b052100dec10bc037b) (ReplayFast.packedGroup 2 0x37b05e100dec1494037b043300dec060c037b052100dec10bc037b041900dec261c037b0a3f00dec006c037b052700dec125c037b002900dec16ac037b054500dec0a84037b052300dec1244037b045b00dec06f4042f02e1010bc085c043b0075010ec28dc043b))))
def a10 : List (Nat × Nat) := [(17,0x1c083880fe07c83c81e00c005602a012409103f01f408001f), (51,0x38187101f20f206002bc12409103e810005c01f), (109,0x3e81e80e806c01e00e0064030016809004201d), (114,0x1c08d5e5540e203f81f20f207082bc14009d04902440fe07d03601ac09a02d014807c032016), (124,0x1c08d5e5d00e203f815009203f81f40e206c02680b805a02900f806402c010), (131,0x1c08d5e1c407f03c81c20a004e824810007f03e81b00a804d01680a804801f), (155,0xe204001f20f2078838415e0a004e824812207d03d01b00ca029), (179,0xe201fc0ce04f02480f8052016), (214,0xe046af0e203f810007f03e81b00a803001680a804801f), (222,0x1c08d5e5540e203f81f20f207802bc13a09204881fc0fa070036019409a04001680a403e019), (251,0x1c407c83c81c20cd0578274124091), (252,0x70235787101e40e105802bc14009d04902440fe07a03601680a803c01680a804801f), (262,0x15503880a004e82440fa07a03a01b006002d01500a403e019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380338008e0c22002382a28008e0a320023828a8008e0a9a002382848008e0a0a002383f08008e0fc600238011801c6027200718146801c612e6007180e4801c60a82007184c1801c60a7200718296801c600e2007584d9801d610aa007580298223a00e301030038c095400e3028d0038c0a8400e301390038c086400e304190038c148400e3042f0038c20b400e3082b0038c149400e300c90038c10cc00e3080d0038c178400e305270038c272c00e309130038c223c00e302c30038c006c00e300010038c009400e300cf0038c14ac00e3051f0038c060c00e301f50038c261c00e300e50038c105c00e300b90038c01d400e305470038c140c00e305370038c01c400ff007f0068c034401f307cb007cc046401f100d182908034602fe00d184c880346022200d1806881de201f300e1007cc1e140df90071820c801c60a4200718217801c60a4a00718064801c6086600718291801c60922007182f0801c6135e00718028801c60e0200718149801c600120071834d801c60c8e0071814a801c600e206f88072c149401cb01830072c148401cb00c90072c10cc01cb01f90072c00cc01cb01190072c038401cb078302744033e000200cf820c8033e0a4200cf82178033e0a4a00cf80648033e0b5600cf82f08033e01ca00cf80c28033e030e00cf83098033e00c200cf80a18033e0e1a00cf80378033e016600cf827b8033e111607ca8012c0004004b02c70012c116c004b00cf0012c0524004b05610012c1e34004b0025039840396000200e5848980396058600e5808180396051a00e5809c80396083200e5829080396085e00e5828d803960a4a00e58064803960b5600e58219803960bc200e5809b80396130e00e58040803960c2600e580308039601a600e580a1803960e1a00e580598039601fe00e582e680396111600e5807e8039601c207ca8040c040c010302550040c0a34010302190040c148c010304910040c2034010305250040c0b34010300770040c038c010308270040c18540103085f0040c1cfc010302d10040c095c010307950040c03f4010300d102a14008e0086002384e08008e00ce002383088008e0a320023828a8008e0a9a002382848008e0fc6002384d68008e0fc20023820c8008e0a42002382178008e0a0a002380148008e0fba002382898008e0a2e002382d58008e0a8a002382928008e01920023851f8008e08660023816e8008e0a46002382488008e101a002382f08008e0046008180c18020601ca0081842a8020600560081802980206111e0081807c8020602a6008180a68020602aa008184b68020611c2008183098020612ea008180be8020600c20081817080206117600818454802060996008180d9802060372008180dd80206016200818274802060536008180408085e0e9e021783d180f6201f30029007cc1f7401f30513007cc145c01f305ab007cc151401f3080d007cc184401f30519007cc145401f3054d007cc142401f30505007cc28fc01f30053007cc223c01f30261007cc149401f3002b007cc26b401f30043007cc270401f30023007cc060c01f307e3007cc1f8401f30419007cc148401f3042f007cc032401f302a1007cc10cc01f302dd007cc148c01f30491007cc178401f300f9010bc2384042f015d010bc0aa4042f0077010bc07cc042f08bb010bc22a4042f0217010ec184c043b006100d64085e0a4a021780c18085e0a4e021782918085e0472021781508085e08660217816e8085e0bc2021782908085e08b6021783dd8085e01b6021784358085e0abe021781578085e05a20217814c8085e0d5202178112818da03e7026100f9c148c03e7049100f9c148403e702e100f9c268403e7048500f9c121c03e7063700f9c089c0d8101ad8290806b602fa01ad8292806b6030601ad8064806b6086601ad816e806b60bc201ad845d806b6115201ad8265806b6037201ad80e1806b6111601ad8400806b6023607ca80aec203402bb052500aec13a402bb05bd00aec030c02bb02af00aec1c1c02bb029300aec002c02bb099b00aec09340a7100f98292803e6030600f9820c803e60a4200f98217803e60a2e00f98415803e6019200f98150803e6086600f9816e803e60bc200f980e2803e6014600f9845d803e6035a00f9806d803e6082e00f9803b803e608b600f980de803e601f2015d82b58057602ba01f380a0807ce0ba601f380e081bc2037b000b00dec049c037b070100dec06740d7500f98291803e611d600f98308803e60a2e00f98406803e60a7200f98126803e601f201bd8148806f60d1e01bd8239806f609b201bd8260806f603be069c807cc149401f30419007cc071401f302dd007cc178401f30433007cc060c01f30521007cc10bc01f308bb007cc028c01f301ad007cc01dc01f300c9007cc28d401f3082d007cc20ac01f300f900dec06cc037b01b500dec191c037b00070380403e605ba00f982f0803e60a4a00f98219803e6083200f980c1803e60a4200f98217803e6038a00f9845d803e6115200f98051803e6005600f98064803e60a4600f983b5803e60e6a00f982f6803e60d8e00f98056803e60f9600f983d4803e6023607808072c00a401cb07dd0072c144c01cb05170072c16ac01cb00670072c151401cb06110072c010c01cb09c10072c07dc01cb096d0072c1f7401cb05130072c019c01cb06110072c00a401cb05170072c16ac01cb05450072c07dc01cb05390072c28fc01cb080d0072c146401cb05150072c153401cb05090072c141401cb09cb0072c223c01cb001b0072c149401cb09ad0072c010c01cb09c10072c008c01cb01830072c1f8c01cb07e10072c106401cb05210072c10bc01cb00c90072c0a8401cb04330072c0a5c01cb05e10072c261c01cb08a90072c03e401cb08e10072c228401cb00e500dec06f403e7061300f9c05f403e7006100f9c02c403e701b900f9c02cc03e704cf00f9c05ac03e7045300f9c0f9c03e7070d00f9c1c2c03e7024700f9c07cc042f0291010bc0abc0d3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x718290801c6086200718293801c6092e007181e7801c60052007181e6801c60086007181e9801c6038a00718292801c60306007183ed801c60a9a0071828a801c60a3200718308801c607a200718294801c60fd6007182a9801c6101a00718456801c6019200718150801c608660071816e801c60a4600718248801c6054e0071808f801c6022e007183f1801c603ce007184de801c6057600718142801c604ae00718033801c6079200718038801d6054600758215801d6083a00758453801d612420075844f801d60ba2007580e1801d610d600758166801d611ba00758024801d60b2e00758154801d600fa0075833e801d6146e00758340801d609ee0075837280f1a00e305210038c10c400e301c50038c149400e301830038c184400e300c90038c10cc00e302dd0038c178400e305230038c19ac00e3081b0038c04ac00e300330038c256400e3062d0038c046400e301c30038c066c00e307730038c227c00e307350038c039c00e301470038c02b400e30a3703864019e0a4e006780f38019e137a0067824b8019e0086006784068019e0c4a006782928019e0a46006781268019e0ea2006781348019e11ee006781168019e045e006781008019e09f2006782448019e08ee006782558019e0cfa006782608019e113605848021c0b7c13510023814f8008e0fba002382898008e0a2e002382d58008e00520023851f8008e05420023816e8008e101a002382918008e135a002380218008e1382) (ReplayFast.packedGroup 0 0x1c6147e00718011801c6139600718195801c60036))))
def a11 : List (Nat × Nat) := [(17,0x7101f20f206002bc12409103e810005c01f), (18,0x7d03601940a004d02480f00700320148090042019), (33,0x3880ff07c83c81c2092), (51,0x1c407e03e41e40f007083341800ad0500274124091), (56,0x3880f907903c018009d04902440fa06c02000b805201f), (64,0x36d1abc3880f907903c41c20ce057827412207a03601ac0bc054027813409202d), (174,0xd606870e2038415e0a004c824812207a03600f807802d015009003a01a), (214,0x702357871010007f03e81b00ce038013009003e01d), (222,0x10007d03d01b009a03c01800b404801d), (249,0x1c407c83c81c20aa0500264122081)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd0026c0104009b02550026c0a34009b00430026c0f4c009b07db0026c1534009b05150026c1464009b06110026c0f44009b05290026c1fac009b05530026c0a7c009b0a3f0026c0a84009b02dd0026c149c009b05230026c272c009b097b0026c0cac009b03c90026c21d4009b03cb0026c260c009b03c70026c01c4009b01570026401c61396007183f1801c6141e0071810f801c603ce0071834d801c60d32007182f4801c608d20071822f81b4a009b01030026c006c009b02550026c0a34009b05250026c060c009b05210026c0324009b04330026c0b74009b02ab0026c07d4009b00450026c1f84009b027d0026c0884009b07bd0026c1a4c009b06970026c139c0da900458081801160a4200458218801160a4a00458219801160bc2004580b38011608320045801281742008305250020c008c008300290020c0f34008300430020c0f4c008301830020c1f6c0083054d0020c1454008305190020c1844008307eb0020c154c008305050020c0f44008305290020c1484008300c90020c28fc008302a10020c10cc008302dd0020c2034008305270020c0f3c008301c50020c0104008b01530022c053c008b09f90022c279c008b01510022c1f8c008b089f0022c05f4008b011f0022c174c008b091f0022c1f94008b04950022c0114009b001b0026c06cc009b01c30026c2414009b081b0026c07ac009b00670026c164c009b08550026c0aa4009b011b04a6401060046004181e7801060052004181e6801060086004181e980106038a00418292801060306004183ed801060a9a0041828a801060a3200418308801060fd6004182a9801060a0a004181e8801060a520041840680106115a004182908010601920041851f801060542004182198010605ba00418293801060a46004180388010610aa004180158010600a6004181958010604c2004184758010600fe00418020801360fc6004d824a801360c1a004d8067801360546004d821580136083a004d820d801360e8a004d831c801360b2e004d844f801360796004d80e1801360352004d81548013610d6004d82e9801360e42004d82f580136009a00e58027803960ba200e5805680396055e00e5803e803960de200e582fd80396059600e580a58039600d600e583b780396078e00e581588039603b206268067c1484019f02610067c01fc019f042f0067c0714019f05250067c060c019f05190067c1844019f00c90067c10cc019f02dd0067c148c019f04910067c1784019f08bb0067c0344019f00e50067c227c019f05c10067c070c019f08010067c049c019f07e50067c0934019d00e5829080396085e00e5829280396030600e58219803960bc200e58291803960ebe00e5822d80396028e00e580e180396033600e582af803960e6a00e5814c80396015a00e58347803960522070c8067c0b74019f05e10067c1494019f04330067c0714019f01830067c1484019f007f0067c10bc019f08bb0067c0344019f080d0067c148c019f08eb0067c1834019f06110067c1474019f089f0067c1704019f00cf0072c06cc01cb05d10072c0b2401cb09270072c1614143d00d18096803460256081a8067c112c019f080d0067c148c019f08eb0067c1834019f05270067c1254019f05250067c00ac019f01c50067c060c019f06110067c1484019f00c90067c10cc019f02970067c1244019f05c10067c06c4019f01bb0067c0704019f01c30067c13a4019f08010067c0aa4019f011b0067c1d74019f081b0067c14f4019f00190067c0a0c019f06f90067c221c019f02950067c0abc0b31007f8291801fe11d6007f8248801fe101a007f8312801fe0a4e007f8290801fe0fc2007f80eb801fe0d1e007f8350801fe0e86007f8242801fe08ea007f8239801fe0446007f80fd801fe04ee007f813d801fe0982007f8252801fe096e007f810a801fe040e007f8145808d2008301c50020c0a9c008100718011801c6079e00718014801c6079a00718021801c607a6007180e2801c60fb6007182a6801c60a2a0071828c801c60c22007181e8801c60a52007183f5801c60aa60071851f801c600e2007f8515801fe00fe00cf82158033e084201a6803fc008c00ff02dd003fc28fc00ff02a1003fc00a400ff03cd003fc1fac00ff0553003fc01c400ff07e1003fc01d400ff03c9003fc28ac00ff09cb003fc0cac00ff001b003fc148400ff0431003fc0f3c00ff0043003fc0f4c00ff01c5003fc149400ff0183003fc1f6c00ff054d003fc145400ff0519003fc203400ff08ad003fc032400ff029f003fc10cc00ff05e1003fc149c00ff066b003fc01fc019f075f0067c116c019f01990067c070c019f019d0067c1d14019f055f0067c17b4019f08df0067c0f2c019f02990067c1034019f081b0067c091c019f07530067c094c019f01190067c1be4019f07730067c0a54019f04090067c14c4019f047f0067c074c019f01e10067c1b9c0da1007f816e801fe0a4a007f8011801fe0052007f81e6801fe0086007f81e9801fe0306007f8290801fe1396007f8195801fe0862007f8219801fe0bc2007f81e7801fe038a007f8335801fe147e007f8150801fe0fd6007f82a9801fe00e2007f83f0801fe00ea007f81e4801fe1456007f800d801fe0fb6007f82a6801fe0a2a007f828c801fe0c22007f8331801fe07a2007f8294801fe0606007f8064801fe0a46007f8248801fe101a007f8293801fe113e007f80c8801fe02fa007f82e9801fe0b2a007f80e0801fe0386007f8152801fe08aa007f849f801fe0f5e007f8378801fe0de6007f8160801fe0fde007f8157801fe020a007f8086801fe11da007f8467801fe0796007f81e3801fe03c2007f813f801fe03b6007f82f18189a00eb0527003ac125c00eb09cb003ac010c00eb0523003ac124400eb080d003ac189400eb0525003ac07a400eb0939003ac093400eb0751003ac09a400eb08f7003ac0a1400eb0581003ac08b400eb0201003ac13e400eb0477003ac1d2c00eb04c1003ac08240451) (ReplayFast.packedGroup 3 0x4180ab8010608320041828c80106130e00418308801060cc6004180208013611c2004d84ad801360272004d814680136026e004d84c1801360242004d81c58013602fa004d80308013602d6004d80a18013601a6004d8000801360f2e070c8020c1844008304190020c055c008305250020c060c008305210020c032c008300430020c10cc008305270020c0714008308c10020c028c008301130020c04640083081b0020c1fbc0083017f0020c26f4008302930020c211c008301590020c04cc0c95002383f58008e00520023851f8008e05ba002384068008e0046004181e6801060aa6004182828010600860041802080136009a00c984d98032610aa00c9802980caa009b00290026c008c009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4182928010608660041816e80106052e00418406801060bc200418291801060a42004184e58010612c2004184ec80106062e004181ca801061092004181c2801060722004182828010608620041829480106135a004180fb801060086004182848010606fa004181c6801061382004181cb801060a9a004181c0801060196004180c1801060a2a) (ReplayFast.packedGroup 0 0x418011801060fd6004182858010600520041851f801060542))))
def a12 : List (Nat × Nat) := [(17,0x3880f9079030012409103e810005c01f), (32,0x3880f9079030013a09204881f408002e), (34,0x3ab1c0c38807f03e81b00d404f026812407c02d0148084032016), (56,0x17e03880f907903c41a00ce06402b814009e04e824812202c), (58,0x1c407e03e41e40f007083341800a90500274124091), (63,0xbf01c407c83c81b00a004c8248122028), (103,0x1d58d125f80e203e41e40e1056828013209204881fc0fa071036009003e01d), (104,0x6b103f817c0a801f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe58293803960a4600e5811c80396135a00e5802080396004600e5801480396147e00e5815080396086600e5816e80396052e00e58406803960bc200e5833180396011600e5847080396068e00e584b38039606de00e58426803960dd200e5805180396038a00e580f7803960a2a00e5829480396140600e5809480396146600e58335803960a3200e580728039e0fca00e784528039e12aa00e781b48039e093600e781028188a01cb01c50072c028c01cb04190072c148401cb042f0072c149401cb00cb0072c0b7401cb05230072c0ad401cb00c90072c1c5c01cb07e70072c058401cb09530072c23140ccd00a98020802a6004600a9851f802a6101a00a98293802a60a4600a98138802a6011600a98308802a60a3200a9828a802a60a9a00a98284802a60a0a00a9840b802a610f6088e8045c1064011705210045c10bc011705250045c060c011700cb0045c10cc011705e10045c198c011708e10045c028c011701c50045c036c011704570045c116c011705290045c28c4011701130045c00e4011705d10045c01dc0b79008780428021e0086008784e08021e0a4e008782918021e0472008784d68021e0082008780118021e0fba008782898021e0a2e008782d58021e0a4a008782198021e0bc2008782908021e0a3e008781cb8021e07ea008781db8021e138a008781fb8021e06e2008782958021e03de008780518021e085e0087820c8021e010e008b805d8022e030a008b83848022e011600a982ad802a60f7e00a9822d8184a010f00430043c0c44010f03a50043c2034010f051f0043c20a4010f06110043c1464010f05150043c1534010f05090043c1414010f05470043c140c010f05370043c149c010f05230043c21ec010f033d0043c0edc010f04190043c1484010f042f0043c0fd4010f00a30043c2714010f07dd0043c144c010f05250043c10cc010f04910043c1784010f00a90043c14e4010f000b0043c049c010f01bd0043c1c04010f02e10043c021c01cb07190072c0a7401cb002d0072c1b8401cb0a370072c0a6c00a100a98292802a6086600a983ee802a60a2600a9828b802a60b5600a98021802a607ea00a981db802a607ee00a9828f802a60a5600a9851f802a60a4200a98217802a6083200a982f0802a6014600a9806d802a608b600a98073802a6101a00a98293802a60a4600a9843d802a6067a00a98414802a60c2200a98014802a6054200a9816e802a612e200a98170802a604ca00a98064802a60a8200a98442802a60d7600a9801f802a601ca00a98380802a60be600a98054803e602ee00f98045803e6021200f983d4803e607ba00f98148826d201cf04190073c028c01cf05250073c148401cf019b0073c067401cf07bf0073c19340c2500e5829280396086600e5829080396085e00e5820c803960bc200e580518039601b600e5822e8039608b600e582d580396023600e5801c803960f9600e582de80396002a00e5803b80396147206128064c09340193026f0064c1fc4019304f90064c07fc11d1008584d680216008200858011802160fba00858289802160a2e008582d58021600520085851f80216054200858406802160a420085845c8021607de008582a2802160762008581b58021607220085828c802160a520085821780216138e008580f7802160a2a0085819b802160a9a00858205802160a12008580428032613be00c9810c80326027200c984c98032607e200c982a0803260fc600c9820c80326016e00c98064803960a7200e5800580396024e00e584b6803960a4a00e580c1803960a4200e58065803960a4e00e5829180396047200e58219803960bc200e584c38039603c600e5802c80396116a00e5822d803960ba200e580be8039602d600e5826780396036a00e580e1803960e0200e584e481c1a0193024f0064c1a6c019301df0064c0794098100b78293802de0a4600b7811c802de0a4a00b78105802de03fa00b78355802de045e06888042c00a4010b030d0042c0e84010b080d0042c22e4010b05190042c1454010b054d0042c1424010b05050042c151c010b05030042c14dc010b09c70042c0cdc010b01ef0042c1f74010b05130042c145c010b05ab0042c1514010b06630042c0fbc010b05290042c26b4010b03b10042c28fc010b05250042c1484010b0a450042c2384010b07e30042c0214016f03f1005bc032c016f0183005bc07140099008581d8802160832008580a980216014600858186802160742008584068021611720085828c802160a2a008582a6802160a1200858282802160a8e00858281802160a6e00858205802160a42008582178021607de00858294802160fba00858289802160a2e008582d5802160a8a00858293802160a460085811c802160a4a00858219802160bc20085814080216016e0085805d80216010a00c983848032605c200c982ad80326031e0a3c805bc148c016f0281005bc0ec4016f0419005bc054c016f00a3005bc0c34016f03a1005bc2034016f08b9005bc1464016f0515005bc1534016f0509005bc1414016f0547005bc140c016f0537005bc1484016f042f005bc0fbc016f0529005bc1f74016f0513005bc145c016f05ab005bc1514016f02a1005bc1494016f0433005bc1244016f05e1005bc149c016f00db005bc0b54016f045d005bc01bc016f02e1005bc28f4016f004d005bc046c016f003f005bc02a4016f00b70064c20ec0193059b0064c0aec019302cb0064c052c019306bf0064c0f5c0193025d0064c1294019304ed0064c08140d0d006f820c801be0146006f8205801be085e006f8360801be0dc6006f8361801be057a006f81eb801be0596006f8000801be0e0a006f8402801be00de00c9800180326000e00c9839980326002605fa8026c1494009b04330026c1484009b042f0026c054c009b04190026c1784009b00a30026c036c009b045d0026c116c009b05ab0026c1514009b0a3d0026c046c009b00390026c20ec009b05bd0026c0054009b00770026c28e40ba1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2dd0073c093401cf09710073c032401cf02e10073c099401cf05410073c251401cf08110073c039c01f308e1007cc03e401fb02af007ec02dc01fb098f007ec1a6c01fb04bf007ec099c01fb0833007ec077c098d00f98292803e6030600f98290803e6019600f98219803e60bc200f9806d803e608b600f98428803e60df600f980da803e6038600f98380803e6007e08008073c106401cf05210073c10bc01cf05250073c032c01cf00a30073c058401cf06fb0073c06cc01cf01b50073c06ec01cf01c10073c270c01cf07630073c193401cf07010073c190401cf073b0073c001c0b1d00e5804280396010e00e5805480396083200e5829080396085e00e5829280396030600e58065803960086) (ReplayFast.packedGroup 2 0x28e083200a38051803e6038a01bc8073c07bc01cf07dd0073c144c01cf05170073c20b401cf082b0073c184401cf04190073c148401cf042f0073c149401cf01830073c010c01cf05270073c148c01cf02390073c16ac01cf00290073c28fc01cf02a10073c10cc01cf))))
def a13 : List (Nat × Nat) := [(38,0x75635795503880e005402000fa07a038818007c02d014808403a019), (55,0xaa810007c83d81e80e006002e00fa071030010007803701680a403a019), (66,0x7101f20f2070030015e09204881f408002e), (67,0x3880f907903c01800af04902440fc07d036010005c02d), (69,0x7030e203c81e00c003f81f40d804001680a404201d), (81,0xfe07d03d01c40d804d01e00b405201d), (84,0xe203e41e40f0070830012409103f81f40d804001700b4052018), (91,0x7101600af050027c11c087), (100,0x1fc0fc07903c01c20cf066830017c0b7050027c124091), (114,0x1c0c3880f907903c01800af04902440fa06c02000b805a029), (115,0x38107101f20f2078038419a0c0057827c12409103f81f40d804001680a403a019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5530041c1414010707c50041c10c4010703cf0041c054c010704330041c1784010701c50041c19ac01070a3f0041c1f6c0107054d0041c1454010705190041c1844010700410041c0d7c0107008b0041c1f84010700cb0041c08ec010702a10041c0934010709710041c0324010702650041c0f2c010701610041c2274010701b50041c070c010708010041c0b040107003f0041c13e4010707010041c187c010702af0041c220c0107061b03a0401160082004580118011600520045851f801160542004582928011608660045816e80116101a004582f0801160a460045829080116135a00458042801160086004584e08011601060045809c80116051a0045848a801161366004584d3801161306004581ca80116102e004581a38011606fa004581cb8011607020045818b80116071a004581c780116071600458294801160a0a0045821780116083200458065801160306004580e48011608160045800580116024e004580f18011602060045800080116004a0045828e801160a120045802c801160a9a0045816a801160a2a0045828c801160c220045842b80116008a008782e88021e0156008780b58021e0286008780698021e0f2e070c8041c0214010700430041c2704010709ad0041c0104010700230041c1fac0107050b0041c28fc010702dd0041c2034010705250041c1484010700830043c0e74010f03c30043c0c04010f03c50043c0e04010f07e30043c1544010f03c10043c1f54010f03570043c265c010f05290043c032c010f01830043c1424010f05470043c0714010f042f0043c1534010f05030043c1454010f05370043c1464010f06110043c021c0153014f0054c279c0153089f0054c0184015301410054c047c015305d30054c247c0153001f0054c06cc015301c30054c1c34015307b90054c10ac01530739040d4021e0a32008783088021e038a008780f78021e0a4e008782918021e04720087851f8021e05420087816e8021e0922008784068021e0c4a008782928021e0a4200878043802a6054600a98215802a6083a00a9844f802a610d600a98161802a60d1600a98343802a603fe00a980fe802a6045600a98102802a609a600a98252802a608f600a9825f8123a010f05190043c1844010f040b0043c1484010f042f0043c0714010f01ef0043c1494010f01830043c032c010f00430043c149c010f05230043c08e4010f00290043c28fc010f02a10043c10cc010f02dd0043c1784010f066b0043c021c015307e50054c049c015300590054c1aec0153045b0054c070c0153019b0054c068c0153089f0054c174c015305010054c2274015307210054c1744015302c30054c21fc015300ad0054c1a2c015306870054c1f3c015302250054c08bc01530a370054c1aac015302af03814021e0a32008783088021e038a008780f78021e0a4a008780c18021e0a42008780658021e0086008782938021e0a460087811c8021e00520087851f8021e0542008782198021e05ba008782488021e12e2008780648021e04ca008783f38021e02c20087844e8021e0376008780e08021e0386008783af8021e10020087808d8021e00720087840d8021e09d20087848f8021e1186008781548021e0ba2008781528021e0d56008781668021e0bfe008781578021e09c6008781418221a010700850041c010c010705270041c148c010702390041c26b4010700410041c008c010707dd0041c144c010705170041c16ac010700290041c28fc010702a10041c1494010704330041c0b740107080d0041c1784010705210041c021c010701530041c0534010701550041c055c010708e10041c0e4c010703f50041c0ecc0107036d0041c184c010703e10041c198c0107087b0041c07bc010700cb0041c060c0107042f0041c10640107017d0041c0184010709710041c0324010706110041c0ce4010702e10041c15040107040b0041c071c010704ff0041c0a6c0107001f0041c06bc010701b30041c155c010706890041c1ea4010701930041c0a7401070083038c4021e010a008780218021e0a4e008782918021e0472008784d68021e0082008780118021e147e008781508021e0a4a008782198021e05ba008784068021e0a4200878043802a6019600a980c1802a6015200e581da803960fc200e581be80396076600e581a7803960a5200e582848039610f600e580f780396038a00e582a680396063a00e5828a803960a3200e583088039601ca00e782158039e084200e7831c8039e113e00e780e18039e10d600e782e98039e058600e782e88039e0d0e00e7803b8039e053a05968072c1f8401cb05090072c153401cb05150072c146401cb040b0072c0ecc01cb01c50072c07bc01cb05250072c060c01cb05270072c148c01cb02390072c0a8401cb04330072c0b7401cb00e50073c0ebc01cf026f0073c091c01cf00c90073c13e401cf07e50073c0b0401cf000b0073c03e40d7500e5816e803960a4a00e580c1803960a4200e5821880396086600e582f080396038a00e5833580396019600e58293803960a4600e5811c8039602c200e5844e80396036a00e580e180396100200e5808d80396007e00e5840d803960e0200e5838380396118600e5815780396055200e5815281aaa015305250054c021c015301830054c1484015300cb0054c0214015305270054c148c015302390054c0104015300230054c1f74015305130054c145c015305ab0054c10cc015302dd0054c2034015305e10054c10bc015304190054c02a401cb00e50073c184401cf05190073c145401cf054d0073c259c01cf05090073c102c01cf05050073c205c01cf00e7007fc14e401ff000b007fc049c01ff0987007fc016401ff045b007fc028c01ff08e1007fc03e401ff0801007fc0b8401ff00fd007fc150401ff091b007fc078c01ff0851007fc184c01ff017d007fc133c01ff01af007fc06d401ff0719007fc02e40e0d00fd81238263201f30527007cc149401f30197007cc067401f30719007cc02e40e0d) (ReplayFast.packedGroup 3 0x19d003bc21ac00ef05d3003bc0b0c00ef05d1003bc01dc010b05970042c0a74010b00370042c1a1c010b04c50042c1a94010b061b0042c0894010b02af0042c074c0d09008380228020e079e008380a98020e0052008381e68020e0086008381e98020e038a008380208020e06be008381cf8020e101a008382938020e0a46008380118020e070a0083843d8020e0fd6008382a98020e0a0a008383e28020e0816008382928020e0306008382198020e0106008581e4802160016008580938021601f206ba8041c0b74010705250041c0114010700290041c0f34010700430041c0f4c010701830041c14840107039f0041c2034010705270041c148c010700230041c0e140107087b0041c1fac0107))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x611003bc149400ef0183003bc148400ef00cb003bc148c00ef0527003bc008c00ef0385003bc08ec00ef03d1003bc14a400ef0041003bc0d7c00ef07eb003bc154c00ef0a3f003bc0a8400ef0433003bc0b7400ef0491003bc203400ef0153003bc022c00ef07e1003bc020c00ef02a3003bc10ac00ef0421003bc18e400ef089f003bc070c00ef) (ReplayFast.packedGroup 1 0x3bc011400ef0029003bc0f3400ef0043003bc0f4c00ef03cf003bc071400ef07db003bc153400ef0515003bc146400ef))))
def a14 : List (Nat × Nat) := [(34,0x3880f9079030015e09204881f408002e), (59,0x7101f20f2078030012409103e810005c02d), (124,0x38817d036017007802d012007402800c), (126,0x2000fc070833c1980be05d827c138091)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2dd000fc148c003f0491000fc2034003f0527000fc1494003f0521000fc008c003f0041000fc0114003f07db000fc0f34003f03d1000fc0e7c003f0553000fc0e14003f035f000fc1534003f0043000fc14a4003f0505000fc21ec003f023b000fc1454003f03d3000fc1f14003f0519000fc032c003f040b000fc1844003f001f0010c26dc0043028d0010c2174004303a90010c25c4004300fd0010c0f1c004303c90010c0f2c004301030010c0004004300850010c21940043017d0010c01840043016b0010c059c004301430010c034c004300210043c1e740e4d00858000802160542008584778021605820085812a80216051a008582908021608620085829280216030600858291802160a4e0085811d8021600860085821980216092200858406802160c4a0085803b802160546008582158021608320085838d802160fc6008580ca80216043e008584bb8021613320085836a80216104e008581418021609720085839f8021604520085815e8021605360732803bc000400ef0103003bc0b0400ef028d003bc148400ef0431003bc149400ef0183003bc147400ef0523003bc149c00ef023b003bc0a8400ef0433003bc124400ef080d003bc178400ef0025003bc016400ef02d5003bc215c00ef006d003bc174400ef02cd003bc209c00ef0691003bc1b0c00ef04ef003bc09d400ef0227003bc08140989006d8030801b602d6006d80a1801b601a6006d83cb81c3200bf0521002fc10c400bf0525002fc060c00bf00cb002fc10cc00bf0523002fc124400bf0801002fc181400bf0195002fc070c00bf00af002fc05fc00bf04f7002fc259400bf02bf040d4007e008a001f83ed8007e0a9a001f828a8007e0a32001f83088007e0a4a001f80148007e079a001f80218007e07a6001f80c18007e0a42001f80658007e073e001f84068007e0a4e001f82918007e0046001f81c28007e10f6001f83f58007e0aa6001f82828007e0f8a001f81e88007e0a52001f851f8007e079e001f80e28007e00ee001f83f18007e00be001f81678007e13f2001f84f38007e02a2001f81648007e023e001f81e48007e003e006d80f5801b611a6006d81578287a00bf07eb002fc011400bf0553002fc01dc00bf07e3002fc00a400bf03cd002fc010c00bf03d3002fc0f3c00bf01c5002fc1f6c00bf054d002fc145400bf0519002fc184400bf0525002fc060c00bf0521002fc032c00bf03d1002fc14a400bf051d002fc008c00bf0385002fc28fc00bf02a1002fc10cc00bf02dd002fc148c00bf0491002fc203400bf005f0036c10ac00db06390036c070c00db01a90036c174c00db006d0042c1f84010b09b90042c086c010b09e50042c22ac010b02b70042c0944010b02470042c14f4010b03c70042c0f2c010b01450042c05840de5006d8022801b60052006d81e6801b60086006d81e9801b6079e006d80e2801b60a4a006d8219801b605ba006d802f801b60856006d831c801b60352006d80e1801b60546006d8293801b60fd6006d82a9801b600ee006d83f1801b6092a006d83ed801b60a9a006d828a801b60a32006d8308801b60a42006d8065801b60a46006d8011801b6070a006d811d801b607a2006d8294801b60082006d851f801b60542006d8248801b60c4a006d8153801b6083a006d844f801b610d6006d831f801b60586006d816b801b60106006d81e4801b6010a006d81e5801b6020a006d8452801b600da06f28042c091c010b01f10042c13e4010b06870042c12b4010b06af0042c12fc010b04a702474020e0a46008382938020e0476008380218020e0922008383128020e049a008384b88020e09f2008381328020e11d2008380ff8020e04520083836d801f609760834802fc149c00bf07eb002fc011400bf0553002fc01dc00bf07e3002fc125400bf0029002fc0f3400bf0043002fc0f4c00bf03cf002fc071400bf0521002fc0e7c00bf080d002fc148c00bf0023002fc0e1400bf087b002fc141400bf07c5002fc10c400bf0525002fc060c00bf00cb002fc1f6c00bf054d002fc145400bf0519002fc010400bf035f002fc28fc00bf02a1002fc10cc00bf02dd002fc178400bf066b002fc017c00fb07e1003ec276c00fb09b9003ec0f2400fb0247003ec049c00fb03cb003ec1aec00fb0161003ec070c1139005f816e8017e0a4a005f80228017e0052005f81e68017e0086005f81e98017e0306005f82908017e073e005f84068017e0a4e005f82918017e0046005f81c28017e10f6005f83f58017e0aa6005f82828017e0f8a005f82188017e0866005f82f08017e079e005f80e28017e0cd6005f83ed8017e0a9a005f828a8017e0a32005f83088017e0082005f81af8017e0816005f80658017e0476005f81e88017e0a52005f81818017e115a005f82488017e00be007d81e4801f6024e007d802c801f60d76007d816a801f608b6007d80e1801f60336007d80d1801f6113e007d82e9801f60c7e007d844e801f60ba2007d816b801f6015a007d81e5801f610fe007d807e801f60f9e007d8132801f6146e007d835f801f60596070c802fc0a9c00bf0527002fc1fac00bf0045002fc154c00bf0077002fc1f8c00bf0495002fc00a400bf03cd002fc010c00bf03d3002fc0f3c00bf01c5002fc1f6c00bf054d002fc145400bf0519002fc184400bf0521002fc0e7c00bf080d002fc148c00bf0023002fc0e1400bf087b002fc141400bf07c5002fc10c400bf0525002fc060c00bf00cb002fc08ec00bf03d1002fc14a400bf0041002fc0d7c00bf08ad002fc28fc00bf02a1002fc10cc00bf02dd002fc07ac00bf024d002fc25c400bf00c9002fc099400bf03cb002fc058400bf089d002fc06cc00bf01bb002fc070c00bf075f002fc200400bf02c1002fc046c00bf0039002fc13e400bf081b002fc13a400bf026b002fc187c00bf091f002fc230c00bf02a9002fc269400bf0883002fc174400bf005f003ec090400fb05e9003ec01f4010703c70041c0abc010705fb0041c052c0f6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x410010c0b04004304990010c125c0043030d0010c0e84004305470010c140c004305370010c0a04004303ef0010c14a4004307dd0010c144c004305170010c16ac004305450010c1494004304330010c14840043004b0010c0efc004300210011c0f940047000f0011c0594004705b10011c02640047019f0011c008c008b042b038d401060a4e0041824b801060a460041811e80106050200418248801060a4a004182fb801060c3a00418119801060d820041825481a320047042f0011c214c0047081f0011c0f5c004702cb0011c09640d7900218293800860a460021811e80086101a002182928008609d6002182c3800860d1a0021811881d72003f07eb000fc00a4003f0a3f000fc0a84003f) (ReplayFast.packedGroup 2 0x430a3f0010c0a84004300290010c0fc40043001f0010c0284004302ad0010c22cc004302e10010c2034004308b90010c1464004305150010c1534004305090010c1414004308170010c149c004305230010c08f4004304910010c16a4004301e90010c24e40043))))
def a15 : List (Nat × Nat) := [(15,0x1c407c83c818009204881f408002e), (16,0xe203e41e40e0066830013c09204881f80fa07a03881b0080029), (32,0x1c408003fc1f20dc06b828013a08c), (47,0xd621c407c83c81e20e104f824812208003f81f40d805c0278124032008), (54,0xfe076033813c09203801b80a4048008), (59,0x75638187101f20f207883841ba09f04901fc0fa06c02781340920290120084032014), (62,0x6382b81500a7), (65,0x1c407e03e41ec0f207803841bc0cd06002b81500a004f8248122060)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3370037c258400df036b0037c0c3400df03a10037c203400df08b90037c146400df05150037c153400df05090037c141400df05470037c140c00df05370037c149c00df05230037c08f400df02810037c007c00df00a10037c0fbc00df05290037c1f7400df05130037c145c00df05ab0037c151400df05210037c017400df05250037c031c00df0a3f0037c0a8400df04910037c021c00df02e10037c01bc015302a30054c10640153041d0054c0efc015305d90054c1254015301eb0054c005c015303e50054c0004015304bd0054c12fc0153053b0054c13b40153057f0054c1a34015309070054c08c40153019f0054c0b6c015304330054c16240153003904314000605c200018361800060dc6000181658000607ae00018000802a6021200a98358802a602ea080a8037c0b8400df040b0037c148c00df02810037c00a400df03ef0037c14a400df07dd0037c144c00df05170037c16ac00df05450037c28fc00df02a10037c149400df04330037c124400df05210037c02ac00df02d50037c116c00df006f0054c1764015303bf0054c02a40197001701f2402ae014200ab8290802ae00ba00ab8217802ae054e00ab8292802ae018e00ab82f0802ae0b2200ab82ae802ae028200ab80a3802ae0ca205d08054c0b84015300a10054c10bc015306c30054c1b8c015302cb0054c0f5c0153081f0054c04240153017504054021e056a008780508021e07de008782948021e0fba008782898021e0a2e008782d58021e0a8a0087845c8021e0a42008782928021e018e008781508021e101a008780428021e0546008782158021e08320087820e8021e13ee008781df8021e0bb2008782e88021e002e008781648021e0282008781f28021e0b0a0087839d8021e02f209248042c102c010b00a10042c16ac010b05450042c1484010b005d0042c10bc010b02a70042c1494010b04330042c1784010b00850043c1764010f045b0043c051c0b2100858205802160142008582d5802160a8a0085829080216085e0085829280216018e00858219802160bc20085829380216010a0087805d8021e120e0087804c8021e033e008782ae8021e0f7e008780c7827c2010b040b0042c0284010b05ab0042c1514010b05210042c0174010b042f0042c0a9c010b02ad0042c1494010b04330042c0b74010b05e10042c1634010b066b0042c0084010b06bb0042c27b4010b019b0042c28dc0e0500218050800860b56002182a2800860a420021802e800860a4a002180638008608660021808d8008600720021841d800860b120021800a8008613ea0021803d81742002f01eb000bc149c002f0495000bc148c002f023d000bc2034002f0525000bc09cc002f01f1000bc1a1c002f0233000bc08bc002f06b9000bc1d7409e10005801480016061a000581d080016101a0005845c800160a320005828a800160a9a00058284800160a0a000582a3800160a060005829b800160a4e000582918001607e20005811e8001605020005800f800160142000581f7800160a52000583ee800160a260005828b800160b56000582a2800160a420005829280016018e0005815680016147e000581508001608660005840b800161166000584f18001605c2000580108001607be000580428001606d6000580158001600a60005809380016066e000583aa80016011600058043800160852000582158001608360005820e800160e32000583198001610ce000580028005e012e001780cf8005e0bf60017838d8005e002e00a9816d802a60df200a9816181a32011705270045c148c011703f10045c08f4011707dd0045c144c011705170045c16ac011705450045c0fe4011703ef0045c14a40117080d0045c0594011705c90045c161c07c9008782918021e07e2008783aa8021e0a4a008780158021e0a4e0087811e8021e0502008780508021e0742008781f78021e0a420087802e8021e085e008780638021e055a008782488021e0bc2008780118021e091a0087816a8021e008a0087848b8021e07ca0087815f8021e0512008780078021e020a008783468021e0b62008781618021e012e0087804c8021e0202008782ae8021e01f60087837c8021e0f62008783df8021e08260087807181772010b00290042c0084010b03df0042c007c010b00a10042c0ab4010b08b30042c0b84010b080d0042c22e4010b05190042c1454010b054d0042c1424010b05050042c205c010b030d0042c0e84010b05470042c140c010b05370042c148c010b03f10042c0a04010b03ef0042c14a4010b0a3f0042c0a84010b02dd0042c149c010b05250042c1484010b09cb0042c0cdc010b00850043c0114010f00610043c0f94010f01e70043c0594010f080701df4021605c200858050802160fba00858289802160a2e008582d5802160a8a00858156802160a4600858248802160a4200858361802160dc600858025802160596008581eb8021608360085820e80216021a00858319802160bb20085837a8021602f205b08030c125c00c3048d0030c12fc00c3061d0030c1b5c00c3020303564012e05c2004b83ee8012e0a26004b828b8012e0b56004b82a28012e0a42004b82178012e0a4a004b82198012e0a46004b82488012e0bc2004b83718012e0046004b81eb8012e02e6004b801281762008b05270022c148c008b023d0022c2034008b04bd0022c12fc0b0d002380508008e085e002383618008e0dc6002381658008e07ae0023840f8008e021a002380ba81bd20043001f0010c0284004302ad0010c00a4004308b30010c0b840043080d0010c22e4004305190010c14540043054d0010c1424004305050010c205c004305270010c148c004303f10010c08f4004302810010c1484004305250010c031c00430a3f0010c0a84004304910010c0ad4004305a90010c24e40043095f0010c12640043001b0010c0084004702db0011c02ec004700bd0011c1adc0047068d0011c0b44004702c30011c13ac004709070011c0f94004700970011c003c0df1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54d0000c1424000305050000c151c000305030000c14dc000300050000c2584000309c70000c0dac000303370000c102c0003006f0000c0f7c000301270000c0214000302e10000c012c0003041d0000c1764000300870000c0f94000300010054c12fc015304ed0054c1a34015302330054c0a24015304c50054c07fc0949008782938021e0a460087811e8021e0a4a008781398021e03e2008783468021e046606868025c1f74009705130025c145c009705ab0025c1514009705250025c10cc0097004b0043c0b54015500858050802160b56008582a2802160a4a0085821980216010a008782158021e083a008784f48021e0baa008782ec8021e0282008780d481bc200df00290037c271c00df) (ReplayFast.packedGroup 2 0x305210000c007c0003005d0000c1f74000305130000c145c000305ab0000c00a400030a3f0000c0a84000305230000c12440003080d0000c149c000305250000c22e40003030d0000c0fbc000303a10000c1514000303ed0000c0fc4000305190000c14a4000300a10000c0a040003023d0000c14540003))))
def a16 : List (Nat × Nat) := [(0,0x1c407c83c81e00e0060024812207e03e81b0080029), (11,0x3880ff07b03c819e0cd056828013e091), (16,0xeac6af0e203800fa07a03881b80c806002e815005e029012008403a019), (17,0x10007c83d81e80e006002e00e206e036018009a04001b80bc052024), (34,0x1c408003fc1f20f5079033c12407e), (48,0xfc07c83d41c00cc05d828013a08c), (66,0x3ab1abcaa81c407002000fa07103601800b802f014808403a019), (69,0x1c408003c81c00d406002480fc071037818008002f), (85,0xeac7030e201d00e203c01780a4048014)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b0069c108401a700bb0069c1ed401a704d10069c174401a702a50069c061401a705db0069c0b2c0b3900bb804d802ee033e00bb8352802ee007e05d48025c00a4009703ef0025c14a4009707dd0025c144c009705170025c16ac009705450025c22e40097004b005dc02ec01a7012701ef4032e0a4600cb82488032e101a00cb82938032e055600cb824a8032e043600cb84f28032e115600cb83068032e096e00cb81088253a017708b9005dc146401770515005dc1534017707dd005dc144c01770517005dc16ac01770545005dc148401770525005dc031c017702ad005dc10cc017703bf005dc239401770a0503844012e0a32004b828a8012e0a9a004b82848012e0a42004b82928012e018e004b81568012e147e004b82198012e0bc2004b815a8012e13c2004b850e8012e11ca004b83848012e140a004b82ad8012e0072004b80c7816f2007b08b9001ec1464007b0515001ec1534007b0509001ec1414007b03b1001ec0ab4007b0523001ec1244007b080d001ec149c007b0817001ec22cc007b02af001ec027c007b03bf001ec28ac007b0495001ec11f4007b09e5001ec22ac007b036b001ec12dc007b0053001ec0844007b0337001ec253c007b07570306400060a420001829280006003e00018063800060fba00018289800060a2e000182d58000600520001851f8000608660001816e80006052e00018406800060bc200018293800060a46000182178000600ba00018000800f60086003d828f800f607ea003d8188800f607ee003d81d2800f61052003d8295800f60142003d8308800f60a32003d828a800f60a9a003d8284800f60a0a003d82a3800f60a06003d829b800f60096003d840b800f613b2003d843d800f60476003d84e2800f606e2003d8304800f60152003d831a800f6007a00bb8170802ee12e200bb81f1802ee01fa00bb81f5802ee020a00bb805d8032e10b600cb80a08032e0dea00cb80ba8032e02f200cb84188032e0e6e0a36805dc028401770521005dc1494017700c7005dc06140177007b005dc1944017700e303c8402a6054e00a9822d802a6028e00a9820e81642007b00a1001ec1484007b0525001ec031c007b05ab001ec10cc007b0527001ec021c007b003d0054c10ac0153041d0054c27dc0153085b0054c0504015306f10054c1674015301790054c02ec120d008782908021e0a4a008780638021e0a4e0087805e8021e01720087801c8021e0d76008780cf8241a009700010025c010c009703110025c0e940097080d0025c147c009708290025c1844009705190025c14540097054d0025c1424009705050025c151c009705030025c14dc009703f50025c007c009700a10025c1f74009705130025c145c009705ab0025c0fdc0097052b0025c273c009703c50025c1484009705250025c031c009702ad0025c28fc009702a10025c0b74009705230025c1244009705270025c012c010f02e10043c021c015302a30054c106c0153041d0054c18cc015306350054c26fc015300970054c05e4015300a90065c0dc4019700530065c0cf4019702610065c07cc019708eb0065c083c0197060d0065c1304019704730065c07440197075b0368402a60a4e00a9824a802a6054200a98291802a6092200a984e5802a603ce00a98033802a60c1200a984de802a6003600a9824c802a6093e00a98142802a604ae00a9835e802a60d8200a98165802a6091a00a9837a802a60dae00a9815b802a6053a00a98279802a6058606f88043c28fc010f02a10043c007c010f00430043c147c010f03f70043c14ac010f00a10043c1f74010f05130043c145c010f05ab0043c273c010f03c50043c0c44010f03a50043c2034010f08290043c1844010f05190043c1454010f054d0043c1424010f05050043c151c010f05030043c14dc010f004b0043c0b84010f05210043c0174010f042f0043c0a9c010f05250043c031c010f04330043c1784010f05270043c021c015306350054c0594015301710054c116c015307b10054c1e24015303eb0054c1644015300990054c066c015304010054c25fc015306330054c0b04015306170054c02ec0e35008781708021e0086008781888021e074a008784068021e0a3e008784148021e0c220087828c8021e0a2a008782a68021e0a12008782828021e0a8e008782818021e0a6e008780508021e0a42008782178021e0a4a008780638021e0542008780378021e06e2008780298021e067a008780f98021e10b2008781548021e0596008784838021e0132081e8037c148400df005d0037c10bc00df02a70037c0ab400df05230037c124400df05e10037c149c00df09cb0037c079c00df06090037c26f400df02850037c095c00df06bd0037c1b0400df02cb0037c0b5400df081f0037c164400df00990037c103400df063302d84012e1052004b83088012e0a32004b828a8012e0142004b82908012e00ba004b82178012e054e004b82928012e018e004b83ee8012e0a26004b828b8012e0b56004b82198012e0bc2004b82938012e00de004b80258021e0c6a0087822d8021e028e008783d88021e0b1a008782c88021e0132008783c48021e0176008782008021e0c6606ec8025c149c009704950025c1484009705250025c031c009707dd0025c144c009705170025c16ac0097004b0043c0a74010f00bd0043c02e4010f002b0043c241c010f09670043c067c010f01e70043c17dc010f02c1035d401be0142006f8290801be0a4a006f8063801be055a006f82d5801be0a4e006f8215801be0836006f820e801be13ee006f8319801be0c6a006f842d801be028205ae801ec0284007b0521001ec0174007b042f001ec0a9c007b0525001ec10cc007b05e1001ec012c007b0635001ec116c007b0147001ec1ec4007b0591001ec066c007b003d02ea4012e0142004b82908012e00ba004b82928012e018e004b82198012e000a004b80a08012e028e004b83098012e030a004b803d81622000b00a10002c10bc000b081f0002c05d40de1) (ReplayFast.packedGroup 3 0xd381528034e0c6600d381ee8034e0bb600d381478034e03b600d3812f8034e090200d382f181a8a009700010025c007c009700290025c28fc009702970025c148c009704910025c149c009705210025c26a4009702810025c08f4009708b90025c0ec4009705190025c14540097054d0025c14240097003d0025c0a7c009709610025c282c00970a190025c0dac009704310025c102c009700cb0025c0efc0097009f0025c1494009702ad0025c00a4009708b90025c1464009705150025c1534009708e50025c0efc009703ef0025c14a4009703b10025c1f74009705130025c145c009705ab0025c1514009705210025c031c00970a3f0025c10cc009705230025c12440097004b0069c0a8c01a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd381558034e062200d381d28034e101a00d3828f8034e105200d383088034e0a3200d3828a8034e0a9a00d382848034e0a0a00d382a38034e0a0600d3829b8034e0a4200d380638034e055a00d382918034e092200d382938034e02ee00d3804d8034e0f5a00d382eb8034e0dde00d382688034e0dd600d381f58034e059600d3815b8034e021a) (ReplayFast.packedGroup 0 0xd382928034e00e6))))
def a17 : List (Nat × Nat) := [(0,0xe203e41e40f0060024812207e03e81b0080029), (2,0x8003881b80d806801b80bc052024), (30,0x7101f20f2070030013c09204882000e206002000bc050021), (37,0x7101fe0f907903c018009204882000fc07d03881b80d8040), (55,0x1698aa81c408003e41e40e1056828013a09204881b807803001780a404801f), (67,0x71010007d03881b80d802f014808403a01b), (84,0xfa07103280f007003201800a404c014), (93,0x4bc10007d03a01b007803001680a804201d), (101,0xbf01c407c83c815a0a9049024410c028), (105,0x71025a0fe07c83c81e00e106002a413a09204882000fc07103701b009a04001800bc05a01f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781db8001e0196000783f18001e013e000782928001e055a000784728001e147e000781508001e0052000781f88001e00fe000783048001e007a000781708001e0a42000780638001e0fba0007816e8001e052e000782918001e0922000782938001e13b20007803a8001e0096000781f18001e083e000783198001e0dd6000780bc8001e0136000783528001e0526000784de8001e050a0007812b8001e0d7a000781658001e04fe0007837a8001e021a052c8001c00f4000702e10001c00040007001f0001c1f74000705130001c145c000705ab0001c00a4000705230001c1244000705270001c26a4000702810001c08f4000703ef0001c1514000703b10001c14a4000703f90001c000c000f02d10003c022c000f06b70003c12fc000f02870003c1b0c000f027702da4000e0052000381868000e0742000384068000e11720003828c8000e0a2a000382a68000e0a12000382828000e0a8e000382818000e0a6e0003800f8000e0762000380658000e077e0003804f8000e0a4a000381568000e11ca000381f78000e0a520003828e8000e05b2000382918000e05c2000383d28000e0fba000382898000e0a2e000382d58000e0a8a000382938000e047a000381408000e0a42000380638000e147e000382198000e052e000382488000e0bc20003800d8000e06d6000380038000e0546000382128000e0852000382158000e08420003820f8000e0082000381c88000e1432000380448000e01360003805a8000e033e000383528000e00060093801f8024e0bf60093838d8024e00c6009380098024e05b6009380c28024e030e009380588024e0d1a009382e88024e0302009382768024e0572083a8044c027c011305210044c1494011300c70044c0ab4011305230044c1244011307b50044c13440113053d0044c0a940113027702ed4010606d60041804f801060fba00418289801060a2e004182d5801060a8a004181568010608660041814f801060056004182d2801060c66004181ef801060c56004180938010600160041804a81c62000f009f0003c0b84000f05210003c1494000f00c70003c10cc000f05230003c1244000f05e10003c1c24000f009b0003c1ed4000f04d10003c1bac000f00a50003c001c00830a190020c102c0083055b0020c0b540083045b0020c1b0c00830277029e4001e0a42000782928001e018e000782198001e0bc2000780158001e0c66000782de8001e08220007800380106031208da800dc00a40037030d000dc0e840037080d000dc22e400370519000dc14540037054d000dc142400370505000dc151c00370503000dc14dc0037001f000dc027c003703ef000dc14a4003707dd000dc144c00370517000dc16ac00370545000dc149c00370523000dc08f400370281000dc0b8400370521000dc1494003700c7000dc0ab400370a3f000dc0a8400370433000dc0a5c003709cb000dc276400370337000dc006c0083004b0020c10ac008304210020c107c008306330020c18ac008300970020c026c0083019f0020c1a94008302930020c0104011302c10044c1c6c011302db0044c02f40113068d0044c0b0c0df10041829380106008208ec8025c1484009704310025c1494009700c70025c10cc009705e10025c1c240097009b0025c1bac009706330025c011c0097040d0025c16f40097018902ad400f60002003d8290800f60a4a003d800f800f6018e003d8156800f60fba003d8289800f60a2e003d8014800f6147e003d8150800f60866003d816e800f6101a003d82f0800f60096003d8168800f60126003d80af800f602ca003d80ad800f6007a008981f8802260a3e008981db802260622008981d28022607d6008984148022610b600898123802260c220089822d802260a320089828a802260a9a00898284802260a0a0089803f802260196008982a3802260c12008983f18022611ca0089832d802260a06008982188022608420089851d80226011200bb80ce802ee0ab600bb829b802ee0baa00bb84e2802ee081a00bb800e802ee058200bb840b802ee0c6600bb827c802ee058606f8801ec0a84007b0527001ec1494007b0523001ec26a4007b0281001ec08f4007b003d005dc0f9401770273005dc07c4017706b9005dc08cc0d0d004b80008012e003e004b8025802ee0a3e00bb81db802ee105200bb8308802ee0a3200bb828a802ee0a9a00bb8284802ee019600bb83f1802ee013e00bb8292802ee003e00bb8156802ee009600bb828f802ee105200bb8308802ee0a3200bb828a802ee0a9a00bb8000802ee076e00bb8284802ee019600bb8472802ee0fc600bb8290802ee074a00bb8406802ee0a0a00bb82a3802ee147e00bb8150802ee005200bb81f8802ee00fe00bb8304802ee086200bb81fb802ee0a5600bb8063802ee0fba00bb8289802ee0a2e00bb82d5802ee086600bb8291802ee092200bb8069802ee06e200bb8205802ee01ca00bb8151802ee085600bb8210802ee017600e783da8039e09a200e783098039e054a00e780c28039e0bb600e7816581672019705230065c1244019700cb0073c082401cf01cd03b0403960a1200e58290803960a4a00e5806380396055a00e58219803960bc200e583f18039611ca00e5838480396013600e580ce803960ab600e583da8039608b600e5830980396030a00e5840180396007205bc8069c012c01a7051f0069c20a401a706110069c146401a705150069c153401a705090069c141401a702970069c034c13b1007f8130801fa01a7004b0069c0c4401a703a50069c203401a7051f0069c20a401a706110069c146401a705150069c153401a705090069c141401a705470069c140c01a705370069c000401a703b70069c00a401a703f10069c148401a705250069c007c01a700c70069c0ab401a70a3f0069c0a8401a704330069c0b7401a70a2b0069c01d401a700730069c0f8c01a700d30072c27f401cb06a50072c10ac01cb041f0072c18cc01cb05ad0072c1bac01cb00ed0072c067c0ba9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x382928000e0866000384068000e0bc2000382908000e007a000381708000e0006000781f88001e0a3e000781db8001e07ee000781d28001e1052000782958001e0c220007828c8001e0a2a000782a68001e0a12000782828001e00fe000780658001e0a8e000783048001e0fc6000784728001e08620007804f8001e000e001b80b28006e02e2001b831a8006e0a82001b822d8006e0cb6001b82108006e12fe001b80ce8006e0f16001b82ad8006e0582001b82208006e0816001b838d8006e12ce001b80c38006e0f92097c8003c007c000f00030003c147c000f08290003c1844000f05190003c1454000f054d0003c1424000f00010003c0edc000f00cb0003c1f8c000f009f0003c1494000f02ad0003c2394000f03a50003c2034000f05050003c151c000f0a3f0003c0a84000f00290003c0fc4000f007f0003c1824000f03f70003c14ac000f003d0003c0b84000f05210003c031c000f07dd0003c144c000f05170003c16ac000f02dd0003c149c000f05230003c001c00370371000dc014c00370817000dc08ec00370971000dc0f8c003700fd000dc049c0037000b000dc0fac003706a5000dc041400370177000dc026c003700ef000dc202c003706ff000dc1bf4003707b5000dc1134003700e303094001e0006000781888001e074a000784068001e0a3e000784148001e0c220007828c8001e0a2a000782a68001e0a12000782828001e0a8e000782818001e0a6e0007800f8001e0002) (ReplayFast.packedGroup 1 0x180008000e003e000381568000e0fba000382898000e0a2e000382d58000e00520003851f8000e0542))))
def a18 : List (Nat × Nat) := [(0,0xe203e41e40f0060024812207e03e81c40d8040), (63,0xbf01c407c83c81c20a004c8248122028), (68,0x72e381871025c0f907803901800ac05482900e206e03200bc05a02a), (101,0x5f80e203e41e40ad0548248122028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x858067802161152008582968021610d6008583a78021605aa0085811381afa009705150025c012c010b0a27028c400f60142003d80e2800f60eca003d8156800f60fa6003d81e1800f60a9a003d82948012a004f00010013c007c004f07650013c148c004f04910013c2034004f05270013c00f4004f00850013c0abc004f00270045c0d5c0117034f0045c12540117047d0045c2794011709bb0045c12dc011702110045c17ac0117060d0045c0824011701cd03b04009e00020027801e8009e010a002781578009e0036002780e28009e003e002780b18009e0eca002782928009e03060027816f8009e0a42002780638009e0fd6002782858009e00520027851f8009e0542002782198009e05ba0027814b8009e0a46002782488009e101a002782f08009e1412002785158009e1452002780088009e0a12002782188009e0a9a002784688009e0a2a002782948009e0a32002783088009e1442002785128009e0116002781618009e009e002780978009e025a002780958009e0092002780688009e0fce0027822e8009e081e002783358009e048e002784078009e0c72002782cb8009e09f2002783f28009e0386002780cf8009e034a002780468009e00f60027803c8009e05820027832a8009e1216002782e88009e0a8e002782278009e08a2002782118009e0a06002783a48009e0ee20027829b8009e021a002780138024e0bf6009383b78024e0d920093806b8024e01d2009383888024e0d6607248045c149c011704970045c0714011701630045c1d94011705250045c060c011705210045c031c011702a10045c10cc011702dd0045c2034011704fd0045c21ac011701b70045c06e4011701bb0045c070c0117045b0045c16dc011708010045c1744011702c10045c01ec011704e90045c0a74011700470045c1b74011705f70045c1794011706f70045c1224011701dd0045c079c011704c10045c0a94011703a70045c07340d090085800d80216003e008583b280216147e008581508021605ba0085829180216092200858406802160a4e008580428022e12ce008b81ab8022e069e008b85068022e0a2a008b824a8022e0436008b823e8022e13ca008b828c8022e1376008b84528022e096e008b81b48022e0422008b81238022e129e008b84d88022e0af2060c8042c0714010b001f0042c058c010b07650042c1494010b01830042c0b7c010b05210042c031c010b0a3f0042c10cc010b02dd0042c148c010b0a090042c28ac010b0a290042c0044010b05090042c10c4010b054d0042c1454010b05190042c1844010b0a270042c0214011700490045c0344011705c70045c11740117040f0045c18e4011708c50045c070c0117065502e840216038a008580b1802160a4a008580c1802160a420085806380216055a008582198021605ba008582918021609fa0085843580216036e008580dc8021608b6008582db802160ba2008582c580216008e05c6801ec0004007b001b001ec0714007b001f001ec058c007b0525001ec060c007b0a3f001ec0a84007b0433001ec1484007b00a1001ec00f4010b09670042c0dbc010b05290042c012c010b059d0042c10ac0009004b828a8012e0a32004b83088012e0142004b82928012e0866004b82908012e085e004b80c18012e038a004b81538012e00ba004b82c68012e05be004b80638012e05ba004b80a58012e0282004b83f48012e05c6004b82e88012e04a2004b81608012e107e004b8161813e2007b001f001ec0284007b0521001ec0174007b042f001ec0004007b001b001ec0714007b0163001ec1494007b0183001ec031c007b02ad001ec1f74007b0513001ec145c007b0a3f001ec0a84007b0433001ec0b74007b0297001ec1784007b0527001ec148c007b0961001ec00f4009700410025c079c009700670025c26f4009704990025c0a14009702570025c012c010b05150042c1534010b05090042c1414010b09d90042c0044010b05950042c1164010b05290042c02140117042b0045c18e40117086b0045c067c0117004f02d840216038a00858292802160306008582f0802160a42008580638021602c600858008802160b7e008580508021608660085821780216054e0085802e802160b1a0085816e802160a460085824880216000a008583358021605960085835f8021605aa008584fb8021610d6008582e881f1a009700a10025c0714009702df0025c0b74009705250025c1464009707e50025c2294009707e70025c091c0097026d0025c13e4009702c10025c20040097019b00bd401060142004182928010608660041829080106085e004180c180106038a004181538010600ba004182c68010602c6004183b28010605be0041806380106055a0041816e801060bc2004181c0801060fa6004181e1801060022004182a6801060a52004182df801060fee0041828a80106077a0041828c80106048e004183088010605c6004182e88010605820041841f80106058604f8801ec272c007b001f001ec0284007b0001001ec006c007b01c5001ec1d94007b02df001ec28fc007b02a1001ec0b74007b080d001ec149c007b0525001ec0c8c007b088f001ec079c007b0067001ec1414007b09bd001ec0ccc007b0509001ec1534007b0515001ec1464007b08a5001ec0cd4007b0247001ec09b4007b04f9001ec0b04007b0801001ec066c02f5001b80e28006e003e001b83b28006e05be001b81568006e0fba001b82898006e0a2e001b80148006e147e001b816e8006e101a001b845c8006e061a001b81f78006e0742001b81df8006e0a32001b82948006e0a2a001b82a68006e0a12001b82828006e0a8e001b82818006e0a6e001b80038006e0142001b84598006e12c2001b84a88006e0006036a8003c22e4000f05190003c1454000f054d0003c1424000f00cb01d84000e038a000380b18000e0a4a000380c18000e0a420003802e8000e010a000384618000e023600038092820ea000300290000c0004000703f50001c26a407d9) (ReplayFast.packedGroup 4 0x35c149400d704330035c148400d7001f0035c031c00d700010035c058c00d701c50035c022c00d700270035c060c00d700290035c28fc00d702dd0035c0a5c00d702d90035c148c00d702a70035c10bc00d7005d0035c028400d700870035c163400d705890035c171c00d704170035c021400d704290035c10ac00d706390035c21ac00d7059d0035c065400d701c30035c06a400d7019f0035c052c00d701410035c01ac011b07210046c1bbc011b07130046c15a4011b056d0046c15bc011b00af0046c05fc011b00f30046c013c011b072b0046c1ca4011b07330046c10d40e450085829280216003e0085851f80216004e008580008021602c6008580e280216010e008580508021608660085829080216018e008580c18021600ba008582c48021600f20085820b802160a46008582e380216085e00858153802160b1a00858045802160a520085800d802160fba00858289802160a2e008581508021605ba00858406802160bc20085800280216117600858165802160296008580a080216007a00858025802160ba2008582a680216105a00858284802160a0a00858042802360a8e008d8447802360a06008d8461802360a6e008d82b880236146e008d808d802360e06008d80cd820020117088d0045c070c0b7100858406802160a0a008584e380216102e0085813080216038a00858289802160a2e0085816e802160a4600858248802160a4a00858290802160ba2))
def a19 : List (Nat × Nat) := [(0,0x7101f20f2078030012409103f01f40d8040), (1,0x1d58d5e5540e203800fe07d03881b00c002f014808403a019), (3,0x7101f20f2070030015a0920488180080028), (13,0xe203e41e40e0060024812207f03e81c40d8040), (19,0xe203e41e40f0060024812207d03881b008001c), (30,0x7101e40f007083001580a004881fc0fa071034810005e029), (32,0xe203c81e00e106002b014009e04881fc0fa07102000bc052019), (37,0x65f0e203c01c20c005002440fe07d03881a405e029), (53,0xe203e41e40f0060024812207d03881b0080029), (69,0x4001fc0fa07303701b007c03c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4950032c0194013f081b004fc1dc4013f0115004fc1fa4013f009b004fc0a54013f090d004fc0aa4013f00b9004fc17ac013f0293038c4026e0d36009b834f8026e039e060c804bc0714012f0765004bc1494012f0433004bc2034012f0527004bc148c012f03a7004bc0e04012f023b004bc2674012f0293004bc1c64012f029d004bc02e4012f0687004bc0a541219009380e28024e0eca009382928024e0866009384068024e0a4e009380468024e092a009380478024e052a009384868024e05520093805c8024e0bd60093814981c62011f09b10047c1a6c011f069f0047c0c74011f01cb030640196086600658017801960cba0065838c80196055200658149817aa00b70521002dc149400b700c7002dc058c00b701c5002dc060c00b70433002dc0b7400b7042b002dc18e400b701c3002dc1c8400b7017f002dc0b7c00b70655002dc068c00b7019f002dc21ac00b70765002dc174400b7007b002dc243400b704e9002dc1ddc00b7065d002dc011c00b7002d002dc03d400b70729002dc04c400b7079f002dc0fec0e5d003b83f1800ee019607e0801cc149400730433001cc14840073001f001cc031c00730001001cc058c007301c5001cc022c00730529001cc009c00730183001cc00a400730a3f001cc0b74007305e1001cc18440073003b001cc10c40073040b001cc19ac00730039002dc016c00cb05d10032c1d7c00cb045b02af4016e0a4a005b80c18016e05be005b82908016e018e005b80328016e0caa005b84618016e0386005b840d8016e02360800801dc289400770a21001dc184400770087001dc0abc0077006b001dc149400770433001dc14840077001f001dc031c00770001001dc058c007701c5001dc022c00770529001dc009c0077001b001dc1d9400770183001dc0b7c00770029001dc28fc007702dd001dc0a5c007705e1001dc148c00770093001dc00e400770097001dc17440077075f001dc116c007701c3001dc06940077086b001dc1c840077089d001dc0344007700ad001dc02bc007700a7001dc05fc0077072b001dc285c0077087f001dc157c007700d9001dc016c00770127001dc197400770443001dc10440077003b0047c01e4011f008f004dc1bf401370565004dc0434013706c9004dc1c540edd009782928025e03060097816f8025e0a420097800f8025e018e009782198025e05ba009782f08025e00ca0097832a8025e0372009780e18025e10020097831c8025e024e0097808d8025e084e0097850b8025e1116081a8049c1494012701830049c10cc012702dd0049c1784012705230049c1484012709050049c22ec012700a70390400e60a4a0039803d800e61442003980e2800e602c6003980c1800e605be00398290800e6018e0039801c8024e1002009380e18024e0eee0093827e8024e113a009382218024e01a2087e801cc149400730183001cc10cc00730521001cc046c007300390049c206c0127017f02c9402360a46008d824880236074e008d81918023604c2099e8043c01ac010f05250043c10cc010f05210043c007c010f00c70043c0004010f01630043c0714010f008b0043c060c010f02df0043c0b74010f02d90043c148c010f00870046c1094011b04290046c1054011b042b0046c2314011b06390046c1674011b01c30046c06a4011b019f0046c1954011b07210046c1bbc011b00ad0046c037c011b04d10046c01ec0b45008780358021e0a4a008782198021e0a420087800f8021e018e008780008021e02c6008780e28021e0116008782948021e004e008780c18021e05be0087851f8021e05ba008782f08021e011a0087804a8021e0a12008782a68021e0a2a008780498021e0a32008782188021e0816008783358021e0c22008784628021e010e009782e88025e00ca0097832a8025e1186009780e18025e10360097808d82002012b00cb03f04024e0002009380138024e00d6009380468024e0a4a009382198024e0a420093800f8024e018e009380b18024e038a009380458024e0a520093800d8024e03060093851f8024e05420093816e8024e0a46009382488024e101a009382f08024e0a2a0093828c8024e0c220093804980256012a009782e88025e0ebe0097822d8025e0386009780d48025e033e009782ce8025e0e42009783778025e0596009780a28025e05ae009780568025e014e009780bf8025e056e009783f48025e102a009784848025e0e260097845d8025e10360097814c8025e052a0097815f8025e13620097848b80c72012b001b004ac0714012b001f004ac058c012b0765004ac1494012b0183004ac0b7c012b0521004ac031c012b0433004ac0b74012b0523004ac1244012b05e1004ac05f4012b0065004ac1954012b01c1004ac070c012b06f1004ac2004012b0639004ac04fc012b0127004ac109c012b07e9004ac2854012b0595004ac0a6c0e9d009382928024e03060093816f8024e147e0093816e8024e00f6009380438024e120a009383dc8024e033e08428046c1494011b04330046c1484011b001f0046c031c011b01630046c0714011b008b0046c14a4011b001b0046c1d94011b01830046c0b7c011b02ad0046c28fc011b02a10046c0b74011b05e10046c1f4c011b054d0046c1454011b05190046c1844011b00850046c10c4011b040b0046c19ac011b08c50046c021c011b05d10046c0194011b06550046c230c011b01c30046c206c011b011b04004021e05be008782908021e0a4a008780638021e0866008782918021e0b8e008780178021e00720087840d8021e1002008780bf8021e0386065e8042c1fac010b050b0042c1544010b03a70042c1484010b05250042c031c010b05230042c1244010b080d0042c1894010b05270042c223c010b09970042c0984010b01d70042c00ac010b08eb0042c1a3c010b06a10042c1d0c010b05c30042c1214010b04750042c11cc010b02230042c07ec010b02770042c09ec010b02a90042c1304010b04a50042c12dc010b02070042c0a2c0469) (ReplayFast.packedGroup 3 0x2784548009e0f960027837d8009e10d6002780198009e03760027822d8009e09d20027803d8184a00370525000dc000400370183000dc0b7c00370521000dc007c003700c7000dc00a400370a3f000dc0a8400370433000dc0b7400370297000dc203400370527000dc1d9400370163000dc07140037001b0013c009c0073008b001cc14a40073006b001cc021c007302af001cc00ec00730509001cc153400730515001cc146400730611001cc289400730039002dc0a8c00b70429002dc10ac00b70639002dc21ac00b70197002dc070c00b7019f002dc0b0c00b70721002dc05fc00b7005b0032c113c00cb04510032c1d2400cb02b70032c13e400cb02c10032c024c00cb00530032c025c00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7001cc1f7400730513001cc145c007305ab001cc28fc00730433001cc0b7400730297001cc1784007309cb001cc276400730339001cc0044007308c3001cc16fc00730027001cc11740073066b001cc21ac0073041d001cc012400730613001cc01ec0b2d002783318009e0a4a002780c18009e0a42002780638009e0b56002782198009e05ba) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x521001cc007c0073005d001cc10bc0073001b001cc238400730663001cc184400730519001cc14540073054d001cc142400730505001cc149400730001001cc060c0073) (ReplayFast.packedGroup 0 0x73))))))
def a20 : List (Nat × Nat) := [(13,0x7101f20f2078030012409103e81c40d8040), (19,0x740357871010007f03e81b80d806602b015005e01f), (28,0x3880f907903c018009d049024410007d03701b0080029), (29,0x2fc07101f20f20490244058028), (66,0x1c407c83c81c20c0056028012409104001fc0f406e02000f006002f01600a003a018), (70,0x7101f20e106002c015809102000b0050018), (71,0x6803001600ad05102801240910470100050018), (74,0x2fc07101f20f20568248122028), (77,0xd006482c015a0a2050024812208e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f816e800be0bc2002f8293800be0a46002f8015800be0672002f8029800be0726002f811d800be12e2002f807e800be07c2002f81f3800be024e002f84c3800be1022002f800a800be0f96002f8017800de01c2003783c1813a2002b0521000ac0174002b042f000ac1494002b00c7000ac1784002b017f000ac0054006f098b001bc06e40161002b8290800ae00ba002b8217800ae0a4a002b8063800ae101a002b8291800ae138e002b8130800ae11d6002b842c800ae0726002b8165800ae005600378274800de0b1200378060800de018a00378157800de013a00378386800de0dee003781e0800de05220037814a800de0c1a07f28007c1484001f042f0007c009c001f02e10007c006c001f03a30007c2034001f08e10007c198c001f06110007c1464001f05150007c1534001f05090007c1414001f05470007c00a4001f03ed0007c2284001f05250007c0004001f01830007c007c001f02ad0007c28fc001f02a10007c10cc001f02970007c148c001f04910007c1784001f05270007c272c001f04970007c2764001f097b0007c0ce4001f03e10007c261c001f000f001bc0aa4006f08e5001bc079c006f006f001bc26f4006f02af001bc0a14006f0257001bc17ac006f048b03604003e11c2000f83318003e0fba000f82898003e0a2e000f814b8003e0c22000f828c8003e0a2a000f82a68003e0a12000f82828003e13b2000f84548003e0a42000f84e58003e0672000f80088003e00ba000f82928003e018e000f81508003e006a000f82748003e0b12000f805f8003e055e000f804e8003e0df2000f81e08003e052a000f8007800de03ce003781f3800de048e069a801ac0a5c006b08e1001ac198c006b0611001ac1464006b0515001ac1534006b0509001ac1414006b09d9001ac1484006b0525001ac031c006b07dd001ac144c006b0517001ac011c006b0033001ac1bdc006b07cb001ac06dc12f10027800d8009e11c2002783318009e0c220027828c8009e0a2a002782a68009e0a12002782928009e0002002780c18009e0a420027800f8009e018e002783ee8009e0a260027828b8009e0b560027851f8009e08660027816e8009e004e003580b4800d602da00358309800d608b60035831c800d6033a0035801a800de007600378039800de084200378383800de0b2e0037801c800de006e0966801ac0004006b0525001ac10cc006b02dd001ac1f74006b0513001ac145c006b05ab001ac007c006b0027001ac05a4006b001b001ac2384006b016d001ac184c006b045b001ac18e4006b019b001ac198c006b0611001ac1464006b0515001ac00a4006b03ed001ac060c006b0521001ac031c006b0a3f001ac0a84006b0523001ac1244006b05e1001ac10bc006b005d001ac1074006b055f001ac0a64006b003f001ac259c006b040b001ac00d4009303390024c165c009302610024c1a3c009300910024c0a440e05003f8292800fe0866003f82f0800fe0fba003f8289800fe0a2e003f82d5800fe0002003f800f800fe004e003f80b4800fe0036003f8470800fe02da003f8309800fe08b6003f8290800fe085e003f816e800fe0c72003f820e800fe0abe003f80e1800fe0332003f8331800fe0c22003f828c800fe0a2a003f82a6800fe0a12003f8282800fe101a003f8450800fe0306003f816f800fe018e003f814b800fe1396003f84ec800fe0672003f8008800fe0bda003f8335800fe081a003f8454800fe0f96003f8319800fe006606f88013c006c004f08e10013c198c004f06110013c1464004f05150013c1534004f05090013c1494004f00010013c060c004f05210013c007c004f00c70013c28fc004f02a10013c10cc004f02dd0013c149c004f05230013c009c007f003b001fc01cc007f003f0024c10ac009306390024c21ac009305970024c070c0093019f0024c0b0c0093029d0024c0124009f07210027c0e4c009f00ad0027c08ec009f06f70027c0a540d0d003f8292800fe003e003f800d800fe11c2003f8331800fe0c22003f828c800fe0a2a003f82a6800fe0a12003f8013800fe0076003f8039800fe0002003f80c1800fe0a42003f8063800fe0fba003f8289800fe0a2e003f8014800fe147e003f8219800fe0072003f84b3800fe007e004f80ce8013e0346004f83838013e006e04e8801fc1494007f0433001fc2004007f08d5001fc00fc009f01b50383400e605ba00398292800e60002003980c1800e60a420039800d800e6147e00398150800e611c200398331800e60c220039828c800e60a2a003982a6800e60a1200398014800e607da0039803f800e6067200398218800e60866003982f0800e60cd60039800f800e6007600398039800e6076600398282800e605be003983ee800e60a260039828b800e6052e003984ec800e600ea0039808380f82004f001b0013c2384004f05250013c0004004f01830013c0b7c004f05210013c007c004f00c70013c1f74004f05130013c145c004f05ab0013c28fc004f02a10013c10cc004f02dd0013c149c004f05230013c0174004f0027001cc10ac0073041d001cc18e40073086b001cc070c0073019f001cc068c007302c3001cc195400730613001cc01ec007306f7001cc13a400730295001cc013c0073029d001cc0e4c0073023b03434009e0036002784708009e0cc6002783088009e0a320027828a8009e0072002784b38009e0a420027800f8009e00ba002782178009e07e6002782948009e0052002781f68009e0a4a002780008009e0306002780638009e0fba002782898009e0a2e002782198009e05ba002784068009e0bc2002782938009e0a460027845d8009e004e005b81c98016e10f6005b819c8016e0816005b84618016e0f96005b80178016e0236005b84008016e00b2005b80e18016e0342005b80d18016e08b6005b84b18016e00f604e88013c0b74004f05e10013c1494004f04330013c060c004f08bb0013c198c004f02df0013c1484004f00c70013c06b4004f0027000cc00641145) (ReplayFast.packedGroup 4 0xf82908003e003e000f802e8003e085e000f80138003e05c2000f80148003e0036000f81f68003e11c2000f82928003e0002000f80c18003e018e000f83ee8003e0a26000f828b8003e0b56000f851f8003e0542000f82198003e0a46000f82488003e0bc2000f80078007602d2001d80b78007602da001d80d58007607ce001d83098007612fe001d822d800760582001d838d8007600b2001d80d0800760532001d8058800760536001d800e800be0672002f8130818da001f05210007c10bc001f00270007c0b84001f001b0007c2384001f06630007c1844001f05190007c1454001f00290007c0fb4001f05250007c0004001f01830007c007c001f00c70007c1f74001f05130007c145c001f05ab0007c28fc001f02a10007c10cc001f02dd0007c1784001f05270007c148c001f000f0017c259c005f002f001bc0aa4006f00b9001bc01ec006f01f3001bc0ce4006f040b001bc014c006f0393001bc08ec006f0971001bc03f4006f03e1001bc0f9c006f0127001bc261c006f0811001bc0054006f0059001bc1f2c006f045b001bc0384006f0613001bc1dec006f017d039e400be0036002f8470800be0cc6002f8308800be0a32002f828a800be001e002f84b3800be0a42002f8217800be004e002f8170800be0052002f81f6800be0a4a002f8000800be0306002f800f800be018e002f83ee800be0a26002f828b800be147e002f8150800be0866))
def a21 : List (Nat × Nat) := [(7,0xe203e41e40f0060024812207d0360100052024), (10,0xe201fc0f405702780bc052019), (12,0x3f810007f03d015c07c03801b80c804c01f), (19,0x7101f20f2078030012409104001f40d8040), (21,0x1c408003e41e40f0070830014009904902440f4070037010007802f01500a404801d), (26,0x1c408003e41e40f0070830013a09204881fc0f4070037015008002f015009804201b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6f70009c048c0027019f038d400260a420009800d80026147e000981508002611c200098331800260c220009828c800260a2a000982a6800260a12000980148002607da000980078002600fe0009819c8002608620009829280026003e0009801d8002600e6000980138002605c20009800080026030600098063800260fba00098289800260a2e000982d58002608660009816e800260bc200098293800260a46000980048004e12ce001382058004e00a6001381c98004e0476001384b88004e01fa001381f08004e07ce001380938004e130e001380058004e03c60013802c8004e1236001383838004e08b6001380da8004e0c26001380be8004e02de04ce8004c14840013001b0004c28fc001302a10004c2384001306630004c1844001305190004c14540013054d0004c1424001300290004c0fb40013000f0004c01fc001303390004c10c4001305250004c007c0013003b0004c01cc001303b30004c009c001302e10004c14140013080d0004c2284001300010004c060c001300c70004c1f74001305130004c145c001304330004c0b74001302970004c1784001309d90004c01d4001300110004c0f84001309870004c22a4001300130004c00cc001304e90004c02fc001300c30004c1be4001307070004c00240c650013814b8004e11c2001383318004e0c220013828c8004e0a2a001382a68004e0a12001382828004e13b2001382928004e00e6001382908004e018e001383ee8004e0a260013828b8004e0a4e001383e48004e0f96001384de8004e12f2001381498004e036a07068007c006c001f08e10007c0004001f001f0007c1f74001f05130007c145c001f05ab0007c003c0027041d0009c004c003b0169000ec05b40c250013800d8004e147e001381508004e0052001381f68004e004e001380078004e05460013820c8004e0782001380178004e06720013820e8004e0836001382158004e0a420013800f8004e00ba001382178004e05c2001384708004e0cc6001383088004e0a320013828a8004e0a9a001382848004e0a0a001384068004e1142001382928004e0002001380c18004e018e001383ee8004e0a260013828b8004e0b56001382198004e05ba001382938004e0a460013800e8004e12ce001380298004e07260013811d8004e12e20013807e8004e07c2001381f38004e024e0013838d8004e033e001380d08004e0346001380068004e00f60013803c8004e0c26001382fd8004e002605b68006c1bdc001b04e90006c101c001b000d02fd400be0a46002f8248800be101a002f8293800be04c2002f80f9800be11d6002f8107800be0c1a002f8260800be08e6002f80e8800be0eb606d0800ec149c003b0495000ec0ab4003b0525000ec10cc003b0297000ec148c003b0491000ec1484003b09d9000ec079c003b0633000ec26f4003b0285000ec095c003b06c1000ec1234003b061d000ec1b5c003b02c1000ec08bc003b071b000ec17ac003b019f000ec0abc0b61) (ReplayFast.packedGroup 4 0x290005c0fb40017007f0005c0ce4001705250005c007c001700730005c009c001702e10005c2034001708a10005c0004001701830005c1484001700c70005c10cc001702dd0005c149c001705230005c0044001709670005c014c001703930005c08ec001709710005c03f4001703e10005c0f9c001701270005c002c0027071b0009c065c0027019f0009c068c002707190009c00340027002d0009c018c0bf50011800d8004611c200118331800460c220011828c800460a2a001182a6800460a12001180078004600760011800480046083e0011821580046147e00118150800460052001181f68004600fe0011819c800460a4a0011800f8004600e6001181d9800460a0a00118406800461142001180008004603060011829080046018e001183ee800460a260011828b8004608660011816e80046052e001184ec8004600ea001180088004e0c66001381f08004e0026001d827480076017e001d80d1800760df2001d838d80076024608a88009c006c002702dd0009c28fc002702a10009c00a4002703ed0009c003c002703b30009c01d4002703e10009c2034002708a10009c007c002708e10009c198c002706110009c1464002705150009c1534002705090009c00ec002700090009c107c002702970009c1414002709d90009c18cc0027042b0009c1494002700730009c009c002702e10009c0004002701830009c1484002700c70009c10cc002700310009c17ec002700630009c00d40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb80ba8002e0132000b80598002e0042000b84ea8002e120e000b83898002e1346000b80798002e01e2000b805c8002e0f02083a8004c0ab40013000b0004c22e4001300090007c02841439000b80218002e078a000b81f18002e00ce03708004c0f7c0013036b0004c24d411650001800f800060fba00018289800060a2e000182d58000600020009800d8002611c200098331800260c220009828c800260a2a000982a6800260a1200098007800260076000980048002e0842000b80058004602d2001180b68184a0017001b0005c2384001706630005c1844001705190005c14540017054d0005c14240017000f0005c00ec001700090005c107c0017042b0005c10a400170a3f0005c0a840017) (ReplayFast.packedGroup 2 0xb80a88002e029e000b80a98002e018e000b81568002e0fba000b82898002e0a2e000b82d58002e0052000b851f8002e0542000b82938002e0a46000b81f78002e0a8a000b81f88002e077e000b81ef8002e1166000b82948002e13ce000b81408002e138e000b800b8002e0f7e000b819b8002e07ca))))
def a22 : List (Nat × Nat) := [(0,0x3880f907903c018009204881f40d8040), (4,0x3880fc07c83c81e00c0050024812208003f01c40c004c02000bc05801c), (5,0xe203e41e40e0060024812208003f01f40f407103701b40a804001d80dc06002f014809804801d), (6,0x55409d04b80f406e02780f807803b01780a804c004), (23,0x7101f20f207082b41480a004c8248122081)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1319 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1319 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1319 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1319 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1319 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1319 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1319 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1319 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1319 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1319 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1319 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1319 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1319 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1319 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1319 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1319 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1319 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1319 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1319 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1319 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1319 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1319 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1319 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1319 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1319 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1319 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1319 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1319 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1319 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1319 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1319 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1319 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1319 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1319 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1319 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1319 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1319 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1319 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1319 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1319 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1319 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1319 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1319 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1319 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1319 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1319 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1319 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1319 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1319 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1319 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1319 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1319 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1319 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1319 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1319 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1319 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1319 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1319 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1319 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1319 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1319 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1319 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1319 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1319 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1319 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1319 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1319 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1319 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1319 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1319 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1319 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1319 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1319 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1319 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1319 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1319 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1319 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1319 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1319 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1319 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1319 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1319 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1319 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1319 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1319 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1319 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1319 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1319 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1319 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1319 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1319 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1319 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1319 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1319 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1319 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1319 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1319 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1319 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1319 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1319 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1319 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1319 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1319 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1319 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1319 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1319 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1319 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1319 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1319 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1319 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1319 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1319 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1319 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1319 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1319 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1319 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1319 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1319 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1319 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1319 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1319 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1319 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1319 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1319 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1319 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1319 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1319 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1319 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1319 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1319 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1319 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1319 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 52, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1319 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8500) : outRef i%2≠0 → outRef i/2<1319 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8500 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8500 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8500 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8500 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8500 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8500 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8500 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8500 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8500 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8500 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8500 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8500 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8500 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8500 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8500 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8500 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8500 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8500 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8500 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8500 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 39, newAt (1280+i.val)<8500 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1319) : newAt i<8500 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
