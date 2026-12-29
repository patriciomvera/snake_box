import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x40410050780fb5049410852e14384e612e847a10383da0e08314bc347292c62dcd03a2d8918c2d9902d49acb6940c917c84e0e8f23f06e6357c6fb1baa11b0e94d8335f8ead0a1c2863a960db360816835ec16735e416635e071c2464278244872305787140e403880bd0210081013f else 0x46795f8866e15984f6133848a10883295b44155057416558341516b75b40f843e0cf825b38e7539d0e7a527615884f2121838e0c956a55aa56b16052e2cb8d2e395712e295f42e3161b2969618231149516345871619491162d55e523548c8555492523c220504421f503940d501943a) else (if page < 3 then 0x76d987569ada7f7059a8b70b1c966f81c6f71e192f64b9c7364b592c71c1be361858606f6985e6f5dbd661759f4668599566419104ed13ba4ed53bb4f0a1ab86a219e8572152850210b83f532758f53294cad63e59021a7867615b854613f84d60fc58a928c4a2d61d4a416205b4d198 else (if page < 4 then 0x363cd493404b90297492c1cdc5920ef031a089df0680adeb9806dcb97185adc554553f550154166bd9ae7edd93f7ed987e509542d50b1d0b4f9d3f84fe53ea4fcd3f773a5cee7989cf17999eb24939246490dc7e454d16945691566fa1ac56b25e3076c193c785993a78459377835876 else 0x188861718245f617d05f317c05ee17b45e3177c5cb13084b112c04a612944a2122848912184851198462114c4521124445110443910d443410c4413103c40b0fec3e00f7d3ab7d994055dfd7535d3d7355cc16ed5b816d45b216bb591162f588561057f15b854394494cc52d74180ebb))) else (if page < 8 then (if page < 6 then 0x27989e427389ba26dc9b626d49b4267c99b265c98d262498325f897a25b49682594964258095f257495c256c958255093d211c83e20d483420ac82a209480a20248001f8c7df1f6c7d21f3c7c91efc7bb1ecc7a31e7879d1e647971e5078f1e307701d4865b194c652192863618d0633 else (if page < 7 then 0x32a4ffb3fc0fc6328cc9c3c64f053254e2a38a0c8d386cc8b3228c8736f0c842cc0b1f2c78b132c48b0c2c04aef2bb8aec2bacaea2ba4acd2b30ac92b08abd2ae0aa82a9caa42a64a952a44a8e2a34a872a18a832a08a8129f8a7c29eca792ce4a732cd0b2429c0af229b4a9d27e09e7 else 0x380ce0237d4df437c8df137b4dec3768dd9375cdd63754dd43748dcb3728dc8371cdc6370cdc136e8db836d8db536d0db336c4dae36b4da13680d99365cd965d58cfa5c08cf25bf8cf15bd566e5999655520547d335147651c4cd251a4cd148c922f48891fb32ed1344420cb1403d00b)) else (if page < 9 then 0x4485120446911644551064415102440510043fd0e8439d0e340250003ffcff83fdcfed3facfe73f98fd73f10fc33f04fc03efcfbe3e80f9f3e70f933e38f8b3ce8f2c3cacf033c08eff3bf4ee53b8cee13b6ced83b58ed43b48ec83b10ebc389ce213880e1a3864e123844e0d3830e07 else (if page < 10 then 0x3c8d3932086b6172827a0970254094424b051c13b03280b387c61e95c816fc5bc96635965658594965159355225485516544947b51d147351bd46e51b14675199464518d45d5171459516122d488121f48752174859214484d20847e51f847d91f547d11f3450113144c112e4491123 else 0x7e420156c6601872cde3e7bcdee26ef9d977c95ea47645e9d6ea991f64458646189854613d83f57950df5c7d71b3ae8eb93ae16cf5b34d8d5ae0d8c508942150816b924a961a585c7361cd55f557c86c5507541c02b92ce2928f6f49648bd39a117735206bf1b10d434770d4143710da)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x878e1e287861df877a1dd87721db876a1d9875803a4b99c06498853340e01902e7d9e160e434c6788bac5e99d3e5ead78a1b64c126bfcd594bc0bff42192ef42292715e15e227885fc1788206b7701f958185dbe7e4e05c751dd6f75ba05f721e0327219bf37e49bf28069f916fc6017 else 0x67999e000dc4d355081e65e54c0254444a14ac4c596534cad4ae4b6e4bc8822879506e74f17a7724daa41674c7b31e8c7231c4c6d16d45a345bd0143d18e304948a6431f967b570d5ef555d6ab5ac56b25a7169b585561457615d716e170c5b316cb5b2804c5c617195dbd76687ae1ea) else (if page < 14 then 0x423437006501a70ae0185679d95b7315bd006b1a39656582164259857b79ed76ffc1d267318816779888652988362619d0675d78e60eddcd65e99775e418a2071406246221ee4ac804846bdb95413c45f707c06a2ec529f407196c64c57a54b1d7aa0da9691879ce382d44a0c2158a66 else (if page < 15 then 0x19c1bc94ab4d4f35401cf4a28d060a70d7135ac70730292703d612e4437928769dc1af675023044782340475eaa60d18fc80b18f96fa4bc2651885b60ac5714aa00ee0a1026e3dec2ba4bb4f090414fd407952f34acc3693044c13303cd07346c1cc07242de4bad2ec0d0434d424108c else 0x156c5495ea5687300d0d456ed5c03f815cb68c1d58759d3db5a696e65590ae75db4dea7580b8249ec34e4bb81db416909157055c75920f995a75170494d4853d20e3255655d959e9616495117140594865710da85929d5c75cd761238d5bf5719d721990c013f7c8fe0a593fa3454ba5))) else (if page < 19 then (if page < 17 then 0x14412b6281dae338e4d8a4a3d28e07a0eb624f87401d5c7753b3d63b6bf167907b8574143dd7e7729d3457284e141ec0855a64f802b982a7515945721488e12f8d17b165d54b49e89e85ab81c856f4bf1339a1ec40d81ef5a3d51b199c5eb55f4033018d5ba704daf36e6d72787bd53c else (if page < 18 then 0x2ff8340037c26b289930f5eb124d7a6d3df459477b2f70ff12f6cbaa28a904a41c10772af1963391d2da024c8933d7553803dced05ab4ad455d88b36a0c1d63bb13fb658453b063c4a04bd0e5c5f00e704bd8e444bd5696414d1895c2d07e2c616903ea49e30db1da787a06935abc229 else 0x59b51643874b8449e5aa53a106d038f885931757585c104b510004171de89431d7947e5c00e1e38b084b3ff445d373c4cd2d08a083414082166c0572cf4b3c6b957b5345d7be068805e0dd83792fed7a466d8ba668ec71e31a0526499502c4998a3106d4a330d44377382835c39bcc04)) else (if page < 20 then 0x498d07d07403314ec02f92359af425b1288392835941e85116bf8bf813f822b670405940dcefb5e8823265a07aa297125605d59d61bace5869f8b22594c55a51ad51a4ae96463a30d11344126f422c6fc495d040239528d22acb6849f42db1528f732951664163cb862c54e13571547f else (if page < 21 then 0x4c559d34c41ae72eb4bfc2e881e02fc13141a04bd64980bf269a1a9345c93f0149cb944f6407614b8b4f4ee53de76050732dc8ab14c8da2a2f809a349a96984ba504e4b359e85608bd3370105f41612cc3eace5a0764b9c22513024c1126948d92390d553012ad47eb5a50bb00c8c8d7 else 0x87d0e4d2e68bc01664baf2f24fe12f48b992ef4bb82ef8bba2edcbb62ee4bd93978e596764ab22efd31648d0bb52980a5f2f5dc9c4c5cbd54c8931a4c4531d2f74ba02f28b532e750742ff4ba12f613e4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x88b93402f4a22e88ba22e88ba22e88ba22e88ba22e3698ba176ea22e3060e6b88ba22e88ba22e88ba22e88ba22e88ba22e2e1e22e4f9e22e88b8c102eb222e5b25f0055a222e88b8ba64cf8b95297cbdc2ea8bdd2e6908f07392f30288ba948f0b9b0284076301533f2e8cbb42facbee else 0x88ba22e88ba22e88ba22e88b9a0c88ba22e88b905388ba22e88ba22e88ba22e88ba22e88ba22e88ba22e2d1a22e480222e303ce6e88ba22e88ba22e073622e88b93192d84bf34d1437a88ba22e88ba22e4c4622e88ba22e2e04ba22f643e56cb622e2e3e22e88b8e5d4c7a22e88ba22e) else (if page < 3 then 0x4f7e22e88b929d2f5a22e394222e88ba22e88ba22e524222e88b9ab988ba22e88b92d339b622e88ba22e45240fa88ba22e88ba22e88b93ec88b8bde4fa222e88ba22e88ba22e88ba22e88b9e6a688222e4968bab88ba22e88ba22e88b99f788b92cc88ba22e88ba22e88b876788ba22e else (if page < 4 then 0x88b8e7888ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b8ba088ba22e88ba22e88ba22e88b919a88ba22e88ba22e88ba22e88ba22e88ba22e88b809a88ba22e88ba22e88ba22e88ba22e2f4e22e88ba22e88b91ec88ba22e88ba22e88ba22e88ba22e88ba22e88b967a else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e2d3222e88ba22e88ba22e88b8dd888ba22e88b8e8388b913a88ba22e2f98b9488b8b9e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b8bf888ba22e))) else (if page < 8 then (if page < 6 then 0x88ba22e88ba22e88ba22e88b840a88ba22e88ba22e88ba22e88b8bbd88ba22e88ba22e88ba22e88ba22e88ba22e49e0b9688ba22e88ba22e304622e88ba22e88ba22e88ba22e88ba22e88ba22e88b8bda2e4e22e88ba22e88ba22e88ba22e2e5c0772f5e22e88ba22e88ba22e88ba22e else (if page < 7 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e306e22e88b8c1388ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e)) else (if page < 9 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b930e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b83ff88ba22e88ba22e714622e88ba22e2f2222e88ba22e88ba22e88ba22e else (if page < 10 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e24ce22e88ba22e88ba22e88ba22e88ba22e88b807888ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e39be22e2f2622e88ba22e88ba22e88ba22e4435a1088ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b930f88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b8ba588ba22e88ba22e88b847788ba22e88ba22e88b95fc88b8b9f88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e2e9e22e88ba22e764e22e88ba22e88ba22e88ba22e88ba22e) else (if page < 14 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else (if page < 15 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e2f6e22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e2f2e22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e))) else (if page < 19 then (if page < 17 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88b8bb588ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else (if page < 18 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e)) else (if page < 20 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else (if page < 21 then 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e else 0x88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e88ba22e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0xc5032811400b8a0550228017140ca055022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020c102080fc0738204101f80f7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612f9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c0169784a7780bc04e00fde03f017809f780bc056027d603b01780af580b405600bec05a02b005eb01780b40572908ce701b80bc04f9c052027003e701b80a404fb80a404e007ce02f014809ef014809c00fb80bc052027be01f00d805ed80ec03e01bec03e01b005f601f00e806eb80dc03e017dc03e017003ee01f00c805e780bc02200fbc03e011007da01d0088036480a4032009920290088026480a4012007,0xbd80ba90b7a0b4b0b1c0aed0abe0aa80a920a7c0a660a500a3a0a240a0e09f8099409650936090808da08ac087e0850082207f407c60798076a075406f0068c062805c4056004fc04e604b8048a045c042e040003d303a5038f03610333030502d802aa027d0250022201f401c7019a016c013f011200e400b7008a005c002e0000) else (0xfe07703380dff81dc0ce057b88586e2141b884bee212db884a6e211fb88447881bc0da051fe06f03380bff81bc0d602ffe07103780bff81c40de04fe206f03380bff81c40de067fe07103781afe81c40da02dfa06d03580b7881b40d602dfa07103681af881a4092029d206702480a7881a40ce029e20690338126c2141b084bec2129b08466c2111c205d02c81470817c0b2051c205f02e81470817c0ba059fe05f02b807ff817c0b601ffe06102f807ff81840be04fc205f02b807ff81840be057c205f02d807ff81840be05bfa06102e8077e81840ba05bc20590248067081640ae049e2061028804788144092011c20510248047881840a2049c20510278047881840a204fe205102781270814409e049a48507881a40a2049c20590288126c812408a009d205902481168812408a009d20510248116c8144092045a204902381173815c092047,0xa480a1a09ec09d609c009aa0994097e09680952092408f608c8089a086c083e081007e207b407860758072a06fc06ce06a00672065c06460630061a060405d605a8057a054c051e04f004c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b4019e01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x7382dc15e0a7b7057829c10f820a104c82470414209d048e0828413a099c1050827c123820a104f82670414209f04eef828413e097a104f8274137b60bb04f826f6c13e09b045dd827c13608bdb05d8274137b609d04d822eec13a09b045dd827c13a09bd705b827c12fae09f04b821edc13e097043eb82dc132097b704c825c10fae09f04c825edc13e09904bcf826412e087cf057824411f9a0ad04e82373415a091046e6827412208dcd04882341170207d0308106040fa071020c081fc0c20418103f81c40830207f03e8106fe17dbf85c6fe161bf8506fe13bbf84befe11fbf8477f81bc0be03ffe077037817ff81ec0be03ffe07b03780fff81ec0de05ffe07b03b817efa171be8586fa141be84eefa12fbe84b6fa11dfa07b0368177f81ec0d603bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aff81dc0ae037,0xa3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9077a074b071c06ed06be068f06600631060205d305a405750546051704e804b9048a045b042c03fd03ce03b803a2038c03760360034a0334031e02f002c2029402660238020a01f401de01c801b2019c018601700142011400e600b8008a005c002e0000) else (if page < 4 then (0x29c04f4a025a3011cf807e7403b3601b9700bc880463c01f1a00d89004fd83ac1b60bb8083e41ee0d9f907b835c16ff20f7073835f741b60cd04efc83641ae099d10678334123dc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e02777037819e0ca063023809da20cd0628237341960c5046f5836c19a0cbcf066832c117d60cf066832f9c1ae0c7043e6831410a045e5066831408baa0cd0628116000c105f02f01700b00506082c414204180830417a04180830417e041c105f8284083820bf05881070417e0bd020e082fc15e09fc105f82dc13f820bf05b82bf0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d5f82ec15609bbe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036f705b829c12f820b10568247041620af048e082c415e0adb105782ac14fd60bb055822fac1760af055dd82bc15608beb05d82b41575e0ad055822eec15e0ad055f382bc14e087,0xc7a0c650c500c3b0c260c110bfc0be70bd20bbd0ba80b930b640b340b050ad60aa70a780a4909f3099d094708f108c2089308640835080607d707a80779074a06f306c4069406640635060605d705a80579054a051b04ec04bd0467041103bb038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7802e80e003a009e402d8090036009e402b809002e009fe02a00f8028009f802a00e0028009f002a00c0028009e402a0090028009db02a006c028009d702a005c028009f802780e001e009e4027809001e009d4027005001c009ff03f012007e03e0043f81e009003f01c0021f80f004801f00e0010fe07002400fc0600087e038012007c0300043c01c00900380180021fc0c804801f8090010fc06402400f80480087803201200700240043801900900300120021e00ba04801c0074010c805d024009003a0087802b812007001700438015c09003000b8021fc0ac04801f8058010f005602400e002c0086402b01200480160043f815009003f00a0021e00a804801c0050010e005402400c00280086402a01200480140043f813c09003f0078021e009e04801c003c010c804f024009001e0087f027012007e00e0043c01300900380060021c00980480180030010cf062830409e045020f14189c5022404103f607bf903cfb81dfd40ebde06fed036f581afa40d3ce067df02fee81776c0b7b2059d702be881473409b8e047bf01fde80f6bc05f5602b,0xcc70c8b0c4f0c130bd70b9b0b5f0b230ae70aab0a6f0a3309f709ae0965091c08d3088a084107f807af0766071d06d4068b064205f905b00567051e04d5048c044303fa03b10368031f02d6028d024401fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 8 then (if page < 6 then (0x1f80f004e01f00e001cf004e01cc0e001cf006702700e004e00e7f032013807e0240073201380730240073c019009c0380120039c00c804e018009001cce064027009c04800e7f02e813807e01d0073c017409c03800e8039900ba04e012007401cf005b02700e003600e6402d813804801b0073f815c09c03f00b8039e00ae04e01c005c01cc8057027009002e00e7802b013807001600732015809c02400b00396c0ac04e00d805801cae056027005c02c00e7f02a013807e0140073f015009c03e00a00395009c03980a0039e00a804e01c005001ce005402700c002800e6402a01380480140072b815009c01700a0039fc09e04e01f803c01cfe07e02600fc07c00c7f02600fc07300c7f03c013007e0380063f01e009803e01c0031fc0e004c01f80c0018fc07002600f806000c7803801300700300063f819009803f0120031f80c804c01f0090018ce064026009c04800c7f02e813007e01d0063c017409803800e8031900ba04c0120074018fe05b02600fc03600c7802d813007001b0062e816c09801d00d8031fc0ae04c01f805c018f005702600e002e00c5b02b81300360170062d815809801b00b0031fc0a804c01f8050018fc05402600f802800c7802a013007001400638015009803000a0031900a804c0120050018ba054026007402800c5702a013002e0140063c013c0980380078031e009c04c01c0038018fe07e01f80f8013fe07801f80e0013fc07801f00e0013f007001c00c0013fc06401f0090013f006401c0090013e00640180090013,0x11b11168112c10e3109a105e10150fcc0f830f3a0ef10ea80e5f0e160dcd0d840d3b0cf20ca90c600c170bce0b850b490b000ab70a6e0a2509dc09930957090e08c5087c083307ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031102c8027f023601ed01a40168012c00f000b40078003c0000) else (if page < 7 then (0xfc05701f005c023f0057028c0e002ee0057028c0c002ec8057028c09002ec8057012005c023fe05601f8058023ce056028c09c02cc8056028c09002cc80560120058023fe054028c0fc028fc054028c0f8028fc05401f0050023f0054028c0e0028f005401c0050023e00540180050023c80540120050023ae054028c05c028ae05400b8050023fe07e02780fc07c00f7f03c013c07e038007bf01e009e03e01c003dfc0e004f01f80c001efc07002780f806000f78038013c070030007bc019c09e038013803dfc0c804f01f809001efc06402780f804800f6402780e604800f78032013c070024007b8019009e030012003d9c0c804f013809001ef005d02780e003a00f7002e813c06001d007b2017409e02400e803dfc0b604f01f806c01ef005b02780e003600f6402d813c04801b007bc015c09e03800b803dc00ae04f018005c01ec8057027809002e00f7f02b013c07e016007bc015809e03800b003d900ac04f012005801eb6056027806c02c00f5702b013c02e016007bf815009e03f00a003df80a804f01f005001ea804f01cc05001ef005402780e002800f7002a013c060014007b2015009e02400a003d740a804f00e805001eb6054027806c02800f5702a013c02e014007bf814609e03f007bf813c07e011807bf014609e03e007bc014609e038007bc013c070011807b2014609e024007b2013c048011807ab014609e016007bf81f809c03f01f0039fc0f004e01f80e001c,0x10d41098105c10200fe40fa80f6c0f300ef40eb80e7c0e400e040dc80d8c0d500d140cd80c9c0c530c0a0bc10b780b2f0ae60a9d0a540a0b09cf0986093d08f408ab0862081907d00787073e06f506ac0663061a05d10588053f04f604ad0464042803df0396034d030402bb0272023601fa01be01820146010a00ce009200490000) else (0x3c019c0a80380138051c00ce054018009c028fe06402a00fc0480147e032015007c02400a32015007302400a3c01900a80380120051c00c80540180090028ce06402a009c0480147f02e815007e01d00a3f01740a803e00e8051740a803980e8051e00ba05401c0074028e005d02a00c003a0146702e815004e01d00a3201740a802400e8051fc0b605401f806c028fc05b02a00f80360145b02a00e60360147802d815007001b00a38016c0a803000d8051900b6054012006c028ba05b02a00740360147f02b815007e01700a3f015c0a803e00b80515c0a803980b8051e00ae05401c005c028e005702a00c002e0146702b815004e01700a32015c0a802400b8051740ae05400e805c028b605702a006c02e0147f02b015007e01600a3f01580a803e00b0051900ac0540120058028ba05602a007402c0145b02b015003601600a3f81f80a303f01f3f81f807e03e008ff81e00a303f01c3f81e007e038008ff01e00a303e01c3f01e007c038008fc01460730387f038014607e0307e038014607c0307803801460700307f032014607e0247e032014607c0247e03200f8048011e4028c0e6048f0064028c0e0048f006401c0090023e0064028c0c0048e00640180090023fe05d028c0fc03afc05d028c0f803af005d028c0e003ac805d028c09003ac805d0120074023f005b028c0e0036c805b028c090036c805b012006c023fe057028c0fc02efc057028c0f802e,0x1086103d0ff40fab0f620f260edd0e940e4b0e020db90d7d0d340ceb0ca20c590c100bc70b8b0b420af90ab00a670a1e09d509990950090708be0875082c07e3079a0751070806bf0676063a05fe05c20586054a050e04df04a30467042b03ef03b303770348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 9 then (0x7002d80e606001b78038016c07003000dbf819c0b603f013806de00ce05b01c009c036e006702d80c004e01b7f032016c07e02400dbf01900b603e012006d900b6039812006de00c805b01c0090036e006402d80c004801b67032016c04e02400dbc01740b603800e806dc00ba05b0180074036c805d02d809003a01b7f03f015c07e03e00bbf815c07e03980bbf015c07c03980bbf81e00ae03f01c005df80f005701f00e002efe07002b80fc0600177e038015c07c03000bb8015c07303000bbc01c00ae038018005de00ce05701c009c02efe06402b80fc0480177e032015c07c02400bb2015c07302400bbc01900ae038012005dc00c8057018009002ece06402b809c0480177802e815c07001d00bb801740ae03000e805d900ba057012007402efe05b02b80fc0360177002d815c06001b00bb2016c0ae02400d805dfc0fc05601f80f802cfe07802b00fc0700167e03c015807c03800b3f81900ac03f0120059f80c805601f009002cf006402b00e004801667032015804e02400b3c01740ac03800e80599c0ba056013807402cc805d02b009003a0167f02d815807e01b00b3c016c0ac03800d80599c0b6056013806c02cc805b02b00900360165d02d815803a01b00b3f815c0ac03f00b8059e00ae05601c005c02cb605702b006c02e0167f03f015007e03e00a3f815007e03980a3f015007c03980a3f81e00a803f01c0051f80f005401f00e0028fe07002a00fc0600147e038015007c03000a38015007303000a3c01c00a80380180051fc0ce05401f809c028,0x11cb118f114610fd10b4106b10220fd90f9d0f540f0b0ec20e790e300de70d9e0d620d260cdd0c940c4b0c020bc60b7d0b340aeb0aa20a660a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05d6058d054404fb04b20469042003d7038e034502fc02b3026a022e01f201a90160011700ce009200490000) else (if page < 10 then (0x290128016d01480967011f4032015d804eb00d802f600f005d600d005ec01a00bf006802ee00f003dc0120078a009002f002f40396eec36cff03f00fc07c039ff03f01e007e03e01c3f01e007c03981c3f81f80e003f01f00c1fc0e003f01cc0c1f80e003e01cc0c1fc0f007001f80e0060fc07803800f80700307803800e60700307f03c019c07e038013bf01e00ce03e01c009dfc0e006701f80c004ef007003380e00600277f03f019007e03e0123f819007e0398123f019007c0398123f81e00c803f01c0091f80f006401f00e0048f006401cc0e0048fe07003200fc0600247e038019007c0300123801900730300123c01c00c80380180091fc0ce06401f809c048fc06703200f804e02478033819007002701238019c0c80300138091fc0fc05d01f80f803afe07802e80fc07001d7e03c017407c03800ebc017407303800ebf81c00ba03f0180075f80e005d01f00c003ae005d01cc0c003af007002e80e006001d78033817407002700ebf81900ba03f0120075f80c805d01f009003ac805d01cc09003af006402e80e004801d70032017406002400eb381900ba0270120075fc0fc05b01f80f8036fe07802d80fc07001b7e03c016c07c03800dbc016c07303800dbf81c00b603f018006df80e005b01f00c0036,0xec60ea60e860e730e540e420e220e030de30dc40da60d870d680d470d370d1f0d070ccb0c820c460bfd0bc10b850b3c0af30ab70a6e0a2509dc0993094a090e08d208890840080407bb0772073606ed06a4065b061205c90580053704ee04b20469042003e4039b0352030902c00284023b01f201a90160011700ce009200490000) else (0x6c835c18fbe0d906bf903681ac0d40496d835f0417a09dc105e82b70417a0bbf906082e7d412bea0a5f505efa82cecc14b760b7059ce826412b5608f045cd82341178e097043d3825c10f4e08f043cb823c10f1e089043fd03a8157980cfd81cfb81cfd81ac057bc0d602bda06b015fb03681af781b40d7bc0ce027ee06f033e9033809fa819408bb40ca045d2065022f3033df02d806fd81740b77c0ba05bee05700bdf02b805fb817c0afdc0b2057aa04500add02a8116c815408b4403201500980480228013e810407b0407a01d8203d016c101e80ee080e4033040720298203901bf5012ca015f402be8097a80e73012f2033ec06e033,0x7c307a1077f0743072e070c06ea06c806a60691067c06670652063d061b05f905d705b505930571054f052d050b04ea04d604c204ae048d046c044b042a040903e803c703a6038503640343032f030e02ed02cc02ab028a026902480227020601e5018e016d014c012b010a00e900c800a700930080006d005a0046003300200000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x6b0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004bf02000fe07a03b013c07db80c104e82681337e04001fc0fa06e02f00f80774004001c408203e01e00e0040011bf01fc0fa07a038817807c02f8801c40c2029010004401c008a001c40c204101f00f0052020ee05d82c015e0a60477303581900c70434001840bc05802800f804001f00d003bb817c0b0057829811dc40dc06c03081780b005002080b40415e0a2049024411e084f2077839019e0af0516782bc1440920478212ec14409f04d82181091e02f00f804001f00d005ac008003081780b805001079037c1a80cf04f824a5c06e01f00c005e02a0135f80fe07a03b01c40dc06101f4001fc0f407603081780b005001f0082e007d03a81c40dc05d02800c2fc08003f81e80ec05e01f5c010007103601a00a0030c105d8104077440920450218109f60eb055f783ac157de0eb065f683ac157de0ed075fb839c14fee0e7063fb83bc1cfd20e7053f4839c18fde0e9073f903a81cc0e405175828f9c147d60e7df06d826fec1be0dbdd06d826fdc1ae097f706b831f7c1ae097f706f835f7c1ae0c7d906b825fdc1b20d7,0xdb70d9f0d870d6f0d570d3f0d270d0f0cf70cdf0cc70caf0c700c190bdd0b790b080aa40a4009dc0993095708da0891081507cc0783073a06f1069a064305fa05a3053f04c2045e040703b0038103450323030102df02bd029b027902570235021301f101cf0193017e016901540132011000ee00cc00aa00880066004400220000) else (0x7702f81600af055023bb817c0af055029811d5500140060024600c204901c0064028011ee06f033c19a0c6047013b601900c105402741320900420023401900b005402801300910460212c008003081780b804902280838019c06a03301900c004ee004801a80cc0640300042f808003e81d00d805c01e7e03901bc0d4066032013805c022dc05e02741320910464b80dc03e01800bc0477c04001f40f407103280f2fc08003f81f40dc05e01d807efc08003f81cc0dc03ee407002600d40660320180031bb0d5f0007d03d01d00e206e03601a0078030f2076839819a0ad0516782881240910478213f01c00dd06d03501399a0c1056828c123c80d406603201680ac054011004ade07203501980c8022b681c80d4066032008a8a07203501980c80229581c80d4066032008a2e07203501980c8022bb81c80b405602a004a1e07202d01580a8012c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eae9169c14409e011007ae8169c144022e046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ba01c541d40e6035019b9f1c541cc066e58717073019b961c0c1c8064e2c6ed0720193811b641b405add86c306d016b6d1ac41a8054db06af06a0152bf1554124012eac74107801c3ab1cb41d406ae8071707501ab9f1c541d406aaa808a0420028009da8e820f203975707901cbb583f80fddac1f807ce286ede046db,0x1083103a0ff10fbf0f680f120ea20e320dce0d780d220ccb0c5c0c130bc90b720b0e0ac40a610a4909cc0983093a08f108b5084607fc07b20768071e06d4068a0640060e05dc05aa0578054604fa04c80496044a041803e6039a03680336030402d202a0026e023c020a01d801a601740142011000d1009f007a0055003000180000)) else (if page < 14 then (0x17004001c40dc06c02800c25c06e01f00c005e02a0074400a0030010004401c0088c016007002000c80500111c02e00f004001d00a003220050018008002200c0047703041760af056823b7017809d04d0250119fc0bf05d02d815c09ef606f03601ae0c604b4600b002000c8058011e00e00688338190090bc05002741340940466702b813c08f045021b2815409a0470230117d80dc068033419408c8003e41ec0f407402e2000f907b03a01b00b8e006c83581a80c804c4a00d00300148098011bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023b401600a00488238111a00b0050024411c08cd0058028012208c0446c02e014009904a02237817c0a004f825811dbc0be050027c13408ec8054026012008904263029812c08e044021fc01d20e60720320151d80bc05802b415408cec05e02c015a0a404656027012008d04502136018209d04c82223007502c0080032008aa801f008803c0097e04001fc0f406102b80f806fd00e077c04001f40e605c01e72035019006e0290138048014004e282dc06fb00b8050026412c094e806ed03881bc0c802fb604800d80210006082f816009d04cd54017807c01e004a001fc0c204101e00e006002f01071417603beac7030b802000e206c028011406002ff506e028013a08cee05f02c015e09b045d1027c1240910478213f019009c024010407b9e0a204f824811e0849700f806e03001780a805200ee806ed03501980c9c08d632e03700f806e03001780a80536004001840b004f024808003f69813801cb4c09800c5d0051027804401e,0x123d11e6118f113810e1108a10330fea0fa10f580f0f0ec50e7c0e330dea0da10d580d0e0cc40c7b0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07ae0764072506c106a9065f05f005cd05840538050904bf0480040f03ec036c033002e7029e0255020c01a80169015100ed00890064003f0000) else (if page < 15 then (0x23005801b808003e01900a7141820b705902bc14c096be02000fa06c0308154079280340194070030014809a5007103280e00600290134a006e03001680a404c008be02000fa07403881ac0772802480e0060029013009220049018008002200e0065fc0ec06e034019c08c026a081d80dc068033811804d4103b01780b0057023005ac007f03881840b004f0105f80fe07d03b017808203bb801fc0fa07102800bc05b7e03f81d80e206102780faf808003e81e80b8033be01fc0fa07103280ef7019a0c104e82681231802c010403a0190046f030416e09f04c823a3405a01d007803600abb01e00ee06602b00da5406a01d00b005600a8b015806c01800b801bf81ee0e606b02db9815c0a8053821b6817409c04d822bf81f80fb075036b6813c09c04d822b2018e0a704bc001fc0f406e02f010407c03c01c00c0041a00c8062830414009804b824411c08c8f017807c037010007c034019e283c81cc0cd05782ac124086a001fc0c204101e00dc060011be02000fa07a02a81140791c03e818408a02000e80165c06e01f00c005e026005c700b803c010007402800bbe01f40f4074038818405b1c03e818404001d00a0032fc07f03d01d80e205e01f5b00f806d035019009802c87013803c010007802800d6e03801bc0d406602700ba9006802c01400920460045f810007f03d01d80dc03ebe02000fa07a03a01700792e03700f806002f013003ac008003081780b005001058010006102f01700b0020b002000c205c02c01400412803400e006002901300925806c01e00c005a02a0124a00d003801800a40480089400e006002901300900112c03600f006002d0120032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680185c010007103701a00a0030,0x151a14c3146c141513be1367131012b91262120b11b4115d110610af105810010faa0f600f160ecd0e830e3a0df00da60d5c0d120cd60c9a0c5e0c220be60bb70b2d0ab00a4c09e80984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x4a00ce04901b80c00520119401a009203001480980235e0a204f824811e084e060e403901a80cc064e046af32e85801a80c804001f40c205e02a014008a0209d02e80fe05d02d80f807803b01976a03901a80cc06402d01580a9ac40b405602a57028813c09203f81840be0540176b103f81840be054fe07e03e4146090fc07803041600ad051ff03f01820be05d828fb81820af0518238083abc1fc0a303881bc0c9d00e2a0a303f81c40dfc08d5e06102f815009f4609e026012003dd041fc0a303f54028c0980480147b02f81700b7051f0235783800be05a02a007f811abc2f80fc04001fc0fa07403081580771e03f818407c02000f806801d7e04001fc0e605e01f4a00e206501c00c0052008e8071505181c40de02fd5c170067032015c08003881a0061bb00b405602a6b106b81680a9d001c006a03301900c18d816c0ae01b00bb8a03900c97ec16c036c6e0ba01d65f0640122fc02b00597e0150028d5c0ce0276c206a01536d83800c1b6c1b405acb80ba01d63405b00db1a02b805da18190048d620d606a01580a97e81580a801600a38b03901c00640307f03c017c0b0057828f81828fa083f014607c8f01840ae03e01b808003e01ae046af02d01580a9c08d5e0d702d0153a01bb4147bb0027c08d5e16006a02000fa06102f01500a0049022808358033815c04e01771427407a01f00f007603700d57e06c03141700a004c8250017c406081065007103380dc0600290125000fa07102080f8052020,0x111f10c8107110280fdc0f280eb70e510e1f0daf0d700d340ceb0ca20c590c0d0bc10b750b390b070acb0a8f0a3609a9094508fb08a4085807e507b30781073506f606d106ac06870662063d061805f305ce05a90584055f053a051504f004b10472043303ea03d203a0033c02fd02be0299028101da019b013700d100ae00570000)))) else (if page < 19 then (if page < 17 then (0xaa807d0388184078030016809004001d008df00fa07a03a01b00c203cba00a204e0073e41e40da06a02dc14009904a024a5c07103700f806e02f01500a71a02b8150037013f5638185f01e007f03e81bc077d58e0617c03f81f40e206f01dd540138034014009c680ae05600ec0577401820a2050824803c01cba40c1051028403c01c00c5d0060828814209200e0062e803041440a104900780318d01820b101700b358033814409e04901fc0c205ffe07903c019a0be05e02ec16e0b005782b414409f0496b10700182aa00a402200a004dc0100071037019c092030008d5403e81b00c205001e00c005a02401000740239a0bc05802b41540a48003e41e80f007203601900b80547903981c80cd05d82c015a0a405170235781fc0c205f02a7001f40e206102480e004001d00c8047ab1c0c2e007f03e81c40c805002480c3901900b405602a01300900450090013ab1c0c0fe0710378193a01bb40fa06d03300b78a0f004f01c009804800f5540880140092030010007c02200cd6065d0e28130091ab838a04c0245d005102600311e07f038019007e02d015009003e01b808003e01ae046af0bf05f02c010007e03e41c00b804001fc0fa03e01e00ec06e020d5e17e07901fc0fa07103201780b405402080f8076037bf03f810007f03e81b80c005a02a013807c03b01b8078025f20f207203781a80d0067833416e0af051027c12404ee046af0be038010007f03e81680ac03baaa0f207802881380920380073b51abc0fa071036819a5003801800a4046008ed45a705101680ac054bf05f02c010007e03e417008003f81f40c205b01f00f0076020ed405a02b0150047cf8ddb7e04001fc0fa06e02f00ec05f5500920110050027b51abc0d40660327e03380f806a033019009d0006102f01600a0038010006402c0149b02d807c03801b8098027d00dda07f037819009fabc1e407203501980c8022005001800955005e01100780135783800c005a02b01536c19a0bb0500274133f20f206d0364132092cd05d828013e09d04a70235781cfb51c0fb81bc0d0067832810e04e,0x17f01763170c16da166a160615c7156114fb14bc147d142413cb1372131912da127411c3119e115f10fb106110180fa70f370eeb0e6e0dee0d720d260cda0c830c100bd10b9f0b6d0ac809e0092c086d07bc073c06d6068a064005f4052804e904d1046d042e03ef0399031c02c5027901f901ba016e012500dc0093006e00560000) else (if page < 18 then (0xfe07603881840b004f01f00823c05e01d808003e0160074a007003001480980220059600ec06002d0120044017fc0fa07603080ec03e01dfe06702e815c04e02080ff601900b8054028013209404802136c17c0bc05d82c815403ae284001f20e706c02f81700b70597141e40de06d834019e0cd06082bc144092020fc83d41e40e406682f81780b805b82c015e0ad05100da800b605402600fa07102080f806002000c7141f80f907803341820ac0300104060020fe078038017c0b0051818005dc508003f01f20f0066830415806002080c0041c508003f81f80f9078038019a0c1030012008203e01800b4041d58e066af07f03800fe07d03881b00c804f02080f80700300100077a003800fe06f032018005fd58d5e0fe072038010007f03e81c40c806002a013c09203e0185c010007103701b009204501870030417e0af03000d803db80c104e82641197009403c010007d038812408a04101c00c005a029e8017e07f038010007f03e81900c005402780fb76155023811803e815009203c01c008003e01d00c8013c015008003881b809204502080f80780300148080033d58e0617007802000fe07d038814008a04101800b7c81c80de068033c19a0be05802bc144092042013a5806c02280f006002d002df82e00f206702b012008003f81f40e2064027012407c03001673e38a81a80cdfc0fc06082f815c0a304f010407e01ee800e003881bc0c8060027f801f40e2050024810406002d0148066000c105f02e016009d048f801f40e2050024810406002d0148023f01740ac02080f4059c507c83cc083b80bc050027413208cb002000c205e02c0124040011dc05001f00c005e026010004401c008ce06402400e20610288042fc0f0070027810007f03981c007d28079033c17c0af05502881240840388194070030014f9039019e0be05782a814c0a20490212e00f004001c40dc0610248104053d5cd0e17e079033810007f01f756381955025812803881a80cc03c01c00c005a029bf03c019c08003f81cc0e003efe06702b80fc07103781a80c9d00dda07f037819005f7e04001fc0e206702f00f806fac41e0070b802000e206e0338184092030f2078028813c09203801a80cc06400f6b103501980c97c057027010007d039818407802ef2078028813809203801a80cc06400e4b80e206e01f00dc05e0290076382b81500a7eae6b18003e81d00d805c01e00e006402400a75638181f40e206d03355404801c40c203801800a404c024010004401c00a,0x1ca01c3e1be71b901b391ae41a8e1a1e19c8195718bf180e178316f8169515fd1531145613fd132f12cb12751239119410fa10460f950eee0e4a0df30d270cf50c780c1f0ba20b4b0ace0a850a550a0c09a8092c08d6086507b3073606c5065f05b8055404f104a50441041c03b8033b03090298021b01b70188017000f300a70000) else (0x55507f038014407e0307c835c1760b704f80dafd169c1e00a803800a3811abc0c205f02a007ef807f03e81840aa03bfc078030415a0a3048cb00fa06501800b40551802c010403a01900b4a00d003701780b40531c02e010403a01a00cc6c16403a01b00cc045cfc1fc0fc03f01f39f83f81e007e03874107802400e0010ba409c048007002174813c09000f0042e9027813001e00c5d204f027003c01cba409c04c007003169c1f80c803e01239f83f01e007c03874107802a00e0028aaa0fe05401f80517401f809803e0063a083c015c0700175d0057024005c010b4e0b605400d80517401440900085d0051027803d74014409c00e703011d0417407f03901780a803c01d80dc04402000f8068024004bf03f810007f03e81b80c805e02a00f806e0220096b12aa04781a805e02a00f804001f00e8038009e40de06a033c17c0a2050027c13208e042007bc81bc0db066828813e09d04c824811c08400f7903901ac0d406403141780a004f8274128092ee068033417c0b0057828814009204882125e08003881b809204501c00c0052024f206a033c1820be051027c13a09204255408802100a004f02280c004001100455409701b80ce03e01d80c005e00e0024001f40e807103580f8076030017803a000fe07103381780a003e01800bc01d0007d03d01d00c205c02c0140078020de06b82f81760a2050027c11c084d006682c01440a004c824812208eba04001e808203b01b80c0054020d4067830417c09f04b02481236004001f40c2057010007402ff80f007703781a80c805601158010007f030816009201f008df810007f03b01b80d603e01ddf810007f03e819c076037017df810007f03e81d80dc03e01dd800fa07103081600a002000ed240d005801800a404001900458010007d03081780b002000ec780bc03e01d808003e01d0074b80e206b01f00ec06002f00772038015006a03301900c00289701b806e03001780a403e00eb802000e206e0280124082029b002000fe06102c013c092020,0x171b16cf1686163a15ee15a4155b151114c7147d143313e913aa136b132c12ed12ae126f123011f111b21173113410f510b6107710380ff90fc70f950f630f4b0e8c0de70d4d0cb60c1f0b880afe0a800a030983090308860809078c071c06ac063c05d90575051304af044b03e70383031f02bb025701f3018f012c00c800640000))) else (if page < 20 then (0x7030bf05f01e407f03e81c40bc03e01df5638185c010007d03881b80a00490184d82500b603b00f806e03001480980114104001c40dc04902280c004001100770231a85f817407f03e81b80c2054020dc025008003881b00ca038014804401bfc0c205502080dc06002000e806bc81a80cf05f02bc14009f04d024ab014409c04901a80cc0640160073ab1c0c2f807f03e81d00e206601dd5404001c40ca05001e00e005a0298882000fe06e02b80f804001f00776a35785c010007d038813c0920308003e81e80c202d012808003a011e283e41d60d405d82dc15a09f0494001f40e806102f016c0a003b01070235784600c205a01b80a4032011aa812801c00c00520260120044015ee0e006a02f814009f04b024811d55025c06e01f00bc05a0290070012fc0fe04001fc0fa07603580ec05fea0ec06e030415a09d0460104059dc0e705f02ec1600af0490238109c00da06402600b805802b0057903581a80cd05d828013a08cf205602600d406603200b00317c078038010007d03981c003b7c04001fc0fa06502280f007755023005801b808003200a00479035019e0be050027c13408e9b02d808203b01b809802d7004001c40ce05001780a7c81ac0cd05d828013a091aaa0f2078027812407000f55507903c01c009203801825007102480dc05e029008f803200e006a0330190091e00ce03801a80cc0640275f00fe07d03a01c40d603cfe07001f80d406603201825c07f03380dc06002f0154a00d003701800bc05202494012406e03001780a40497e03f81f40dc05e02080eee007d03881b80d005001871426c07602080ec06e016be01fc0fa06102a80f00777003f81c40d806802080be3c07f02b80dc04001f00d5f010007f03e81d00d803b94019c09203001480900337e04001fc0f405701b807ef808003e81d00c205b01dcb00d804101780b404800c8003881b80920290130046e007d03881a00a0041016df010007d036015403b5541f80e004901f00c1e00ce06401840a2011d5e0e003f817c0a801faaa0e005102780c001eaaa0e005402880c0028d6206a03301900b4054aaa0fe06402480fc048,0x186717e7176716e9166b15eb156d14fe148e141e13ab133812c7125411e4117311031090101d0fad0f3a0ec90e590de90d870d240cc10c5d0bf90b930b300ad90a820a2c09d3097a092308cd0877082007ca0773071c06c5066e061705c00569051204bb0464040d03b6035f030802b2025b021101c5017c013000e40098004c0000) else (if page < 21 then (0x1fc0fc05d02b80f804101fed830417c0b704f826411dfc0e005d02b80fc06002080ff8a0f9079033417c0bb05b82b414409f04b024bc81740ae04e01fc0fa07103201840b004901d00c005c020fe06402a013807e03e81c40c2058028012008203e0107801f40e206e030812408203e0148083f81e00ba05602a013c07d038814009204101f80c0011fc0c805d02b815009e03e81d80e2061024010407c03a0107f03f015c09e03e010407ffc0ae05602a014409e04e02480fa07103081600a804902080fc07803001000680295c0ac054028813c09203f81f40e206102c015009204101f80c00414104001fc0fa07603a01c40c205101f00eff81900ae05602a00fc07d038812008203e01d80836c19a0c104e82641230006082f81700ad0500246000f907403641ae0be05c02dc06db60c105f02f01760b20550107e81c409204101f00c005202601000478015c0a803e81d00e206b030010407c03b0180098041b60c105f02f01760b2056822c083c40d4064030816009204101f00f006c0300148080022004fe06402b015009c04901f80fa07103081200780300100046000fe07d03b01840b005001f00ec04001ffe07e038010207c0388107e41ee0cd06082f81760b70578288124041eb06683041600af0568293f81f80f006402e81580a804f02400e204101f80c3f81f80ba03e010407e01ffe07802b015009e04801f80fa071024810406001efe05d02b813c04101fc001e00db066830417c0ae0540274132090fc07c83c01c20c102080c0041fc0ae04f02700fc04101f8073f815c09e03f010407e03bed46af03f81c40de064d6217e04001fc0fa06e03201780ae03ed5e0fe03881bc0c802ffc05d02700f804101ef703ac1820be05782b411dc541fc0fc03e01c40de04fa002d815009803e81c408203e0180083f8150071037819005e028e7c71503f81bc05fc541fc0fc03e01c40de02ffc05602700f804101ef142000fe07c83c01c80d806a02f81700ae056828812407002080fc05d4105b01fc0e206701f00e006e030014f6a35784a00e206a01c00c005e0290045001f80c805602000e204802080f806002901054026010006802c012408203e01e00c005202000cff032017409e024010407ffc0c805d02b809004101fff032015c04802080fc077c507c83c81a80be05e02ec16e0ae056027c12408a01d7c83dc1e40e406a02f81780bb05b82bc14409201d4001fc0dc05e02080f807603801800bc04001f0077f032015c09e024010407ff20f5079039019a0be05e02e01600af056828813c03a01b007bf815c09e04c010407e018e060f007303900e00660327f03881840b004f02080f00700300178082400dc05001f00dc05e029010006402200ed6207f030817c082037018008003a01a,0x1f891f331edd1e7a1de21d241c731bf61b451a871a311925184d17c2171e16d5167e160d15aa152e147d140d13501292120811b2112810d2102e0fd80f340eeb0e600dfd0d9a0d440cf80c780c2c0be30b8d0b340ab60a600a2109c8097f0899081b079b0703065f060905b3055d04ab04070363030d024201ec0193010a00800000) else (0x76a35807142000fc07903c01900c506082f81700b605702a013c09204001fc0f8071030816009804502080f80700370180083a01bb42820b604001fc0e205e01f00e006e03001780a68010007e03201820be05c0244100071024010407c03801800a4041fc0f207803341900c105b02b815009e04901fc0fa071030816008203e01b80c00417e0b003f810007f03e81b80c806102f016008a03e01b8088040012e285f82f816007903341900c1057027810007f03e81c40c205802400f805c020b004b81e00c505702a013c09203f81f40e206102c012408a04101f00c00415c09e04901fc0c205f02a00ba000fe07e03e41e00cd064030417c0b605702a013c09203f81c40c005802080f80600208003c81c80e006082f81700b605702b415007f03e81c40c0058024810407c03701800a40410007f03f01f20f006683201820be05b02b815009203f81c40b004101f00d8060020f2078031416c0ae05401fc0fa071030816009204502080f806c0300104001f80f907803341900c105f02d815c0a804f81fc0e206002080f806c0300107903341900c105d82d815c0a805101fc0fa07103081780b004101f00d8060020f206282d815007f03e81c40c205e02c012408a04101f00d8060020c805b02b815007f03e81c40c205e02c010407c03b01b00c0041f80f2070032018a0b605702a013c07f038818008a04101f00d80600208003f81f80f9078036419a0c806082f8150092038810407e0300107f03c01820ba05882bc0fc07d038812408203a01800a7f81e00c105b02c415e07e03e81c409204101b00c0053b20d705f028013e08efe07803041620af05402780fc07d038812408203000f7f03f01e00c806082ec16c0af054028813c09204202000fc07103081600820360180083f81740b604f01f808203ff207003641a80c805f02f01760af051028013e09204200ebf01e40c806282e816c08003f81c40c205802280e806c0300107e03c81900c505b027810007f03881840b004501b00c004001efe07e03e41e00cd06082f816c0af049018008203a01b00c004001e8003f81e40f006683201820be05c02d815c0a8051027012407e03e81c40c205802080fc060020e006c835019a0c806082f817609f04eff02e816c0ae03f010407ff80f2064031416c0ae04001fc0e206102c011408203f0180083f816c0ae04f010407f6c0ae04f01fc08203ffe07002d815c06002080ff1b02d815c07f02080fe000fe07e03e41e00d906683201820be05b82a012407102080c0041d58d5e0f006a01fc0fa07703881900c2054024811408203e0148082800fc06402e815c0ac05401fc0fa071024010407c03001076a0b0028813808003e81c40c205a02c01500a002000ff9038015c09003f81f40e2064030014009204101f00c0052020fe07e03c01900c105d02c415009e038810407e030fe07003201740ae05401f40ec071030012008203e0107d03881b80a004902080f80520208003f81f80f9078036c19a0c806082f816e0a8051027c132092038816008203f0180083e41c80db06082f81760b7051027c12c041,0x234321b220fe20251f191e401d401c4d1bea1ad019a9189c17b716b715b814e014151330125711a610f510ac0ffb0ee20e8c0dce0d030c380b600a2c09af0959088e084507fc07a6075a068105a604e70433036802c4021301a4008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1390 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8692 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000011005000000000122414041004004000190020002010010224181000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8693 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8693 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8693 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8693 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8693 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8693 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8693 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8693 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8693 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8693 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8693 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8693 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8693 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8693 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8693 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8693 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8693 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8693 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8693 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8693 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8693 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 46, refAt (1344+i.val)<8693 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1390) : refAt i<8693 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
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
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8693, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1390) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8693, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1390
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36382fc80d8e0bea036382f880d8e0bda036380c080d8e04ea0363803080d8e119a0363807c80d8e12a20363848180d8e02f6036380508097a04eb0511013ac142404eb050b013ac146c04eb086b013ac219c04eb0005013ac1dfc04eb002903884060601c2018080c2c15c4030b057500c2c0644030b01c100c2c080c030b08e500c2c04f4030b078500c2c08bc030b022d00c2c071c030b01c500c2c082c030b08b500c2c1474030b047700c2c1444030b006100c2c01ac030b00f900c2c0464030b013300c2c061404eb083d013ac0fcc04eb04b5013ac196c04eb0a21013ac182404eb0631013ac220c04eb027501b1c1c0c06c7021b01b1c14dc06c707f901b1c26cc06c7010301b1c088c06c7072101b1c08940dbd0275825a809d60c12027583d2809d610ba02758072809d6030202758439809d60c5602758454809d60306048e80c2c04f4030b051d00c2c1444030b006100c2c04cc030b00f900c2c080c030b019100c2c2394030b078500c2c08bc030b022d00c2c071c030b01c500c2c01d4030b007700c2c061404eb07b5013ac0d8c04eb0275023fc101408ff05f1023fc182408ff05f5023fc17e408ff05fd023fc196c08ff08db023fc18c408ff03fd023fc212c08ff0847023fc083408ff093f023fc085c1191018583c280616045a018581178061600ee0185809e806160a3a018582888061600c20185807c80616038e018580e2806161442018580c080616150a018584668061611b2018580508061601ae018583368061602f6065c80c0c06440303022100c0c0394030300df00c0c19bc030305cb00c0c19fc03030a3100c0c174c0303018500c0c166c0303018102d9411de027a047783c2811de045e04778116811de038e047780e2811de0f5204778236811de07b20477823f811de0bea0477803a811de00ee047783c0811de0c12047782fc811de01f2047782fe811de0cb60477846d811de0c620477823b81496108e05258311814960b9a052582e58149611b2052585188149601ae061280b3c04f402cf0ab900b3c2a4c02cf021100b3c1e1402cf022f00b3c08b402cf01c700b3c070c02cf020b00b3c28fc02cf08b500b3c2b1c02cf051100b3c2b2c02cf002700b3c1c9c02cf060500b3c200c02cf068b00b3c103c02cf083d00b3c0fe402cf044d00b3c0a1402cf04c100b3c256402cf03a100b3c20fc02cf065b00b3c039c02cf001b00b3c182c02cf05eb00b3c17d402cf061700b3c17c402cf05ed00b3c271402cf006100b3c281402cf006700b3c01ac02cf006f00b3c288402cf0ad900b3c12bc02cf077700b3c1a2402cf073300b3c1a3402cf084f00b3c1a4402cf093100b3c080402cf003100b3c148c02cf052500b3c01f402cf087b00b3c125402cf06f700b3c183402cf01ed00b3c059c13fb01cd0371427160f0a09c5811782716045a09c580e1827160a2e09c5834982716154204948207c1814081f08030207c04f4081f00750207c01dc081f009d0207c2714081f07b50207c103c13fb03d104fec17c413fb060b04fec039c13fb05f504fec17e413fb05fd04fec196c13fb084f04fec1c6c13fb013504fec03ec13fb070904fec226413fb08d904fec15140d1909c5828882716027a09c58424827160bfa09c582fc827160bea09c583d38271601ce09c584528271601f209c580798271600c209c58284826aa1093009d0424c200c1093013d0424c28e41093084f0424c2294109300fb038d41c9e0a220727809e81c9e0f0a0727811781c9e045a072780e381c9e03860727810581c9e0a3a0727803081c9e019a0727807c81c9e0266072783b381c9e0ed6072783dc81c9e0bee072782f981c9e0c82072783da81c9e0fb20727831c81c9e07e2072782f881c9e0d220727849881c9e0bea0727843d81c9e107e0727848881c9e121a0727850081c9e0146072780fa81c9e047e072780ba827120c8300cd0320c1d9c0c8301330320c04640c8300710320c01bc0c83006b0320c07e40c83020b0320c08b40c830a210320c0b840c8300e70320c006c0c8306890320c222c0c8306650320c197c0c8307770320c20540c8307330320c2b4c0c8300ad0320c02c40c8304e50320c154c0c83077b0320c268c0c8309b30320c03740c83064703a8413960c8204e584248139609ca0727847d81c9a05c307670170c08bc05c3022d0170c071c05c301c30170c082c05c307a70170c112c05c303790170c111405c305f50170c182405c309310170c20fc05c302e104fec1a2c13fb090d04fec220c13fb077b03f641dae0ece076b809e81dae0f0a076b811781dae045a076b80e381dae0386076b803a81dae00ee076b804e81dae0e36076b848881dae0fda076b804181dae14e6076b832f81dae0f6a076b830481dae0be2076b84fe81dae0bea076b842781dae0bfa05f88041c17fc010705fb0041c17dc010700e70041c1e9c0107063d0041c1e2c010705f50041c17b4010705f90041c17f4010707e30041c24c412890027809e8009e147e002783c28009e0ae2002784738009e004e0083822b8020e096e008382038020e01ce0083800d8020e13260083812f8020e02ea0a608013c1444004f013d0013c1e14004f022f0013c08b4004f01c50013c082c004f08b50013c15c4004f051d0013c0184004f006b0013c01bc004f00f90013c0464004f01330013c009c0107083d0041c111c010703f30041c12d40107065b0041c039c0107001b0041c2884010706890041c1824010706310041c1ddc010708830041c1fe4010709a10041c152c010709b30041c086c010707210041c088c01070225036f4009e027a002782888009e0a3a002780308009e01f2002783c28009e045e002781168009e00ee002785648009e0796002780738009e11b20027806b8009e120e002780678009e01fe002780138020e134e0083804181daa15970ac70565c14441597013d0565c082c159707850565c22d41597022f0565c08b4159705710565c2b2c15b70ad5056dc181415b70803056dc1a2c15b5) (ReplayFast.packedGroup 3 0x47f831d811fe0b96047f80a5811fe0cee047f846a811fe0afe06da823bc027408ef0785023bc08b408ef022f023bc01d408ef013d023bc071c08ef01c3023bc1ea408ef0abf023bc17d408ef00b7023bc02d408ef07ed023bc17e408ef0aa7023bc18ac08ef05ff023bc17f408ef05fb023bc213c08ef05f7023bc1e6c08ef063f023bc24c408ef05ed023bc1ed408ef087b023bc1e0408ef00cd048840d8e04060363809e80d8e0f0a0363811780d8e045a036380e380d8e038a0363851f80d8e116a036382b880d8e11ce036382ba80d8e03220363847280d8e0382036380c280d8e09020363830280d8e096e0363820380d8e0a220363840180d8e00ee0363806a80d8e0c620363832d80d8e0bfa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f82fd8053e0bee014f82f98053e0bde014f805b8053e042e014f81088053e038e014f80e18053e08fe014f83fd8053e0a4a014f85598053e0d8e014f83648053e0af6014f836d8053e02d2014f80a7816ca0a4b01730292c286c10d1047f82ff811fe0bf6047f82fb811fe0be6047f82f7811fe016e047f810b811fe128e047f8430811fe12ba) (ReplayFast.packedGroup 0 0x14f83c28053e045a014f81178053e00ea014f83f68053e0bfe))))
def a0 : List (Nat × Nat) := [(19,0x10007e03e41e00cd064030417c0b605702a013e07f03881800b004101f00dc060020), (65,0x35803f81e40d406082f815c09f04902100fe071037819009c01c), (167,0x7903b81c00dc06c83341900c105f02bc1500a204902000fe068030817c09c04902080f807803001600a404001c), (179,0x2000fe07e03e41e00d906683201820be05702a012407f0388104060020), (192,0x3c81c80e006082f815e0ad051024810807f03881bc0c8060), (194,0x2000fe07c83c01c00cd064030417c0b605782b415009203f81f40e206002080f8060020), (314,0xba00c1051028412406802c012408203d01b80c0052020), (368,0x38a17c0b003c819a0c806082f815c09f04902000fe07d03881980c205802400f005c020), (433,0x10007f03f01f20f006683201820be05b02bc15009203f81c40c005802080f8060020), (519,0x1f80f2078031415c0a803f81f00e206102c012408a04101f00dc060020), (571,0x7e03c819a0c806082f816c0a804901fc0fa071030816009204101f00d8060020), (575,0x35803b81c00dc06c835019a0c806082bc14409e04902100fe06102f813805801c), (626,0x25007203201680ac054027013009004501c00c005202600f004801e00a), (658,0xba40c1054028814209f04001a00b004902080f8078030014808003c01c), (800,0x38a14107f03c819a0c806082f816c0ae04f824810007f03e81c40c205802400f807803801b80c0052020), (915,0x1fc0f207803341900c105f02d815c0a804f82480fe07d03881840b004101f00dc060020), (949,0x5f82e016007f03c81e00cd06082f815c0a804f82480fe07d03881840b004902080f8060020), (1060,0x76a35783c00fe07103201840b00540248104052020), (1250,0x7e03801b20cd064030417c09f03e012008203d), (1381,0x10007f03f01f20f006683201820be05b02b815009e04901fc0e205802080f8060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8401800360d16000d8105800360f0a000d841f800360bea000d82f8800360bda000d828980036027a000d81088003600c2000d850e8003615ae000d8102800360a16000d828d80036138a000d80c8800361292000d84a3800360382000d805180036016e000d843380036001a08168337c196c0cdf06030337c144c0cdf06050337c200c0cdf013d0337c1e140cdf022f0337c08b40cdf02210337c28bc0cdf0a390337c12bc0cdf007b0337c172c0cdf084f0337c186c0cdf006b0337c03340cdf07770337c1c6c0cdf01ff0337c028c0cdf05d30337c064c04b1061b82898186e00c2061b850e8186e0a2e061b83798125205e3014f0178c181405e308030178c04f405e302110178c1e1405e3022f0178c08b405e300750178c01dc05e3009d0178c0bc40c3707b5030dc0f7c0c3705f1030dc17d40c3705f9030dc17f40c37084f030dc28e40c37071b030dc04d40c3700fb030dc1c240c370899030dc23640c370545040d40bc60f0a02f1811780bc6045a02f180e280bc600ee02f183df80bc6013a02f1803a80bc60c0a02f1810180bc6027a02f1810880bc6038e02f180e180bc601aa02f1842480bc60bfa02f182fc80bc60bea02f182f880bc60f5202f182f680bc604ea02f182ed80bc6019a02f1807c80bc60e3602f1810b80bc6016e02f184a380bc6114a02f1811080bc6145e02f1806f80bc601c202f1840c80bc60b9602f1833b80bc60afe02f1836d80bc602e6093a813ac17c404eb05ed013ac081404eb0519013ac09d405e3086300e04053e027a014f81088053e0f0a014f81178053e045a014f80e38053e038a014f81058053e0a3a014f80a780bc60f7202f182fb80bc60be602f181788186e0f6a061b81fb8186e07ae061b82f88186e0c12061b82888186e0bea061b80308186e107e061b80668186e01f2061b808c8186e0ece061b81f88186e0b96061b82e68186e047e061b829d8186e0fda061b83bd8186e1346061b806e8186e07c6061b837981e820a77051d029dc14440a770061029dc04cc0a7700cd029dc1d040a770719029dc1c2c0a770105029dc148c0a77010103f8408fe0d16023f80e1808fe01c2023f8423808fe1106023f829d808fe00f6023f829b808fe0cc6023f8335808fe0c36023f82db808fe020a023f8055808fe0f5a023f8051808fe0f8a023f8166808fe047e066f853181b6a05e3020b0178c1e1405e3083d0178c1e9405e3051d0178c080c05e3013d0178c084405e3022f0178c08b405e301c70178c071405e305130178c1e0405e300cd0178c03e405e301190178c04cc05e307670178c188c05e30a210178c0bc40cdf065f0337c18240cdf066f037bc085c0def06df037bc148c0def0553037bc1dec0def007b037bc1c5c0def09b3037bc03740def0891037bc08340def083f037bc18ac0def08c9037bc17d410c506df810b81b7e027a06df83c281b7e045e06df811681b7e038e06df80e281b7e038606df83f681b7e109e06df831581b7e110606df82e581b7e0b9a06df833b81b7e0dfe06df82bf81b7e041a06df8476815ea0cdf07810337c04cc0cdf013d0337c197c0cdf00cd0337c1d9c0cdf006d0337c01ac0cdf05130337c082c0cdf07850337c20f40cdf07a50337c14740cdf022f0337c08b40cdf01c70337c07140cdf07410337c1c6c0cdf07190337c1c2c0cdf065d0337c040c0cdf01050337c028c0cdf05230337c04040cdf062b0337c1e540cdf05cd0337c091c0ff102f1810880bc60f0202f1806680bc60ece02f1808c80bc6041602f183c280bc6107a02f183d280bc60a3a02f1809e80bc6045e02f1811680bc6038e02f180e280bc6038602f1806f80bc605e2066f805b819be0242066f839b819be0cc6066f83f6819be109e066f841f819be0c56066f83fc819be0bea066f81a4819be0d5e066f82f8819be1262066f8055819be0bda087a8178c088405e302110178c1e0405e300cd0178c1d9c05e301330178c01b405e3006b0178c144c05e3013d0178c1e1405e3022f0178c08b405e301c70178c1f3c05e3071b0178c1c6405e3090d0178c182405e3020d0178c028c05e302150178c02a405e305230178c19bc05e302470178c22b405e302f1036fc064c1175024783bb8091e03fe024782e58091e1152024782e98091e0402024780c98091e0322024784b98091a0cdf020b0337c1e140cdf083d0337c08bc0cdf022d0337c070c0cdf06190337c037c0cdf07a50337c211c0cdf08910337c1e4c0cdf061f0337c20fc0cdf062b0337c1b6c0cdf08ed0337c17d40cdf05930337c17c40cdf05e50337c17b410f5062383c08188e019a062383b38188e0232062380368188e00d6062382898188e0a3a0623809e8188e0f0a062381178188e045a062380e38188e038a062381058188e0f52062382358188e0bea062382e58188e0b9a0623841f8188e0d1606238311819be0cba066f83f6819be0ef6066f84d1819be01ba066f8554819be0de6041c832ec1e040cbb0133032ec03e40cbb00cd032ec144c0cbb051d032ec04f40cbb0741032ec1c640cbb0105032ec043c0cbb0523032ec1fc40cbb0703032ec14dc146d0623813e8188e070a062383dc8188e0bee0623831f8188e0bda062383198188e0bd60623830b8188e08e2062383048188e01be062380708188e108e062384398188e1142062384548188e1552062380c181072029f051d00a7c04f4029f021100a7c1e14029f022f00a7c08b4029f01c700a7c070c029f007500a7c0274029f047700a7c1444029f006100a7c0334029f076700a7c1c6c029f091100a7c02dc029f07ed00a7c17fc029f05fb00a7c17dc029f05f300a7c053c0c4707b50311c18e40c4705f10311c251c0c4709450311c17d40c4709310311c18ac0bf1014f81088053e013a014f809e8053e0a3a014f80308053e019a014f838b8053e042a014f84888053e0e36014f83b38053e01f2014f80358053e0f0a014f81168053e01aa014f85398053e11a6014f81108053a0c2707eb0309c064c0f39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b009ec0354027b0781009ec196c027b0a5b009ec01ac027b00f9009ec0984027b06d9009ec1f24027b0655009ec0654027b01dd009ec0524027b01eb036a400361572000d8549800360422000d83c280036045e000d811680036038e000d80e2800360386000d810580036147e000d845a800360ae2000d809e8003602ce000d81b1800360c26000d80a7800360c0a000d84018003605e2000d841e8003607f2000d8239800360cde000d800681bde019a06f7809981bde0ece06f7825781bde0b9606f782e681bde040a06f7810b81bde109e06f7833b81bde0a4606f782bf81bde0e2e06f782bd81bde041a08ec8102c1c64040b07090102c1c2c040b05230102c14c4040b010103ca400360c0a) (ReplayFast.packedGroup 2 0x2cf080300b3c20ac02cf079500b3c14fc02cf054100b3c14ac0075014f821e8053e0f52014f851a8053e0bea014f82fe817e2027b0607009ec200c027b0785009ec08bc027b022d009ec071c027b0a3f009ec0ea4027b08e7009ec1364027b0459009ec120c027b0409009ec18c4027b))))
def a1 : List (Nat × Nat) := [(6,0x10007f03f01f20f006c83341900c105f02a012407f0388104060020), (158,0x7f03f01f20f006683201820b605702a012408003f01c40c004902080f8060020), (167,0x7f02d815c07e03881bc0c8036), (179,0xed46af09b02d80fa07103781b40be05a02a00f8070037), (258,0xe046af0bf058010007f03701840bc05802280f806e020), (287,0xeac6b10be05c01c00d9066832018a0c105402000fe07d03881bc0c204802280f0060028), (291,0x9604a01e40ee06783201820be057828812408403e81c40ca04801c00c0052010), (314,0x634080030417c0b805102480d0058024810407a03701800b8052020), (669,0xd6208003f81f40dc06102f016008a04101f00dc060020), (777,0x7f03f01f20f006082f815e0a3), (781,0xa003f01dc0c806082bc11c08003e01c409004101f00c0052020), (785,0x3f01e40f006683201820be05b02bc14409203f81f40e206102c012008203e01b00c0052020), (814,0xd6207f03e81c40dc06102f016008a04101f00c0052020), (879,0xeac6af34385c01e40d9066830415e0a204901fc0fa07103701980c205f02a0138082030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88d0294c08540a5307d10294c1c1c0a5301f50294c1d3c0a5305e50294c083c0db5041781278105e082e05298152814a602f60a6081d2c1c6c074b071701d2c02dc074b00ab01d2c0e940a5304df0294c197c0a5306090294c18540a5306b10294c213c0a5305fd0294c1ecc0a5305f90294c17d40a5305f10294c17b40a5309470294c24c4128904df80748137e01d604df84da8137e112604df849882232074b045101d2c2b34074b0931017140aee0a3a02bb83c280aee045a02bb811780aee00f202bb803b80aee00ea02bb851f80aee116a02bb82b880aee11ce02bb822980aee080602bb826780aee137602bb828980aee0c1202bb803080aee0c2a02bb803380aee00c602bb803280aee00de02bb835880aee11ba02bb831880aee04ba02bb840780aee0e3a02bb83b780aee0dfa02bb800e80aee09e2067a812ec196c04bb05fd012ec17e404bb05f5012ec17c404bb05ed012ec0e9404bb025d015dc0bc405770a61015dc05d40577017b015dc0d44057708cf015d41326000604c9840781bea087b06b1021ec18c4087b0709021ec1c2c087b0103021ec0414087b07c3021ec03f40f8d007d83c2801f60d56007d8117801f6045a007d80e2801f60386007d845a801f600b2007d802d801f6009e007d81be801f6066a007d8221801f612fa007d82bd801f60db6007d80a882a02001b02110006c1e14001b022f0006c08b4001b01c70006c0714001b020b0006c28fc001b08b50006c15c4001b0a930006c2ae4001b000d003ec181c00fb0803003ec1a2c00fb0141003ec01f4087b0613021ec09d4087b04c5021ec0fec087b04b9021ec20fc087b0781021ec17d4087b00cd021ec17c4087b05ed021ec0afc087b020d021ec0264087b00a3021ec12c4087b025b021ec064c087b08bb021ec2324087b087b021ec085c121902bf81fd80afe0f0202bf806680afe097202bf810580afe0f0a02bf841e80afe0c0e02bf840180afe045e02bf811680afe038e02bf80e180afe14ea02bf838d80afe0e2e02bf805480afe0a4602bf83ea80afe0fbe02bf81a680afe126204b0813ac184c04eb0203013ac28fc04eb0141013ac1e1404eb022f013ac08b404eb01c5013ac15c404eb0075013ac01dc04eb07bf013ac0afc04eb048b013ac104c04eb0969013ac0ed404eb04df013ac136404eb0511013ac035404eb0821013ac027404eb065b013ac17f404eb05f9013ac17d404eb0275021ec176c087b0071021ec0334087b00f9021ec1c6c087b0717021ec2294087b05b7021ec14bc087b0a2f021ec150c087b07c7021ec19a4087b0529021ec14ac087b0541001d40afe0f0a02bf811680afe045e02bf803a80afe0c2602bf851f80afe028202bf830380afe100602bf834580afe038e02bf80e180afe116a02bf828e80afe057e043d83da810f607c2043d8204810f60be2043d8288810f6013a043d82fa810f600c2043d82fc810f6019a043d807c810f60bfa043d838d810f61222043d84f3810f612f2043d816b810f60c56043d849880c92057f051d015fc1e14057f022d015fc08bc057f0075015fc184c057f0203015fc28fc057f0141015fc181c057f0571015fc144c057f00d5015fc1e04057f006b015fc01c4057f00cd015fc03e4057f08d3015fc05e4057f009d015fc29cc057f071b015fc1c5c057f0911015fc16dc057f00a9015fc035c057f02bf021ec059c087b05fd021ec17e4087b05f5021ec17c4087b0863021ec17b4087b0945021ec1a8c087b0a1b041d40afe0f0a02bf811680afe045e02bf803c80afe00ee02bf830380afe100602bf834580afe0bfe02bf82fd80afe0bee02bf831f80afe14aa02bf821180afe0bda02f080bcc147402f3078500bcc08b402f3022f00bcc01dc02f3061300bcc28fc02f3014100bcc181c02f301c700bcc071402f308b500bcc15c402f308e700bcc120c02f304d700bcc1e7c02f3057500bcc064402f3060b00bcc070402f30179015fc2a14057f08cd015fc0284057f02bf021ec05ec04c1017980c8805e604420179845f805e60992017982e5805e60de601798518805e60cfe01798250805e60c2201798100805e602160920803ec28fc00fb0141003ec003400fb0607003ec200c00fb068b003ec2ae400fb0a93003ec084400fb0785003ec08bc00fb022d003ec071c00fb01c3003ec082c00fb08b5003ec15c400fb043d003ec131400fb083d003ec113c00fb03fb003ec260400fb0475003ec12e400fb083f003ec006c00fb0513003ec1e0400fb006b003ec01bc00fb00cd003ec03e400fb0777003ec28d400fb0689003ec222c00fb01ef003ec14fc00fb0099003ec028c00fb04b1003ec096c00fb0179003ec085c00fb0651003ec25e400fb007d0350419460746065181a681946123e065180ba819460b060651849d81b6a02f3025b00bcc17d402f305f100bcc17b402f303a300bcc181c02f3080300bcc243402f3071900bcc0be402f302f100bcc02a402f3052300bcc05e40ca301470328c21b40ca307930328c273c0f55053f837f814fe1382082a80a0c0504149d043d83c2810f6045e043d8116810f6038a043d803b810f60f7e043d809e810f6013a043d81b1810f60916043d8209810f608c6043d8288810f601aa043d8513810f60e02043d807c810f601e6043d8030810f60a1209aa81b1c027406c7078501b1c08b406c7022f01b1c01dc06c7060701b1c147406c70363021ec1ed4087b03e1021ec0f4c087b05f1021ec1444087b0a2b021ec17d4087b0061021ec17e4087b00f9021ec17f4087b06ff021ec225410550363804e80d8e0f0a0363811680d8e045e0363803b80d8e00ea0363830380d8e0ae20363828980d8e01aa036383c080d8e14e60363803580d8e00e20363806680d8e01f20363838d80d8e0e2e0363848880d8e11a6036382db80d8e0152036380a780d8e02ce036382fe80d8e0bf2036382fa80d8e0be2036383d380d8e0bda036383db80d8e13720363817880d8e0ca207ea8178c251405e309490178c06541175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x529808c814a600d605298034814a600ca052983c2814a60d5605298116814a6045e0529803b814a600ea052980e3814a60386052981d2814a6013e05298044814a6010e05298414814a60e220529836c814a60a1a05298287814a609fa052980ff814a60df20529820b814a6003a0529829481916003e0645832f819160c120645830a819160a56064580568191601620645805f819160f8e06458335819160e3e064582a281a320a5709a90295c1c240a57070b0295c040c0a5702250295c1a340a57019d0295c196c0a5705650295c17f40a5705f903d5414a60a820529801b814a60a52052b805f814ae0242071e8294c03a40a5302110294c1f3c0a53090d0294c1c640a5306450294c137c0a53) (ReplayFast.packedGroup 2 0x294c14740a5307850294c08bc0a53022d0294c07140a5300770294c1efc0a5305130294c01840a5301330294c14a40b33059702ccc16640c5303ab0314c1f9c0c5307d70314c0df40c5306090314c0e3c0c5302250314c18540c5309d70314c244c0c5300eb0314414a604220529828e814a60a2605298030814a6019a05298480814a60266))))
def a2 : List (Nat × Nat) := [(6,0x8003f81f80f9078036419a0c806082f81500920388104060020), (62,0x3e41e00e006c83341900c105f02dc15c09203f81c008203f), (160,0x1fc0fc07002040e2041), (188,0x2000fe07e03e41e00cd06082f816c0af05402480fc07d038818009204101f00c0052020), (302,0x6ec2aa047023010007803801820be05c02b40fa070030015009203c01c0080020004), (314,0x8003f81f80f907803341820be05b02bc15009203f01c40b004902080f8060020), (349,0x8003f01f20f0066830417c0ae054024810007f03e81c00c004902080f8060020), (351,0x7f03c81c00cd064030417c0a8051024810007e03e81c40b0050024010407c020), (376,0x5d0080030417c0b80568288038010), (433,0x2000fe07e03e41e00cd06082f816c0ae05402000fc07d03881840b004902080f8060020), (466,0x5f82c00f207803501820be057028812408404001fc0fa07003201840b0054028013807c020), (523,0x4001e00c105f02e015c07001700b0030010), (542,0x3a005f81c008003f81f40dc06403001780a803e), (612,0xaa8110028012406002f0148080022004), (623,0x7903c01a80c105f028812408403f81c00de06402700bc03c01c), (660,0x2000fe07e03c81e00e006c83341900c105f02e016e0ae04902000fe07d038018409204101f00c0052020), (661,0x3a005f817c0b805b829810007f03e81b80cc06402f010407c036), (671,0x1da8d5e17004001f40e206e02800c005e029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bd0148c0d04052302910196c0cb4069f060d01a7c15cc069f056501a7c295c101101cd835580736112e01cd82ff807360bf601cd82fb807360be601cd82f780736045e01cd811680736038e01cd80e280736038601cd82b88073612ba01cd8176807360ae601cd8508807360aca01cd8555807360a5201cd80b78066a02c306f500b0c1bec02c304ed00b0c07bc02c301ed00b0c225c02c305ff00b0c17ec02c3016100e6c24bc039b061700e6c26f4039b05eb00e6c2a84039b063300e6c18dc039b05f102f64058602c201cd8498807361542049880b0c26f402c3034f00b0c0d0402c3060d00b0c0584039b01cd02bac06240dc504c7844b8131e0bfe04c782fd8131e0bee04c782f98131e0bde04c784ae8131e05f604c782e1820c2084306150210c2594084306090210c064c084308bb017e409760f0a025d811680976045e025d803c8097600ee025d803a809760c26025d851f809760276025d80e380976038a025d845a809760ae2025d82688097611ce025d83cf809760806025d8267809761376025d828e809760322025d8289809760c12025d830a8097609c6025d8358809760c62025d832d809760bfa025d82fc809760bea025d80d1809760f52025d802a8097600c2025d80338097600ca025d80358097600e6025d80998097604ba04218468810860ffe04218263810860f8604218312810860b9a042182e5810860206042184e9810860cfe042183d58108604020421828080112034704cf00d1c18240347061500d1c06440347057500d1c14740347078500d1c08b40347022f00d1c01dc0347007500d1c071c034701c500d1c068c084300610210c04cc084308d10210c131c084305cd0210c172c08430a310210c174c0843017f02cd4068e00b601a380278068e06a201a3842f8126a003b0a3f000ec0034003b013b000ec1e14003b022f000ec08b4003b01c7000ec070c003b020b000ec22d4003b001d00d1c0fd4034704b300d1c20f4034704bb00d1c0e6c034704bd00d1c11240347051300d1c18240347051d00d1c1a7c0347061500d1c01bc034700cd00d1c0464034706b100d1c10840347021700d1c02b4034700b100d1c02dc034700b500d1c213c0347082f00d1c0d1c034704ad00d1c1dec0347007b00d1c1cdc0347049100d1c1a440347093100d1c15140347022900d1c15cc0347052900d1c0bd4034709b700d1c11bc034709f300d1c26bc034701f500d1c0804034505298355814a612fa052983ab81b6a084304bb0210c1824084306150210c1ac4084304b30210c0844084307190210c2434084300a90210c148c084302f50210c1e4c0843057b0210c1b6c082f0a63052040eae0e3603ab838b80eae0a46084e809dc04ec0757013f026840076001a001d844b800760bfe001d82fd800760bee001d810880076147e001d83c280076116a001d8116800760ae2001d800e80eae152a03ab815d80eae06ca03ab81d680eae08b603ab84ab80eae081603ab81d780eae051203ab824380eae104203ab828980eae003603ab832d80eae0bfa03ab82fc80eae0bea03ab82f880eae0bda03ab831980eae0bd603ab830b80eae0c5203ab804f80eae011203ab804380eae0ca203ab836c80eae00d6006081b2c225c06cb05ff01b2c17ec06cb05f701b2c2a5406cb078501b2c08b406cb022f01b2c01dc06cb007501b2c147406cb03ab01b2c1ed406cb03cd01b2c09dc06cb095501b2c0d94082f03db020bc17c4082f06b1020bc1444082f05f5020bc0184082f05f9020bc0334082f0133020bc17f4082f065b020bc213c082f089b056940eae0a3a03ab844b80eae0bfe03ab82fd80eae0bee03ab854a80eae0f0a03ab811680eae045e03ab803b80eae00ea03ab80e380eae038603ab828980eae00c203ab803280eae00d603ab806680eae026603ab848080eae074a03ab804f80eae011203ab804380eae0e2203ab836c80eae0a1a03ab827e80eae0df203ab820b80eae003603ab821080eae0d4a03ab815580eae02f60a6081d2c1c6c074b03a501d5c1914075703ab0294c1e440a530609030a40aee147e02bb815d81342003b0785000ec08bc003b022d000ec0714003b0077000ec1efc003b0079000ec01d4003b000d000ec0844003b01c7000ec28fc003b0571000ec1aac003b007d000ec14a4003b04d1000ec0eb4003b045b000ec255c003b040b000ec0ebc003b0289000ec2084003b0a29000ec144c003b065b000ec17f4003b05f9000ec17d4003b05f1000ec17b4003b0633000ec17ac003b0617000ec1914003b0629000ec027c003b0089000ec021c003b0651000ec0184003b0065000ec01ac003b0133000ec1c44003b06d9000ec1c2c003b050d000ec07fc003b001d0337c08940cdf06f90337c06640cdf05e90337c05540581065184ab8194610420651832d819460bfa065182fc819460bea065182f8819460bda065181d7819460a360651828c8194605e204328314c1e140c53022d0314c08bc0c5300750314c13440c5309570314c20840c5306450314c144c0c5302110314c18a40ca3071b0328c033400c10645805681916016207c68314c255c0c5308210314c196c0c5305fd0314c17e40c5305f50314c17c40c5305ed0314c0ebc0c5304d10314c1e140c53022d0314c08bc0c5300790314c08440c5301c30314c146c0c5305170314c14640c5302ff0314c12940c5304330314c2a840c5302f10314c251c0c5304c90314c031412310529851f814a6001a0529803e814a60f0a05298116814a6045e0529803b814a600ea05298108814a6116a052982b8814a60a3a0529815d814a60a52062983da818a6079a062984aa818a60be206298358818a60bea062982fc818a60bfa0629832d818a6109e0629844d818a60b3206298099818a6026a06298030818a6121a0629838c818a611620629828a818a605a20629810a818a604860629814d818a60aee062980a38199a0b33065b02ccc1ac40b33070902ccc1c2c0b33010302ccc04140b33068d02ccc03f40f29) (ReplayFast.packedGroup 3 0x26d82f7809b60ae2026d84b0809b60682026d80c9809b60ae6026d8508809b60aca026d80e0809b60336026d80bd809b60b0606da80b0c064c1175000780648001e018a000780638001e0f0a000781168001e045e0007803c8001e038e000780e18001e116a000780018001e0dea0007837d8001e1052000780f78001e09da0007800380586039a016180b0809b604da027f8550809fa000f02110003c1e14000f022f0003c08b4000f01c70003c22d4000f07590003c001c052302910196c05bc065b02b10196c29f41011016f8355805be045e016f8116805be038e016f80e2805be0386016f82b8805be0ae6016f8508805be0aca016f8555805be0a52016f80b78066a052307850148c22d40523))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27f82b8809fe12ba027f8430809fe0682027f82bb809fe0b9a027f82e5809fe1422027f82b2809fe0cee027f80cd809fe0e86019c8136c1aac04db022f0136c08b404db01c70136c071404db01c30136c09b404ff07fb013fc05bc04ff0253013fc05d404ff0ab3013fc15ec04ff0a7d036d409b6112e026d82ff809b60bf6026d82fb809b60be6) (ReplayFast.packedGroup 0 0x9fe042e027f844b809fe0bfe027f82fd809fe0bee027f82f9809fe0bde))))
def a3 : List (Nat × Nat) := [(3,0xb083e41e00e006c83341900c105f02dc15e0a204901c00a004902080e8070030014808003c011), (14,0x10007f03f01f20f006c83341900c105f02b815009203f8104060020), (157,0x3f01e00e004081fc0e0041), (176,0x4001820be05c02bc13a091), (183,0x1c507c83c81c00d906683201820be05d82dc15e0a204f824811c03a), (209,0x1fc0f2078038019a0c105f02dc15e0ad051024810007f03e81c00c004902080e0060020), (230,0xe283e41e40f0070036419a0c806082f816e0af051027012408e03800e803c01c), (302,0x2000fe07e03e41e00cd06082f815e0a804901fc0e00600248104060020), (310,0x7142000f907903c01c00d906683201820be05b82bc14409203800e803c010), (319,0x7c83c81e00e406a03341900c105f02dc15e0a204f024810807f03801840be04e01d00d803c01c), (349,0x4001f80f907803341820be05702a012408003f81c00c004902080f8060020), (434,0x2000fe07903c019a0c105f02e016c0ae054024810007f03e81c00c20580248104060020), (466,0x2fc16007903c01a80c105f02b812408404001fc0fa07003201840b0054028013807c020), (469,0xe046af0b002000fe06102c014008a020), (523,0x2000f006d83341820be05702a013a099), (528,0x1d042000f2078030417c0b805781c0038010), (611,0x7c83c81e00e406a034019a0b70578288138092038013803c01c), (660,0xe283e41c00de06c83501900c105d82dc13e08e), (716,0x1d00d5e17e04001fc0fa06e03201780a803e), (802,0x6ec03f81840be054), (808,0x4001f80f006082f817007c038010407a010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c50003c070c000f08b50003c15c4000f00750003c01e4000f025d0003c001c02bb095700aec102c02bb082100aec144c02bb064500aec0574039b00cd00e6c031c039b00c500e6c0734046b0651011ac0184046b005b011ac013c046b0055011ac09b4090d01cd814480736075a01cd84ab80736104201cd832d807360bfa01cd82fc807360bea01cd82f8807360bda01cd8319807360bd601cd830b80736013e01cd8001807360dea01cd837d80736125e01cd80f78073609da01cd835a80736099601cd833d8073606ae01cd8275807360b8601cd837580736058201cd8432824ea02bb021100aec240402bb071b00aec22c402bb04cb00aec083402bb026300aec173402bb019300aec232402bb093500aec15f402bb017b036d4001e112e000782ff8001e0bf6000782fb8001e0f0a000781178001e045a000780e38001e03860007845a8001e0ae20007828e8001e000e015d80cc8057602ba01cd806680736018e01cd80308073600b601cd80278073600aa01cd831f8073608d201cd819c807360bda01cd82b980736154201cd85558073605d201cd80ba8073610ca01cd83528073609f2067880ccc14440333051301ed405760422015d84808057602ba0199828e806660f0a0199811680666045e0199803a80666038e019980e2806660386019980308066600c6019980328066600d60199808c80666039a0199811a806660aea0199810680666011201998043806660332023b810b808ee017e023b8357808ee0c12023b830a808ee0d62023b8427808ee0f66023b82e6808ee0b96023b833b808ee11da023b82bf815ea0333089700ccc17fc033305fb00ccc17dc033305f300ccc17bc0333027f00ccc24340333071100ccc1434033304fd00ccc1be40333086900ccc066404770963011dc298405bd02358108808d612020235804f808d611620235838b808d6042e0235810a808d60156023581a7808d60ff60235811a808ee0006023b81ff808ee126202d0811ac225c046b05ff011ac17ec046b05f7011ac17cc046b05ef011ac0844046b06f5011ac1bec046b01ed011ac13b4046b0235011dc0ba4047702fb011dc20b4047709c7011dc21a40477093b0147408d602e20235846a808d6156606da80e6c225c039b05ff00e6c17ec039b05f700e6c17cc039b05ef00e6c02dc039b091900e6c09fc039b071b00e6c2434039b008900e6c021c039b071100e6c1434039b04fd00e6c1be4039b019900e6c258c039b02df00e6c0a3c039b017b05304066602c20199811a806660492019980c881a8a02bb078500aec08bc02bb022d00aec071c02bb01c500aec070c02bb005b00aec013c02bb005500aec0ce402bb046900aec11e402bb07fb00aec170c02bb057300aec2aac02bb05cd00aec19dc02bb017300aec15fc0db50007828e8001e112e000782ff8001e0bf6000782fb8001e0be6000781088001e0f0a000781178001e045a000780e38001e038a000780e18001e116a000782b88001e0d56000781968001e000e015d80318057600ca015d80358057600e6015d8066805760232015d8099805761202015d80e68057602ba019982778066604da0199834e80666020e019982ba80666041a0199804480666010e019980cc808ee017e023b838f808ee0ebe023b8287808ee0d6e023b8021808ee0e22023b80fa808ee0c72023b81ff808ee063e023b8432827c20333090100ccc1e14033306ab00ccc08bc0333022d00ccc0714033301c300ccc22d40333057100ccc09fc0333090d00ccc1d940333071100ccc1b64033304c700ccc08940333050d00ccc07fc0333016100ccc0664047706f9011dc08ec0b030151011a415d604220575838b815d60e3605758055815d6042e05758210815d60d62057581d5815d60bfa057583d9815d60bf2057582e6815d60b96057582fa815d60cee057582f8815d60afe057582f6815d60af60575836d815d6128e0575849c8251209df07850277c1aac09df051d0277c08b409df022f0277c01dc09df02030277c071409df01c30277c082c09df08b50277c15c409df00b70277c09fc09df071b0277c243409df00890277c021c09df07110277c1b6409df05050277c143c09df04fd0277c07fc09df04990277c13bc0aeb057302bac28440aeb056500ce413be04a604ef80b080bb20933069d024cc041c09330043024cc01140933099d024cc005413a1015d8108805761202015d82b880576013e015d848c805761162015d838b80576042e015d810a805760156015d81a7805760ff6015d83ab805760db6015d82c08057602ba0499852f812660332049982d081b02069f021701a7c027c069f089701a7c17fc069f05fb01a7c17dc069f05f301a7c17bc069f031f01a7c2184069f095d01a7c000c069f05cd01a7c172c069f06f501a7c19dc069f01ed01a7c15fc069f08d5036d407360f0a01cd845a8073600b601cd80278073604da01cd804f80732065b07850196c08b4065b022f0196c01e4065b00770196c01d4065b08970196c17fc065b05fb0196c17dc065b05f30196c0844065b01c70196c22d4065b05710196c017c065b05150196c144c065b029b0196c1ed4065b097b0196c09dc065b09550196c2024065b05f10196c17ac065b06b10196c17d4065b06170196c17e4065b05fd0196c196c065b084f0196c09fc065b01350196c0314065b05990196c204c065b03ff0196c172c065b0a7d0196c0c7c065b02910196c090c065b01930196c05ec065b01dd049140a46013e0291842080a460d6a029182ea80a460df6029182778207204ff08b1013fc243404ff0243013fc0b4404ff0193045d4001e0a3a000783c28001e045e000781168001e038e0007845a8001e00c20007802d8001e009e000781368001e013e000780e68001e000e027f818f809fe07d2027f83fd805ba039b06ab00e6c0844039b022f00e6c08b4039b01c700e6c0714039b01c300e6c1c5c039b090100e6c1c6c039b00ab00e6c09fc039b07fb00e6c05bc039b01cd0148c24c40931) (ReplayFast.packedGroup 3 0x9b80e28026e0756009b81068026e013600b5812b802d6032600b580b0802d605ea00b58486802d6042e00b5805a80576119204ac804dc0834013704b3004dc1e140137022f004dc08b4013701c7004dc0714013701c3004dc026c02bb098b00aec173402bb05cb00aec0574039b021700e6c19dc039b08ed00e6c15fc0af5015d825d805760c12015d830a805760d62015d8105805760f0a015d841e805760966015d810880576045e015d8116805760386015d838c80576121a015d810a805760152015d82918057605ea015d83c9805760af6015d836d8057611da015d82c981792000f001d0003c184c000f0a3f0003c0034000f013b0003c0844000f07850003c08bc000f022d0003c071c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b50003c15c4000f013b0003c0074000f06130003c001c013703f5004dc12f401370513004dc14740137009b005ac0334016b0061005ac016c016b004f005ac0154016b0347005ac1244016b046f005ac1fec02dd009b825d8026e0c12009b830a8026e0d62009b81058026e0f0a009b841e8026e0966009b81088026e045e009b81168026e038e) (ReplayFast.packedGroup 0 0xf000d0003c1e14000f022f0003c08b4000f01c70003c28fc000f))))
def a4 : List (Nat × Nat) := [(3,0x8003f81f80f9078036419a0c806082f815009203f8104060020), (204,0x1e00b605401c0082039), (319,0x16008003c01820be05c02bc15008003e81c00c205e02c0124050020), (328,0x55408802000c205e02c012407c030010007c022004), (588,0x1c50be04e810007f03e81d00e006402600f807803b01900b805801f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb70049c1474012702070049c024c012f0781004bc0184012f0639004bc1444012f0947004bc06c41589009380498025e0f0a009781168025e045e0097803a8025e013a0097838d8025e0fda009782ff8025e0bf60097838b8025e042a009784888025e00ee0097828e8025e040e009780378025e00e60097807c8025e0266009785678025e0362009780d68025e158a0097804b802ce14e600b3832f802ce0f6a00b38304802ce0be200b38425827da012f05f7004bc039c012f0121004bc1e9c012f063d004bc18dc012f05ed004bc1e24012f094d004bc2514012f01f503ad4024e0f0a009381168024e045e0093803a8024e013a0093838d8024e0fda009382ff8024e0bf6009382fb8024e0be60093805b8024e0a3a009381038024e0126009783c08025e0e720097831c8025e158a009780d88251a012707850049c08b40127022f0049c01d40127009d0049c1c6c012707ed0049c17fc012705fb0049c17dc012700b10049c085c012707170049c02a4012707670049c01dc0127051d0049c081c012701c70049c01ac0127006f0049c01cc01270093004bc03e4012f0133004bc2b3c012f01b1004bc06b4012f0ac5004bc025c016707b50059c17c40167063d0059c18dc016700e70059c1994016701070059c1e24016709210059c24540167065f0059c13dc0167003103274025e01aa009784dc8025e0006009784818025e0e46009783c58025e0442009781048025e0d2206768023c1e14008f022d0023c08bc008f00770023c06e4008f01b50023c06dc008f02070023c0844008f01c70023c28fc008f08b50023c239c008f07e90023c011c012f00b3004bc0244012f0511004bc144c012f031d004bc06c407b10091828e8024600c20091804b8024600ca009180358024601f20091808c8024602660091805a802460c120091800e80246041a0091804880316011200c58062805760482015d834a80576029206ce8062c1b64018b07110062c1434018b050f0062c1be4018b09b30062c0254018b00af0062c1a54124500b5822a802d601ce065e8059c1e140167022d0059c08bc016700790059c01dc0167051d0059c081c016701f10059c028401670a8b0059c0f2c0167031d0059c2614016700e70059c203c016701b10059c27e4016703d90059c14440bc1004783c28011e045a004781178011e00f20047803b8011e00ea0047828e8011e0372004780da8011e036e004781038011e0422004780e38011e038a0047845a8011e03f2004780068011e012e004782818011e0a0e0047828a8011e0a22004782898011e0532004781ec8011e0796004784c28011e0482004784048011e0352004780738011e0d42004785318011e07ce004781678011e020e004784958011e0026004784838011e008600478023824b2012f051d004bc0184012f0065004bc01ac012f00f9004bc0464012f0133004bc025c0167001d0059c1824016704550059c039c0cbd009781068025e012e00b38048802ce011200b38059802d6048200b581fe802d6029200b5832a81b3a016706d90059c1c44016701fd0059c14340167050f0059c2154016706f90059c26cc016700950059c02bc016701490059c248c016706cd0059c1954016705610059c15540dc900af8126802be003e066c804ac08cc012b01490339400761096001d8318800760cb6001d82fe800760bf2001d82fa800760be2001d83d3800760f6a001d80738240a001b051d0006c07c4001b00a10006c2a2c001b07b50006c0f2c001b04050006c2614001b05f10006c039c001b06a10006c1824001b05f50006c27e4001b05f90006c1784001b05fd0006c141c001b065b0006c2624001b06310006c24a4001b084b0006c1fe4001b011d04d94001e0422000783c28001e045e000781168001e038e000780e18001e147e0007845a8001e0ae2000780068001e000e001d826980076081a001d825f8007612ce001d826e800760766001d82898007600f2001d8410800760a3a001d80a1800760cb6001d82fe800760bf2001d800e80256012a00af8066802be018e00af8062802be00c200af8057802ce06b200b383fd802ce016600b58132802d6032600b580ba802d6156600b580e0802d60af600b5836d802d60ae600b5853e802d60f5600b5802481222016703590059c0a2c016703b10059c0ecc016709670059c20840167065b0059c17f4016705f90059c17d4016705f10059c17b4016706330059c17ac016706170059c027c016700030059c1bec0167092f0059c1bd4016704ed0059c13340167067b0059c170c016704eb0059c1bac016702c30059c2194127500af81d9802be0f0a00af8117802be045a00af80e2802be038600af845a802be0ae200af8026802be00a600af8253802be091200af82b9802be142200af82b2802be033a00af80cd802be02fe00af82ad802be0b0600af839d802be14ba057a804ac259c012b0821004ac196c012b05fd004ac17e4012b05f5004ac17c4012b05ed004ac070c012b04bf004ac01d4012b07b1004ac0ecc012b04d3004ac0844012b01c7004ac0714012b00950057c02a4015f00ab0057c1874015f03010057c15e4015f05770057c0584015f06db0057c2524015f01770057c158c015f08b10057c24dc015f009b01ac400760f0a001d811780076045a001d80e180076097e001d803a800760f62001d8269800760286001d828e80076081a001d8289800760766001d80e380076038a001d845a8007608ba001d800e802be012a00af8066802be00c200af8025802be00a200af802b802be094e00af8244802be06b200af84be802be0af600af836d802be02a20a80804ac259c012b0821004ac0ecc012b04bf004ac134c012b0211004ac1c5c012b0671004ac0254015f009f0057c085c015f04cd0057c0994015f06550057c026c015f03590057c05d4015f0ab30057c24ec0db5009b80598026e015e07c6800ec259c003b0821000ec134c003b00a9000ec02ac003b061d000ec0c04003b0579000ec105c0db5) (ReplayFast.packedGroup 3 0x121800f80486110608de8062c2704018b0883034d402ce088e00b38073802ce07e600b38103802ce016600c581a280316036200c583d48031610ea00c584458031611f6080e8059c039c016704b50059c081c016700090059c24140167071d0059c11b40167001f0059c06a40167048f0059c1d740167090903fc4025e040e009781088025e0f0a0097845a8025e045e009781168025e00ea009780238025e013a0097838b8025e0e36009780548025e0162009780498025e0f36009783ca8025e0bfa009782fc8025e0bea009782f88025e0f4e009783da8025e01ce0a848049c1e140127022d0049c08bc012700750049c02740127071b0049c1fb4012705ff0049c17ec012705f70049c17cc0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3841f802ce01ce00b38289802ce0f0200b38304802ce0bea00b38035802ce00de00b3807c802ce023200b382f8802ce0bda00b38319802ce0bd600b3830b802ce01660121812a8048602920121806280486041a01218339804860d9e01218366804861012012180f7804860caa012180f58048614c60121838e804860956012183e68048605e6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb380db802ce040e00b38117802ce045a00b380e3802ce038a00b3845a802ce10ba00b38473802ce088e00b381cb802ce072a00b381f9802ce096a00b38140802ce0c62) (ReplayFast.packedGroup 0 0x2ce041600b383c2802ce107a00b3832d802ce147e00b380a0802ce0372))))))
def a5 : List (Nat × Nat) := [(3,0x4001fc0fc07c83c01b20cd064030417c0a80490104060020), (6,0x1e40e407002b81500a204001fc0fa07103201800a8049022810407c030010007c022004), (14,0x1d582e00e005702a010007f03e81c40c80600280124082030), (35,0x7e03e41e00d906683201820bf05702a012408003f81f40e20600248104060020), (72,0x79038019a0c805e02c015c0ad054028814009204202000fe07d03881900c0058024811408203e01c00c0040010), (73,0xb003c81e00cd06082fc15c0a8051024810007f03e81c40c20580248104060020), (74,0xe006803341900b005682a01400980420180030010), (75,0xb003f01f20f006c83341900c105f82b815009204001fc0fa0710248104060020), (77,0x6ec030817c0a801f), (87,0xe005702400d406403000a404e010), (89,0x7f03f01f20f006c83341900c105f82b815009203f81f40e20600240104060020), (90,0x17e07002b810007f03981c40c003e), (98,0x1d58e0617004001f40e205002280c005e029)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9210000c13d40003067b0000c0004007b0021036c4006602660019807c8006600e60019803880066045a001981178006600ee0019803a80066012e0019851080066016600198318800660032003d8304800f6108e003d8441823620033054d000cc153c00330551000cc1f3c0033049d000cc00f4003300190021402ce026600b38039802ce0cb600b382fe802ce0bf200b383d5802ce020e00b383c4802ce133200b3800b81f1a012f0133004bc0464012f07a9004bc119c012f05f5004bc17e4012f05fd004bc196c012f0989004bc27fc0c610047851f8011e0282004780038011e0372004781038011e0422004783c28011e045e004781168011e0386004781058011e116a0047804b8011e019a004780638011e026a0047807d8011e023600478023802ce0c0a00b38401802ce0d1600b38059805de07f20177825b805de07420177841f805de143a017782ed805de0bea01778285805de0a2e01778349805de0be20177824a805de0296017782f6805de035a017780d4805de139e017784a3805de0f52017780ef805de0efe09508059c1814016708030059c1a2c016705ff0059c17ec016705f70059c17cc01670a3f0059c0504016702070059c1e140167022f0059c08b4016701c50059c082c016708b50059c01dc016700ad0059c1efc0167040f0059c02cc02ef07b500bbc0f4402ef036b00bbc0f7c02ef063900bbc17c402ef00e700bbc06c402ef094700bbc17d402ef08d900bbc225402ef00b700bbc17e402ef070900bbc17f402ef0545040d402ce013a00b3806a802ce114a00b382ed802ce0b6e00b38513802ce01be00b38070802ce0a3200b38394802ce08be00b381bf8192a008f0a3f0023c0504008f02070023c0844008f020b0023c1e14008f022f0023c08b4008f051d0023c1e04008f00610023c1ed4008f05110023c17c4008f05f50023c011c016700b300bbc20fc02ef03d700bbc221c02ef023f00bbc06c402ef017700e6c02dc0635004783da8011e040e004781088011e0f0a0047845a8011e045e004781168011e00ea0047803b8011e008e01cd856280736013a01cd80d880736035201cd80bf80736109601cd8304807360a9a01cd81908073614a203ea80bfc17c402ff068b00bfc27dc02ff05ff00bfc039c02ff05fb00bfc17dc0c790097851f8025e0282009780038025e0372009780db8025e0422009783c28025e045e009781168025e038e009780e18025e04160097804b805fe0c0a017f8401805fe01a2017f841e805fe096e017f81d0805fe0756017f83b3805fe041a017f8051805fe095e017f812c805fe0caa017f8491805fe0d9e017f836d805fe03a2017f82bf805fe0afa01d88068c181401a308030068c081c01a307850068c22d401a3022f0068c08b401a300ad0068c027401a3040f0068c1c6c01a303ab0068c02dc01a305fd0068c17e401a305f50068c17c401a307a90068c17b401a301b10068c0c3c128d00ad8302802b6100600ad80dc802b6036e00ad8103802b60f0a00ad8117802b6045a00ad80e3802b6147e00ad845a802b611ce00ad822b802b60c6200ad81d3802b6080e00ad84c6802b601ce00ad832d802b60a2600ad806a802b6015a00d180308034601f200d18481803460f9200d1810680346014200d1812f803460caa00d180a481b3a015b04070056c144c015b04570056c039c015b07850056c08b4015b022f0056c01e4015b02070056c1424015b05170056c24cc015b049f0056c06b4015b01a90056c0d4c015b0abb0056c1a8412090097851f8025e0282009780038025e036e009781038025e0422009781058025e0f0a009781168025e0a3a0097804b802b6016600ad80ae802b60f0200ad80568034600da00d1807c80346023200d180fd8034606f200d181ce803460fd200d181b88034601ba00d1827e80346118e00d1838980346005600d183bd80346134200d1829b8034601a2017f83248147a02bb020b00aec1e1402bb07b500aec0f1c02bb05f100aec039c02bb05f500aec20fc02bb015d00bfc046402ff013300bfc05dc02ff00b700bfc1fb402ff031b00bfc25dc02ff01ad01f1405de040e017783c2805de045a0177829d805de0bc6017781eb805de035203e280aec147402bb01b900aec06d402bb020700aec018402bb051500aec144402bb029700aec0f5c02bb01b100aec06a402bb031b00aec2a3c02bb00b700aec1c6402bb090d00aec085402bb02cd00aec052c116500ad8108802b6000e00ad851f802b6028200ad804b802b6016600ad83b3802b60a3a00ad8103802b6041600ad83c2802b6116a00ad8116802b60ae200ad8289802b60f0200ad8035802b600de00ad8038802b6023200ad8099802b602ba00ad80fc802b6036200ad80d6802b602de00ad8073802b60cca00ad832f802b602ee00ad800d802b6144200ad8445802b610ee00ad840a802b60eee00ad8399802b615a600ad8056805fe0162017f8272805fe0aa6017f83bd805fe12ee017f84d9805fe01ba017f832381d4202ef051d00bbc08bc02ef022d00bbc1ea402ef0aa900bbc17d402ef0abd00bbc268c02ef07ed041f405be0f72016f82fb805be107a016f828e805be116a016f83d3805be0f82016f8225805be087e016f82fa805be0c12016f8083805be1346016f841b805be10e2016f841f805be0fda074080aec1e1402bb020b00aec084402bb020700aec1e0402bb00f900aec04cc02bb012100aec028c02bb020d00aec046402bb076700aec06e402bb01b700aec08bc02bb022d00aec071c02bb01c300aec2b4402bb00e700aec057402df021700b7c02dc02df023900b7c0d0c02df065500b7c248c02df06cf00b7c1b6c02df01d100b7c15fc03b1015d8103805760f02015d8099805760416015d83c280576045a015d832e805760bc6015d841f805760f56015d80d48057615aa0ac08090c20f40243022d0090c1c5c0243071b0090c0eac024305230090c1fb40243083f0090c17d4024307a70090c039c024300c50090c197c0c11) (ReplayFast.packedGroup 3 0xe5000bc037c002f00e1000bc234c002f0911000bc1c5c002f071b000bc2244002f0215000bc02dc002f047f000bc1fa40609000183c280006045a000181178000600ea0001828e80006035e000180d5800060366000180db80006040e0001851f80006116a00018473800060fd2000180008005e0f6a0017818e8005e07ce001781ec8005e0be2001780838005e0a22001782fa8005e00c2001782fc8005e00e6001780998005e0bfa001783c48005e13320017800b82032000307850000c08b40003022f0000c01e40003051d0000c06bc000301ab0000c06cc000302070000c144c000300d50000c1e040003006b0000c01cc000300190000c261c000308d70000c0cfc000301070000c1e240003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f1001ec17d4007b05f9001ec17f4007b0019001ec1444007b0061001ec0334007b00f9001ec1c6c007b03ab001ec02dc007b084b001ec0c840c110019855380066016e0abe800bc0274002f0785000bc08b4002f022f000bc01dc002f0211000bc071c002f01c3000bc144c002f0781000bc29cc002f006b000bc0334002f00f9000bc0884002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51d000bc06bc002f01b3000bc06dc002f0207000bc0844002f0a3f000bc1e14002f08b5000bc08bc002f022d000bc01dc002f0001000bc0274002f0017001ec1ed4007b) (ReplayFast.packedGroup 0 0x2f))))))
def a6 : List (Nat × Nat) := [(0,0xfc07c83c019a0c105f82bc15008003f81f40e20600248104060020), (11,0x3f01f20f006c83341900c105f82bc15009204001fc0fa0710248104060020), (12,0x7e03c81900c505b02a013c08003f81f40e206102c012408a04101f00d8060020), (35,0x10007f03f01f20f006c83341900c105702a012407f0388104060020), (86,0x3f01f20f006683201820bf05702a012408003f81f00e20600248104060020), (89,0x37607142820ba04001fc0fa05401f00f006e01f), (104,0xb003f01f20f006683201820bf05702a012408003f81f00e20580248104060020), (144,0x7142fc1700b003c815c08003f81f40e206102c014009804801f00c0052020), (174,0x5801f80cd064030417e0ae05402000fe07d03881840b004802080c0050020), (183,0x38a17e0be05802000fc07c83801900ba05c02d815c08003f81f40e2061026012008203e01c00c005c020), (191,0x1c08bf217e05d02b80fe07d03881840a8041)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7788074c20f401d3065b0074c081c01d3022d0074c06c401d301a90074c210c01d304910074c02dc01d305e30074c2724113500bb828e802ee040e00bb8108802ee0f0a00bb845a802ee045e00bb8116802ee00ea00bb803b802ee017200bb805d803a600c200e98099803a6047200e98074808ee0f6a023b81e6808ee12aa023b82f8808ee0d62023b82fa808ee0bf2023b82fe808ee0cb6023b8427808ee113605988074c081c01d3051d0074c02ec01d300610074c04cc01d301190074c033401d300730074c01c401d3006f0074c01ac01d300650074c1e1401d3022d0074c08bc01d300770074c01d401d308970074c17fc01d305fb0074c17dc01d305f30074c06e401d301b50074c06dc01d302110074c071c01d308b50074c08ec01d300310074c06b401d303390074c0cd401d3030b0074c0c3401d3001b0074c26ac01d306810074c07f401d305050074c13f401d3063b0074c00fc01d308550074c03fc01d302010074c224c01d300e902e0400c6120200318103800c60dde0031811f800c60c8a00318124800c6049a00318358800c6109e003182fe800c60bf2003182fa800c60f56003183d3800c610ea0031848a800c61136003182e0800c60062068c8126c1854049b094f0126c1824049b001b0126c1534049b0551001f40926090a024983d4809260c12024982fa809260c2a024982fc809260d6202498427817f2047f090d011fc22c4047f071b011fc1c64047f020d011fc0224047f0087011fc0854047f06d9011fc1c44047f050d011fc1be4047f023f0124c006c049302e30124c093c049302a50124c051c1165023f823c808fe0556023f81c4808fe0d4a023f83488248a04770211011dc08b4047700b7011dc246404770233011dc24340477071b011dc022404770087011dc1b6404770711011dc1434047706f9011dc08ec047f001b011fc0b8c047f024f011fc0a94047f01df04df408ee0556023b8174808ee10160808811cc081c0473051d011cc0184047300cd011cc240404730133011cc046404730073011cc01ac04730065011cc1e140473022d011cc08bc04730077011cc01d4047301b9011cc06d4047301b7011cc071c047301b1011cc06a4047308ab011cc182404730615011cc1ac404730235011cc02dc04730919011cc08cc0473090d011cc1c6c04730243011cc0d9c047303ff011cc0b440473020d011cc1954047301470367408d6066a02358185808d6061a02358340808d60bda023582f8808d613ee02358074808d601d608928119c08b40467022f0119c01dc0467020b0119c02dc046709190119c24340467071b0119c1c64046700890119c021c046702150119c1b64046707110119c1434046705050119c143c046704fd0119c1be4046702090119c0bb4046702530119c10a4046702b10119c052c0ccd02098083808260932020982f18082600660044805dc1e140177022d005dc08bc01770079005dc01dc01770075005dc225c017705ff005dc17ec017705f7005dc17cc01770207005dc0844017701c3005dc22d401770515005dc144c01770199005dc0a6c017707b5005dc25ec017703cd005dc09dc01770367005dc255401770639005dc06c4017701a9005dc2024017701df005dc17c4017705eb005dc1ac40177031f005dc0fa4017705f5005dc185c01770601005dc02dc017706a1005dc17e4017705fd005dc196c0177062f005dc226c017709e9005dc198401770291005dc04b401770949005dc242c01770a630342402e60f0a00b98116802e6045e00b9803b802e600ea00b9828e802e6040e00b98229802e6050e00b98201802e6099e00b98289802e60c1200b98030802e60c2a00b98039802e6026600b98358802e611ba00b98468802e60c6200b9821e802e6008e00b981a8802e6036200b980d6802e608fa00b9824d802e6106600b98083802e60a6607888023c02e4008f00bb03e34005e000e001780dc8005e036e001781038005e0422001783c28005e045e001781168005e038e001780e18005e04160017851f8005e116a001780a08005e008e001780d98005e0356001780d78005e002e02098302808261006020980fd80826107a020981fc80826096e020981d08082606960209823980826092a0209828980826016e0209828b808260a02020980308082600e602098066808260ece020981d5808260e320209825780826041a02098051808260a46020983fa808260b960209812c808260f260209849181b6a03f7060500fdc200c03f7007500fdc01dc03f7017700fdc027403f701fb0104c0334041303ab0104c1c5c0413071b0104c17f40413052f0104c02c4041300b70104c17e4041308230104c0c3c041305f50104c1a04041305f102f6407ee0c0a01fb80e8807ee07be01fb81f6807ee0a2201fb828b8018203a305db00e8c212403a3051700e8c17f403a305f903d5405de0c0a0177826a805de080e01778240805de093e01778305805de0a260177828b805de00c20177807c805de1442017783e1805de01be01778086805de11b2017782a382482002f01af000bc06ac002f01b3000bc06e4002f01b7000bc081c002f0211000bc1e14002f022f000bc08b4002f01c7000bc082c002f0a3f000bc22d4002f0571000bc1474002f001700bbc1e9402ef083d00bbc00f402ef009700bbc033402ef00f900bbc046402ef013300bbc1d9c02ef00c700bbc02dc02ef034900bbc0cf402ef033700bbc1f7402ef060900bbc20dc02ef09a300bbc21cc02ef031b00bbc144402ef0a21036f4031e0ece00c7838c8031e121a00c7838d8031e015200c782918031e041a00c780518031e018e017780e6805de071a017680e6c1d74106901778128805de05d6017782e7805de028e06ce8063c0e1c018f046b0063c0b9c018f06a50063c172c018f014703674025e0a3a009783c08025e00c20097828880f5a007b065b001ec1474007b03f3001ec0d14007b048f001ec18c4007b0781001ec041c007b0119001ec04cc007b0737001ec262413fd) (ReplayFast.packedGroup 3 0x1fd011fc13f4047f0201011fc215408650039800d800e60f0a00398116800e6045e0039803c800e6040e00398284800e60a2e003984d5800e6094a0039801c808fe035a023f838e808fe0d420356811dc081c047701b1011dc06a404770357011dc1294047706a10507402ee147e00bb800b802ee027600bb8003802ee040e00bb8108802ee041600bb83c2802ee116a00bb8116802ee0ae200bb828e802ee0176023b81fa808ee0966023b841e808ee0976023b8224808ee0a26023b832d808ee0c12023b8030808ee0c2a023b8035808ee019a023b808c808ee0266023b8358808ee01d2023b8237808ee106e023b800d808ee0922023b80d6808ee1086023b805b808ee040a023b844d808ee0a6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d1011fc0eb4047f045b011fc255c047f040b011fc0ebc047f0289011fc01d4047f0077011fc01e4047f0821011fc144c047f07bf011fc196c047f0645011fc28a4047f05fd011fc17e4047f05f5011fc17c4047f05ed011fc18cc047f05eb011fc185c047f023b011fc121c047f0039011fc0184047f006b011fc01bc047f09ab011fc1a24047f) (ReplayFast.packedGroup 1 0x5dc28fc01770017005dc04ec01770007005dc06d4017701b7005dc081c01770785005dc08bc0177022d005dc0714017700bb011fc12f4047f))))
def a7 : List (Nat × Nat) := [(11,0x8003f81f80f9078036419a0c806082a012407f0388104060020), (24,0x2fc16009b04b825011807f03c81e00cd05f82f01740b605802b81500a0049021010007f03e81c00c806102c015009204501c00c0052020), (28,0x15501f80f006082fc0f8070037012408203d01b80c005e029), (30,0x6af07903801900ba054027810007f03e81c40c0048022810407c020), (35,0x6ec03f817c0a801f), (75,0xa0032016c0a804001f40e204802080f8060020), (92,0xfe07903c01c00c105f82b815008003f81f40e00600248104060020), (93,0x8003f81f80f9078036419a0c806082b815009203f8104060020), (99,0xd5e17e0be05801e40cd06402e816c0b0057828012408404001fc0fa07103081780b0048022810407c020), (116,0xe801c50bf05f01e00c806082fc16e08003f81f40e0061026012007802f), (187,0x1f80f207002e816c0a804001fc0f8071032018009204502080f8060020), (230,0xd5e17e0be03c80fe07d03881780b405402080f8076037), (232,0x1da82800f005d01fc0e206403081600a804902080f8052020), (253,0x7e03c81e00e006282e816c0a804f02000fe07c038816009204502080f8060020), (260,0xe285f82f813a05d02000fe07d03a01c00c805e02600f807803b01900b004e01f), (281,0x1c50bf05f02c013a09404601e00cd05e02e810007f03e81c00c205802480f807803801800a404001f), (282,0x38105f81e40f005d02b813c09203f81f40e0064030815008201e), (284,0xf2078038019a0c105f82dc15c0a804902000fe07d03801840b004902080e0060020), (285,0xaa80fc078030417e0b704001fc0f8070037017808203801800bc040004), (292,0xf207802d80fe070030817c0a8036), (294,0x1d0426c0f207802d815c07001f00e006e029)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb80a0802ee0c0e00bb8401802ee037200bb80db802ee040e00bb8108802ee0f0a00bb8117802ee045a00bb80e3802ee041600bb828e802ee017601b581d1806d6107a01b581fd806d6097201b583c0806d600da01b58066806d6036a026d80d9809b6069a026d8131809b6041a026d804c809b60146026d80b3809b60962026d812d809b60862026d82e5809b60d9e026d806e809b609fa026d80f681c3204c7071b0131c1c5c04c7052304bc406d6040e01b581fd806d60f0201b5807c806d600de01b58035806d60c0e01b58401806d60d1601b58105806d60f0a01b5841f806d60bea01b58289806d6107a01b580dc806d6036e01b58117806d6045a01b580e3806d6089e01b580da8098e08ea0263843a8098e0eee0263851a8098e11160263829f8098e03de026381068098e0146026380b38098e04b6026382188098e0da2026380f581dd2036b020700dac0fec036b078100dac0334036b020b00dac1e14036b083d00dac181c036b080300dac06e4036b01b700dac08bc036b022d00dac071c036b01b100dac06a4036b034d00dac125c036b0a6500dac059c036b071b00dac1c5c036b052304bc4059e0746016781068059e0132016780518059e09620167812d8059e0caa016780a481b3a01770a3f005dc050401770607005dc200c017701b9005dc06d4017701b7005dc081c01770211005dc1e140177022f005dc08b401770075005dc02ec02cf01b300b3c06ac02cf01af00b3c090c02cf006b00b3c01c402cf00cd00b3c03e402cf025700b3c027402cf071b00b3c032c02cf07b500b3c0c9402cf05f100b3c25e402cf05f500b3c17f40bf100cb804e8032e0e2e00cb80548032e122200cb838d8032e0f0a00cb81168032e045e00cb803a8032e0c0e00cb82898032e01aa00cb85398032e11a600cb82db8032e043e00cb806b8032e021e00cb80658059e02ce026382fe8098e0bf2026382fa8098e0f56026382f88098e1242026382f68098e0f6e026381008098e0fd20263835f8098e029609448065c0274019707850065c08b40197022f0065c01e4019700770065c01d40197051d0065c181c019701c70065c0cec01970a550065c1a1c019700cb023d4095e0f0a025781168095e045e0257803b8095e147e025780a08095e0c0e025780e28095e116a025784738095e09060257826b8095e0812025783cf8095e0942025783058095e03fa0257806b8095e02160257846c8095e0a92092080fec26c403fb061100fec1e0c03fb01fd0525402ee0f0a00bb8116802ee045e00bb803b802ee147e00bb80a0802ee0c0e00bb80dc802ee036e00bb8103802ee042200bb805d8095e027a0257804e8095e0486025780358095e00e2025780668095e01f20257812a8095e01aa025785398095e0b6e025780a78095e0a860257844e807760a2601dd804e8077601aa01dd82db8077614e601dd838b80776015201dd838d807760f0a01dd811680776045e01dd803a80776038e01dd84698077602ce01dd82fe807760bf201dd82fa807760be201dd83d38077610ea01dd82f6807760f6e01dd84dc807760db201dd83f480776019601dd84a48077603d601dd84a3807760d2201dd80ee81b4204ab0607012ac1ed404ab03d3012ac17c404ab0a2b012ac17d404ab0895012ac236404ab05f9012ac20ac0bf90243828e8090e0f02024380308090e0a2203e0805dc1e140177022d005dc08bc01770079005dc01dc01770075005dc28fc01770141005dc06e4017701b7005dc081c01770211005dc22d4017701b1005dc1aac017701a9005dc005c0177009d005dc02ec0487006b0121c01bc048700cd0121c03e40487071b0121c1c5c04870243012ac144c0479024383038090e07a6024384a98090e0822024381f78090e064a024385158090e0d42024383058090e0136024382dd8090e125a0243849581a32047b009d011ec2444047b0785011ec08b4047b022f011ec01e4047b0077011ec01d4047b051d011ec181c047b01c7011ec0354047b0a73011ec234c047b05b7011ec150c047b089d011ec2954047b00cb011ec0c4c047b032f011ec0b24047b023d0121c052c048706550121c07740d9d00cb838b8032e015200cb838d8032e100600cb84bc8032e0bfa00cb82fc8032e0bea00cb82f88032e0bda00cb83db8032e0fd200cb85468032e129200cb80a58032e0caa00cb80ee81b3a01770017005dc147401770607005dc200c01770211005dc1e0401770061005dc1ed4017703d3005dc254c017703ef005dc0c9401770507005dc1454017705f1005dc28ac017706a1005dc0a7c017705f5005dc24ac01770809005dc17e401770213005dc17f4017707d5005dc206c0177071b005dc032c1259001781d48005e08b2001782048005e12fe001781aa8005e0942001783c08005e0d42001780378005e1212001784d88005e01c6092c8009c001c002701b90009c06d4002701b70009c081c002702110009c28fc002707850009c08bc0027022d0009c15c4002700170009c04ec002700bb0009c06cc002701ab0009c06bc002701990009c08cc002704bd0009c1344002703ad0009c136c002702890009c0d5c002704a50009c121c002700750009c01e4002700b70009c145c002700610009c0334002709410009c2464002707190009c07d4002700130121c098c048702150121c1d6c05fd023380cc808ce027602338105808ce116a0233828e808ce00c202338066808ce023202338099808ce115602338304808ce0c2a02338358808ce04a6023381198090e107a024382488090e106e046e8119c04cc046701190119c0334046700730119c01ac046700650119c08bc0467022d0119c071c046700750119c08fc046709010119c02dc046702330121c24640487071b0121c2434048703670121c0ffc04870243012ac083404ab02d1012ac172c04ab014703674094e0672025381868094e0682025384a38094e106e025382f68094e0bfa025382f88094e0bf205f4811fc0d44047f047d011fc18c40165) (ReplayFast.packedGroup 3 0xbb8117802ee045a00bb80a0802ee017601b581db806d6082601b584b4806d6051a01b581da806d6098a01b5826c806d6104201b5803a806d6013a01b5832d806d60bfa01b582fc806d60bea01b582f8806d60bda01b58319806d60bd601b5830b806d602be01b583d3806d6036601b580d5806d606b601b58254806d6013601b5828b806d60e3601b580668176a02bf078500afc08bc02bf022d00afc071402bf007700afc1efc02bf009d00afc01e402bf007500afc25a402bf082100afc289c02bf08a500afc03e402bf00ef00afc03ec02bf05db00afc132402bf071b00afc1c5c02bf051b00afc145c02bf026700afc026c02bf021500afc0c0c02bf04a900afc0d6c02bf015f03ad402ee147e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26d822e809b6036a026d81ac809b60362026d80d6809b60912026d8253809b610ea026d84d5809b60a02026d84e1809b6007e026d8287809b60a5a026d84cb81f1a036b096700dac2084036b009b00dac1a84036b071900dac2434036b08b100dac1c14036b021500dac0c04036b026500dac07d40eb500bb8103802ee042200bb851f802ee0f0a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x26d8103809b60286026d8206809b60a26026d828e809b600c2026d808c809b6019a026d8038809b600d6026d8034809b60f0a026d8116809b6045e026d803c809b600ea) (ReplayFast.packedGroup 0 0x26d84b3809b61042026d832d809b60bfa026d82fc809b60bea))))))
def a8 : List (Nat × Nat) := [(9,0x4001fc0fc07c83c01b20cd064030415009203f8104060020), (11,0x7f03801740ae05402780fc07d03881900c004101f00c0040004), (93,0x7f03f01f20f006c83341900c105f82a012407e0388104060020), (101,0xb8058026c12807f03f01e00cd06082f01740b6058028013c09204001f80fa071030816009204101f00c0052020), (175,0x15501fc0fc078033418208003f01f00e206102c012408203e01800bc052020), (179,0xfe06683201600ad050024810807e03881840a2048), (218,0x2aa058023c0fe078033418208003f01f40e006102c015009203e017808003e004), (238,0x3b505c02c013609403f01e00cf066830416c0b005702a014009204001f40e206102c012408203e01b80c0052020), (254,0xe8071709403f81c00cd06082c015e0ad03f01c40d406403000dc060029), (281,0x38a10007e03e41e00e006683201780ba05c02d81600af054028013c09203f81f40e005802080f8060020), (286,0x5c02c012807f03f01e00cd06082c015c0a004f024810007e03e81c40c2058024810407c03801b00c0052020), (287,0x38107142820f007002e816c09e04001fc0fa070030015007c03c), (289,0xa003f816c0a804001f80fa07102080f8060020), (297,0x7020bf05f02c010007e03e41e00e005d02e016c09e04001fc0fa07001f00f004001e), (298,0x2e00fe05702a010007e03e81c40c80610248114060028), (299,0x17009403f81f80f907803341820ba05b02c015e0a803f01f40e20600248104060020), (305,0xe046af0b002000c2058028011404001f), (310,0x55407f03c019a0c105f82b815007e03e81c00c20580248104060020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9130134c24c404d301370134c09a4054b02d30152c22540c9d0293828e80a4e0f0a0293811780a4e045a029380e380a4e0386029381af80a4e07920293834880a4e12620293853e80a4e05960293814980a96122202a5828a80a96019a00608151c1e140547022d0151c08bc054708b50151c0714054705710151c214c054702230151c15a4054708ef0151c1b04054706dd0151c0894054701e50151c0a3c054700770151c01d40547051d0151c071c054701c30151c1e0405470a730151c0334054700f90151c0464054701330151c0394054700df0151c039c054700e10151c1dac054707a70151c2244054700a50151c020c054702870151c02ac05470107038f40a3e0386028f82bd80a3e0426028f804e80a3e00ea028f80e280a3e021e028f83da80a3e0be2028f82fa80a3e0bf2028f82fe80a3e0236028f805280a3e0116028f83d180a3e0f2a028f82ff80a3e0f36028f84a180a3e0bf6028f82fb80a3e0be6028f831e80a3e0c72028f807380a3e0d02028f84d380a3e016e028f809b81c2a02370075008dc043c023707b5008dc17c4023705f5008dc17e4023705fd008dc01dc0237051d008dc0904023700e7008dc03dc02370135008dc03ec0237011b0147c1c2c051f065f0147c2254051f09b30147c1fe4109d00f7804e803de00ee00f78567803de075600f78097803de01ee028f842580a3e0cbe06088120c1ed40483009d0120c2b34048303cf0120c18f40483071b0120c1824048305f70120c03ec0483084b0120c17ec0483068b02ff4043e013a010f806a8043e0f02010f85398043e019a010f807c8043e0266010f80738043e0b6e010f85668043e0e56010f8087819c2004f00130013c1e14004f022d0013c08bc004f00770013c1474004f0a3f0013c0504004f01c50013c15c4004f00070013c214c004f08b50013c0a3c004f02410013c2b0c004f05110013c009c054700610151c0214054700f90151c04cc0547001d0151c02d40c11024183c28090611ce0241811680906045e0241803c8090600ee0241851f809060282024182b480906038a024180e180906116a024182b88090611de0241805d809060fd6024182cd80906043a024184f180906015e024181f3809060796024184c280906048202a3848380a8e01ce02a3840780a8e10b202a3807b824b2051f00130147c1e14051f022d0147c08bc051f00770147c1474051f0a3f0147c0504051f01c50147c15c4051f00070147c214c051f05690147c22d4051f02810147c23bc051f0abb0147c2b2c051f05110147c0214051f00610147c03e4051f01330147c0074051f00b5030440a060f0a0281847380a06045a0281811780a0600f20281803b80a0600ea0281851f80a060282028180e280a06116a0281805d80a060fd6028182cd80a06043a0281805780a06063a0281800680902015f00d50057c1e04015f0a8b0057c01ac015f00a10057c0224015f00af036c402ee0ada00bb82b5802ee12ea00bb80a4802ee032a00bb832b81af2002707850009c08bc0027022d0009c0714002705710009c001c002708530009c15a40027056b0009c070c002708b50009c01640027005b0009c013c002700550009c004c0177035f005dc0f1401770315005dc0f0c0177097d005dc23bc0177057b005dc166c0177016b005dc07a40349001380038004e0f0a001381178004e045a001380e28004e0ae2001384298004e0ad20013802c8004e00b6001380278004e00aa00138009802ee013a00bb83d3802ee00ea00bb82b7802ee0ada00bb80e3802ee116a00bb805d80a06014a0281804680a06014e0281845c80a060502028f814380a3e0546028f820a80a3e02e6028f8530823ca050f05f50143c17e4050f05fd0143c08bc050f022d0143c0714050f08530143c15a4050f056b0143c070c050f08ef0143c1b04050f06dd0143c0794050f057b0143c18bc050f07a30143c1804050f05ff0143c1e6c050f05fb0143c166c050f06370143c07a4050f016b00d240a0600b60281802c80a060f0a0281811780a06045a028180e380a06038a0281845a80a060ae20281852180a0615320281846080a0614120281819380a0611de0281842880a06037e028180ca823ca017700d5005dc001c01770785005dc08bc0177022d005dc071401770571005dc214c01770569005dc01640177005b005dc013c01770055005dc004c0177009d005dc01dc01770075005dc147401770a3f005dc050401770223005dc071c017701c3005dc22d401770a9d005dc23bc017706c1005dc1b74017701e5005dc15ec017700bb0140c0a04050f00fb0143c046c050f08a50143c26cc050f00e50143c048c050f00e10143c2244050f09270143c02ac01050281802c80a060f4e028182fa80a060bf2028182fe80a06009e0281828e80a060f0a0281811780a06045a028180e380a06038a028180e180a06116a028183b380a0607560281838d80a061222028183cd80a060fda0281809280a060252028182cd80a060bfe028183c580a060cb2028182fd80a0612620281806e80a060c6e028184f180b620177005b005dc1e140177022d005dc08bc01770075005dc15a40177056b005dc290c017708c1005dc29740177059b005dc061c14d1001383c28004e045e001381168004e038a001380e18004e147e0013845a8004e0ae2001384738004e0876001381bd8004e0882001381998004e11de001384f18166a000f07850003c08bc000f022d0003c071c000f0a3f0003c0844000f00070009c081c002701b70009c06e400270013005dc02ec050304d30140c1034050304bf0140c259c0503028b0140c1374050303b10140c0ecc050305130140c01d4050308210140c1474050301430140c196c050300610140c17f4050300cd0140c17e4050305f50140c17c4050305ed0140c18cc050305eb0140c185c0503026d0140c06cc050303590140c026c050306870140c1c6c0503090d0140c22c4050304cd0140c0834050303010140c0994050305cb0140c051c0d9d) (ReplayFast.packedGroup 3 0x2698116809a6045e0269845a809a6038a026982b8809a610a602698111809a60ad202698477809a60d820269836e809a6044a026980f2809a6051e026980e1809a60af60269804e809a600ea0269847f809a6052602698073809a604d202a5809a80a96122602a5838580a96016202868134c15c404d307850134c08bc04d3022d0134c071404d308530134c15a404d308ef0134c1b0404d306dd0134c089404d308ff0134c1ed404d305f10134c17d404d305f90134c17f404d301c30134c22d404d301e50134c15ec04d302130134c027404d300770134c01d404d301c70134c0eac04d3071b0134c244404d3079b0134c250c04d300b10134c1fb404d3059b0134c0a1c04d3062b0134c087404d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ef0134c1b0404d306dd0134c089404d301e50134c15ec04d302130134c0a3c04d301f90134c0a8c04d307b50134c17c404d305f50134c17e404d305fd0134c09a4052700a50149c029c052707a30149c1e54052705ff0149c1e6c052705fb0149c17dc052705f30149c18e40527083b0149c2194052701510354409a60f6a026982f8809a60f0a) (ReplayFast.packedGroup 1 0x4d307850134c08b404d3022f0134c01d404d301c50134c15c404d308530134c088c04d305690134c15bc04d301c30134c22d404d3))))
def a9 : List (Nat × Nat) := [(3,0x2000fe07e03e41e00d906683201820a80490104060020), (9,0x8003f81f80f907803341900c105f02b815009203f81f40e204902080fc060020), (19,0x8003f81f80f907803341900c105f02b815009203f81f40e20600248104060020), (87,0xf207002b812007f03e81c40d4064030012408a04101f00c0052020), (93,0xfc07a83c81e00e6066830415a091), (123,0xd5e16007903c018a0ae054027812408003f81f40e206e030816009204502080f8060020), (135,0x1e00ae04f024810007f03e81d80e206102a012408a04101f00c0052020), (141,0x1e40f0072031415c0a804f024810007f03e81d80e8071030816009204502080f8060020), (288,0x1e40ae054027812408003f81f40e206403081600a804901800b8050020), (308,0x4001fc0f9078036019a0c806082f816e0ae054024810007f03e81c40c204902080f8060020), (320,0x7f03f01f20f5078039819a0c105702a013c07f03e81c40c004902080f8060020), (323,0xc6a1c508003e41e40f006c03341900be05c02dc15009f04901580a803a), (327,0x1e40f006b033418a0ae054027812408003f81f40ec074038818409204502080f8060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe100c1c26440307089100c1c17fc030705fb00c1c17dc030705f300c1c17bc030701830149c0614052706370149c17c4052708630149c23ac0f6d0185828e80616020e018583b280616017a071e80c1c1e04030700cd00c1c02740307078500c1c08b40307022f00c1c01e40307007700c1c147403070a5500c1c1c6c0307091100c1c02dc0307095d00c1c058412c1015383098054e0f0a015381178054e045a015380e28054e0ae2015380038054e10a6015382b58054e147e0153845a8054e11ce015380c88054e030a01538355823aa024700130091c184c024707850091c08b40247022f0091c01dc024700750091c28fc024701410091c0714024705710091c001c024708530091c22d40247005b0091c013c024700550091c009c0247009d0091c054c0247012300c1c1ed40307012500c1c0f74030703d500c1c18fc0307060900c1c04a4030705f700c1c0ee4030705fb00c1c0374030705ff00c1c1a2c030707ed00c1c212c0307084700c1c03ec030705d100c1c19c4030700a500c1c02a40fe1012583da804960be20125804e80496045a012581178049600ee0125803a8049604d201258143804960c6e012581f580496016201258052804960bf601258304804960e36012582ff8049601f60125842581a2a0247009d0091c01540247004f0091c016c024707850091c08bc0247022d0091c0714024705710091c214c024702230091c15bc0247056b0091c071c024708b50091c0a4c024707bd0091c048c024b008d0092c029c024b08b90092c04940307012900c1c18ec030702a100c1c2194030708f300c1c064c0381012982b6804a60ad6012980c8804a6030608548092c0aa4024b041b0092c05cc024b019100e04048e00aa012383de8048e01aa012383c28048e045e012381168048e038e012383fd8048e013a012380278048e00ea0123828e8048e038a012380e18048e1552012380928048e01f6012384528048e1322012381108048e01ca01238091804a60de601298493804a60c760129820f804a601560129849882512024b07a90092c17d4024b05f90092c1fec024b07670092c1c6c024b09110092c1fb4024b01250094c04a40557062b0155c1964055709310155c1734055700dd0155c1bcc05b5029383c280a4e045e0293811680a4e038e029383fd80a4e009e0293803a80a4e038a029382b880a4e10a6029382b480a4e03860293845a80a4e11de0293836080a4e0dba029380f280a4e0af60293853e80a4e052602ab805280aae014e02ab814380aae107602ab82f8817b20527004f0149c15c4052707850149c22d4052702690149c1eac052705f90149c1eec052705f30149c08bc0527022d0149c0714052708530149c15a4052708ef0149c166c052700d50149c071c052707fb0149c0274052700750149c1474052702230149c070c052702930155c03ec055708a50155c2644055702210155c0394055701230155c28c4055709270155c18ec055704270155c02ac0557093104a240a4e0f0a0293811780a4e045a029380e380a4e03860293845a80a4e0ae2029383b380a4e0e360293848880a4e0162029383f680a4e050e0293831580a4e0be20293849880a4e0bda087a80a9c015402a7004f00a9c016c02a7001300a9c184c02a7000700a9c1e1402a708b500a9c15c402a701530149c0c5c05270269018c4054e0f0a0153845a8054e045e015381168054e038a015382b88054e000e015384298054e0026015383098054e00b6015380278054e00aa015381498054e004e0153804e8054e147e015380a08054e02a602ab813480aae154e02ab819480aae011a08b88149c15ac052705710149c0644141502698117809a6045a026980e2809a610a6026982b4809a60ad6026980e1809a611de02698508809a60d8206dc80a9c184c02a7056b00a9c1e1402a7022f00a9c08b402a701c500a9c22d402a7057100a9c2a2402a707bb00a9c070402a70a0b00a9c17cc02a70a4900a9c29c402a705ef00a9c05ec02a7000504af4009e0c26002782b58009e0f0a002781178009e045a002780e28009e116a002782b88009e11ce002785528009e032208ea8009c1e140027022d0009c08bc002700770009c01d40027051d0009c28fc002701410009c0714002705710009c001c002708530009c15bc002701c30009c22d4002700130013c009c02a7009d00a9c09a402a7029300a9c020c02a707b500a9c0a8c02a700e700a9c0a9402a700a500a9c022c02a709a700a9c03e402a7006100a9c28b402a7051100a9c05cc02a7063f00a9c1aa402a705f700a9c054c055705fb0155c1e8c0bfd02a58393811da054707b50151c1474054703cf0151c0f0c0547063d0151c1824054705110151c17dc054700610151c17ec054700f90151c17fc0547084b03454020e0f0a008381168020e045e0083803b8020e00ea0083828e8020e038e008380e28020e0386008383c08020e14e6008380668020e0232008380728020e01be008380738020e01c2008383d38020e1122008382fa8020e010602a382fc80a8e03ee02a3805580a8e0bfa02a3844780a8e0ce202a383fc8213a052700070149c28fc052701410149c004c052700270149c09a40527009d0149c1e140527022d0149c08bc052700790149c01dc052700750149c1474052701c50149c15c4052708530149c088c052701c30149c22d405270acb0149c022c0527010f0149c1ed4052705f10149c17d4052705f90149c17f4052702930151c039c054709a70151c03e4054701370151c03ec0547011d0151c01840547065f0151c26cc054705110151c0c5c0547094b0151c09c4054700b70151c17ac054706170151c1fdc054706a10151c24a40ff1029383da80a4e0be2029382fa80a4e0bf2029382fe80a4e013a0293828e80a4e159a029381e780a4e07860293830480a4e0a220293803080a4e019a0293807c80a4e109607f68087c29cc021f010f0149c039c0527054d0149c1e9c052706090149c17d405270a910149c17f40bf1) (ReplayFast.packedGroup 3 0x2a984a180aa60bf602a982fb80aa60c6e02a982f980aa60c7202a9834080aa6107602a9847b80aa6128a02a980b0819d2054307b50150c17c4054307850150c08bc0543022d0150c071c054301c50150c23fc054302930150c0f94054306370150c0c64054303eb0150c1734054305cb0150c17ec054300b70150c182405430a310150c17fc0543071b0150c0eec0543068b0150c03ec11950293808380a4e14a2029382de80a4e128e029383f680a4e0c72029382ff80a4e0be6029382fd817da0307078500c1c1aac0307009d00c1c080c0307022d00c1c08bc0307007700c1c088c0307056b00c1c0714030708b500c1c15c4030700d500c1c1e0403070a7300c1c03e40307011900c1c04cc0307))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18381178060e00ea018380e28060e0ae2018384298060e0ad2018380e38060e03860183845a8060e11de018383608060e0b360183836e8060e043a018381128060e03ca018385268060e0af6018381098060e030602a183da80a860be202a182fa80a860bf202a182fe80a86054202a9805280aa6011a02a9805380aa60fe202a983ca80aa60bfe) (ReplayFast.packedGroup 0 0x60e013a018383c28060e045a))))
def a10 : List (Nat × Nat) := [(9,0x4001fc0fc07c83c019a0c806082f815c0a804901fc0fa0710248104060020), (19,0xfe07e03e41ea0f0066830417c0af049018008203a01b00c004001e), (65,0x3f81e40f0066830417c0ae04f824810007f03e81c40c204902080f8052020), (135,0x7903c01a80ae04f024810007f03e81c40c806102a012408a04101f00c0052020), (145,0x4001fc0fc07c83c019a0c806082f815009203f81f40e204902080fc060020), (146,0x38a10007c83c81e00d8066832017c0b805b82bc1500a204f824810007f03e81c40c204901d00c0050020), (148,0x1ea0cd06082ec15e0ad), (169,0x8003f81f80f907803341900c105f02bc15009203f81f40e206002080f8060020), (193,0x8003e41e00d806683201820be05b82bc1500a204f024810007f03e81c40c204902080f8060020), (194,0x5f82f808003f81f40ec074030816408203b), (308,0x1c508003e41e40f006c03341900be05d82e016e0af054028812403a), (329,0x2a014409e04001fc0fa07603081600a805001f00ec050020), (337,0xf205b02b815008003f81f40e2064028012408203e01800b8050020), (338,0x3f81f80f207803341900c105f02d815c0a804f82480fe07d03881840b004902080f8060020)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115803b8045600ea0115828e804560386011583c08045614e60115808780456019a0115808c8045602660115806f8045601ce01158070804560362011580d6804560f4e01158448804560bea011582ff804560bf2011582fd804560bfa011582fb804560c6e011583f1804560f82011580838045601260115835980b2a015f01b90057c06dc015f02070057c1e14015f022d0057c08bc015f00770057c28fc015f01410057c15b4015f056b0057c071c015f08b50057c239c015f08550057c1fa4015f02010057c02bc022b0985008ac0454024701b10091c06b4024703d90091c0f9c02470107049040456147e011581e58045601ce011583c280456045a011581178045600f20115803b804560a3a0115811180456038a011581408045604320115818e80456120e011583508045613660115808a81bf2015f051d0057c088c015f056b0057c144c015f07810057c03e4015f01190057c04cc015f09b30057c02d4015f00af0091c1824024701f10091c00740247008500484004e0f0a001381168004e045e0013803b8004e00ea0013851f8004e0282001380e28004e0ae2001380038004e10a6001382b78004e0ad6001380e38004e03860013845a8004e0026012383098048e0246012580a980496013a012580c1804960ff60125815580496024a01f98052807e6011601f98053807e6058201f980fc80b3e01f202cf851680b3e02e602cf847980b3e032601c08165c041c059707d30165c1c7c059700bd04ff407e60f6a01f982f8807e60bea01f982fc807e603f202cb82db80b2e134e02cb806b80b2e01ca02cb807080b2e112202cb82ff80b2e0c5602cb82fd80b2e0b8602cb82fb80b2e0be602cb831c80b2e107602cb8432824ea058307850160c08bc0583022d0160c0714058305710160c214c058305690160c070c058308b50160c23bc058306c10160c1b74058301e50160c15ec058307a30160c29f4058305ff0160c20ec058305fb0160c18e4058305f702f9404960556012583da804960be2012582fa804960bf2012582fe8049603060125804e804960f0a0125811680496045e0125803b804960a3a012580e38049603860125845a80496024a02c1823b80b060a2202c1803080b06019a02c1807c80b06026602c1848880b06075602c1842580b060c1202c1845180b06126202d28092c1ed4024b05f10092c17d4024b05f90092c0274024b07850092c08b4024b022f0092c01d4024b051d0092c0714024b05710092c214c024b02230092c15a4024b01c70092c070c024b08b50092c23bc024b01250160c1b04058301070160c1b74058309270160c0894058300ab0160c23fc058305bd0160c1fb4058305ff0160c18ac058305fb0160c24c4058305f70160c21ec058305f3031c40aae0f0a02ab811780aae045a02ab80e380aae030602ab83fd80aae00ee02ab80e280aae0ae202ab842980aae044602ab82b780aae0ad602ab845a80aae0a2602ab806a80aae0f0202ab853980aae00d602ab803980aae019a02ab807c80aae023202ab809980aae044202ab807280aae01be02ab807080aae11a602ab844880aae058202ab804680aae014e02ab838880aae0db202ab841480aae0a0a02ab80ff80aae008602ab815580b2e0ba602cb809480b2e037e02cb80c980b2e11e609cc8160c1e140583022d0160c08bc058300770160c2244058305ff0160c17ec058305f70160c17cc058305ef0160c1e04058301330160c03e4058300cd0160c0354058301f90160c02740583051d0160c071c058301c30160c2444058305250160c0704058301930160c0644058308c50160c24c413dd0183804e8060e0f0a018381168060e045e0183803b8060e00ea0183828e8060e038a018382b88060e10a6018381118060e147e0183845a8060e030602c1816080b2e0f6a02cb82f880b2e059202cb805280b2e011602cb809380b2e059602cf828880b3e00c202cf807c80b3e023202cf84c880b3e134e02cf84d980b3e01c202cf844880b3e0bfe02cf82fd80b3e0bee02cf831b80b3e0be602cf809481e82059707b50165c0274059707850165c08b40597022f0165c01dc059700750165c0c5c0597063f0165c0f74059703d50165c02dc059705f70165c1824059701290165c17ec059703b90165c17fc059709910165c1a2c059707f10165c04dc059708470165c04140e11012783da8049e0be2012782fa8049e0bf2012782fe8049e0a3a012781658049e0a22012780308049e019a0127807c8049e0232012780998049e106e012784d38049e030a01278093827fa059707b50165c0c5c0597063f0165c02dc059705f70165c2784059705fb0165c1fc40bfd02c983da80b260be202c982fa80b260bf202c982fe80b26013a02c983c280b26045a02c9811780b2600ee02c9828e80b2608ee02c9828880b2600c202c9806680b2601f202c9838d80b26075602c9805b80b26109602c98190818220583009d0160c1e140583022d0160c08bc058300770160c01d4058302230160c071c058301c50160c070c058305710160c144c058300d50160c1e0405830a730160c01ac058300730160c0334058300f90160c0464058301330160c0884058300e50160c037c058300e10160c2644058305b70160c22440583021f0160c17fc058305fb0160c17dc058305f30160c0a840583008d0160c1c44058306d90160c20a4058305050160c07fc058300430160c0aac058301290160c1edc0583063b0160c17c4058306810160c17d4058300b70160c17e4058307cf0160c17f4058307f903fb40aae0bfe02ab82fd80aae040602ab83d580aae0c6e02ab82fc80aae10c602ab831580aae0b9605d28154c17dc055307a90154c18fc055306370154c04a40f6d004380528010e045a004381178010e00ee0043803a8010e0a3a0043834e8010e020e004384128010e030a0043802180aa60a9a02a9827b8193a054305ef0150c1c6c054307170150c2444054300b70150c08540543095d0150c251c0543063b0150c052c13a9) (ReplayFast.packedGroup 3 0xf180788055e00c2015784748055e0a22015783548055e062e015784a58055e04e2015780f98055e016e015782f58055e0e0e0157830b81a82024b07b50092c17c4024b05f50092c17e4024b05fd0092c081c024b01a90092c049402af09a700abc04dc02af011d00abc0b2c02af063700abc0a5402af05fb00abc1aa402af05ff00abc055c0f450125806f8049601ce0125807080496159a012581e78049604de012581ae80496078a012584f08193a0247009d0091c081c024707850091c08b40247022f0091c01dc024700750091c0714024708b50091c15c4024702410091c046c024700930091c039c024702250091c03ec024706dd0091c086c134d01158103804560f0a0115811680456045e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22d0078c071401e305710078c214c01e302230078c15bc01e301c30078c22d401e300f10091c046c024701230092c0894024b05970092c1b040db900f1804e803c6037200f18103803c60f0a00f18116803c6045e00f1803c803c600ee00f1803a803c60a3a00f18052803c6011600f18053803c6024a00f18151803c601ce00f184d3803c601f2) (ReplayFast.packedGroup 0 0x78c081c01e307850078c08bc01e3))))
def a11 : List (Nat × Nat) := [(9,0x2000fe07e03e41e00cd064030417c0a804901fc0fa0710248104060020), (33,0xe285f82f816009d04001f80f905c02000fe07d03a01a80cc06102c812408203e01d80c8044020), (87,0x7f03f01f20f507803341900c105f82b815009203f81f40e20600248104060020), (120,0x4001f80f9078036019a0c806082fc15c0a804f024810007f03e81c40c204902080c0050020), (138,0xfe07e03c81e00cd06082fc15c0a804902000fe07d03a01c40c204902080c0052020), (147,0x2000fc07c83c81c00b805b02a013c08003f81f40e807103401840b205602a014008203e01d80c0050020), (336,0xbf416007a83b019a0c1051027810007f03e81c40c20580280104058020), (340,0x65e07a83341820b605780e806c02c), (356,0x1f80f206683201820be05b02a013c09204001fc0fa071030816009204101f00c0050020), (357,0x35785f82f80fc07902000fe07d03a01c40c205902b00f807803b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5dd008ac23bc022b00bb04a4403c60f0a00f18117803c6045a00f18000803c6002600f1800c803c614e600f1803b803c6147e00f180a0803c601aa00f1804e803c60f0200f1807c803c60b6e00f1806b803c6113a00f18118803c6043e00f18289803c600d600f18469803c6019a00f18110803c600f200f1828e803c6038a00f182b8803c6000e00f18429803c60ad200f180e3803c6116a00f181b1803c6122200f1838b803c60e3600f18355803c611de00f1810a803c6042e00f1852a803c60d8200f182cd803c60dba00f180e5803c603ca00f1801a803c60cee00f180ed803c60caa00f180e9803c6046e00f184ea8092a00330013000cc027400330001000cc181c00330803000cc1a2c003305ff000cc17ec003305f7000cc1e140033022d000cc08bc00330077000cc01d400330a3f000cc0504003301c5000cc15c400330007000cc214c003301c3000cc22d4003300af000cc006401e307b50078c0f4c01e302550078c17c401e3004b0078c014401e300570078c03ec01e306370078c18fc01e303250078c0a1c01e3097d0078c029401e300930078c244405ad00af83f3802be070600af802580e4a003300190057c004c015f009d0057c0004015f06070057c1e14015f022d0057c08bc015f00750057c0714015f05710057c001c015f08530057c15bc015f01c70057c02bc01e300a50078c023401e300a70078c22e401e300e30078c03c4022b0051008ac0ab4022b0423008ac05cc022b0a610479403c6054e00f1820c803c602e600f18530823ca01c707850071c08bc01c7022d0071c071401c705710071c214c01c705690071c15bc01c701c30071c22d401c708ef0071c1b0401c706dd0071c079401c7057b0071c084c01c708270071c1a0c01c701730071c05440d5100af800c802be002600af8000802be0f0a00af8117802be045a00af80e2802be0ae200af8003802be10a600af82b7802be116a00af80578038e153e00e385518038e02e208068057c0064015f00130057c0274015f00010057c181c015f08030057c1a2c015f05ff0057c17ec015f05f70057c17cc015f05ef0057c1e14015f022d0057c08bc015f00770057c28fc015f01410057c0714015f05710057c001c015f08530057c15a4015f01c30057c22d4015f06ab0057c23bc015f06c10057c166c015f06dd0057c0874015f01e50057c15ec015f0a830057c00d4015f00430057c2294015f00fb0057c2444015f00930057c0b94015f095b0057c21ec015f004b0057c22f4015f063b0057c278c05dd009382b78024e0ad6009380b8824da008707850021c08bc0087022d0021c071c008701c30021c08840087089d0021c08c4008705c30021c1a440ced00358444800d60bae003582ae8067a0033005f000cc004c0033009d000cc000400330785000cc08b40033022f000cc01d400330a3f000cc0504003301c5000cc15c400330007000cc214c00330569000cc15ac003301c3000cc22d400330a43000cc2a6c00330a3b000cc1f9c003308ef000cc1b040033059b000cc1b74003301e5000cc15ec00330a5d000cc07a400330187000cc0694003301f5000cc059400330019001ac0234006b08b9001ac1064006b0057019740066147a001980558006601aa0019804e800660a3a0019838b8006614d60019807d8006601920019828680066114a00198469800660e2a0019801a81062002700010009c181c002707850009c08b40027022f0009c01dc00270a3f0009c0504002701c50009c15c4002700070009c214c002705690009c22d4002708e70009c1164002704d70009c10240027079f0009c182c002704e30009c004c0033013d000cc1e04003308ef000cc03e4003300bb000cc189400330261000cc038c10b10013822c8004e0752001381178004e045a001380e28004e03860013845a8004e00ae0013854b8004e14f6001381aa8004e11de001384f18166a000307850000c08b40003022f0000c01dc000300750000c28fc000301410000c0714000305710000c001c000308530000c088c000308b50000c004c000302070000c06dc000301b90000c024c000301b30000c06ac000301af0000c00040033009d000cc010c003307b5000cc17c4003300190057c0294015f008b0057c0474015f01270057c037c015f00e10057c18dc015f08910057c17fc0bf5001983da800660be2001982fa800660bf2001982fe80066013a0019803b800660a3a0019800c802be0a2200af8030802be019a00af807c802be0e3600af81d5802be016e00af8425802be064206088021c28fc008701410021c1e140087022f0021c08b4008701c50021c15c4008708530021c144c008707810021c29cc0087006b0021c03e4008702210021c0394008700df0021c0384008708d30021c010c015f07eb0057c1f94015f07e90057c053406e5004383c28010e045a004381178010e00ee004384488010e0bfe004382fd8010e0bee004382f98010e01aa0043804e8010e0f020043807c8010e0b6e0043810f8010e02660043808c8010e019a004380398010e00d6004382898010e0446004382b78010e0ada004382b58010e038e004382b88010e0542004380468010e014e004383888010e1052004382828010e008600af831b802be0be200af82f6802be0f6e00af841d802be0d7a00af80a4823ca012700130049c081c012707850049c08b40127022f0049c01dc012700750049c147401270a3f0049c0504012701c50049c15c4012700070049c214c012702230049c22d4012700af0049c0274012701150049c1ed4012700f10049c06c4012701ad0049c0a8c012700e70049c047401270ac50049c024c024705110091c1e6c024700610091c04cc02fd011d83da804760be2011d82fa804760bf2011d82fe80476013a011d828e80476014a011d804580476134e011d807c80476026e011d808e8048e00c2012381658048e0a2203d48049c081c0127051d0049c1e140127022f0049c08b401270ac50049c024c024705110091c033400c1) (ReplayFast.packedGroup 3 0x78d0031c1f7c00c709790031c085c00c704010031c0c9400c708650031c1a4412750037800c800de002600378000800de0f0a00378117800de045a003780e2800de00ee003783df800de14e60037801b8018e0706006383ed81f2a006f0a3f001bc0504006f00d5001bc004c006f009d001bc0064006f0781001bc03e4006f05b7001bc035c006f0785001bc08b4006f0513001bc01ac006f08d3001bc018c006f0a73001bc0004006f0607001bc08bc006f0077001bc0714006f0571001bc001c006f0853001bc15a4006f08b5001bc03c4006f008d001bc1b64006f0541001bc206c006f05fd001bc17e4006f05f5001bc17c4006f07a7001bc21d4006f05ed001bc1edc006f0037008ac1ea4022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ff0009c17ec002705f70009c17cc002707850009c08b40027022f0009c01dc002700750009c147400270a3f0009c0504002701c70009c070c002708b50009c004c0033009d000cc0064006f00370031c1ed400c7036d0031c095400c706390031c17c400c700f90031c03ec00c705f50031c018400c705f90031c145400c705fd0031c0a7c00c7) (ReplayFast.packedGroup 0 0x2700010009c181c002708030009c1a2c0027))))
def a12 : List (Nat × Nat) := [(0,0x10007f03f01f20f006683201820a804901fc0fa0710248104060020), (9,0x2000fe07e03e41e00cd064030417c0ae05402480fa0710248104060020), (26,0x3981ac0c806382f81700b705902b8150036), (33,0x3f81e40cd063030415c0a204f82480fc07103781a80c8041), (73,0x3d41e40e406b03501900c5060827c13a092), (87,0xfe07e030417c0ae05181f808203f), (113,0xed410007c83c01b00cd064030417c0b7054028813e09202b0150082018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x141000cc06c4003306ab000cc06a400330017000cc027400330a73000cc08f4003305b7000cc02940033008d000cc035c00330711000cc1b6400330505000cc15040033081b000cc17f4003305f9000cc17d4003307ab000cc1e9c00330997000cc00cc003307f3000cc153c0089001380008004e0c0e001384018004e0f0a001381168004e045e0013803b8004e00ea0013828e8004e147e001380a08004e038a001382b88004e000e001384298004e0446001380e38004e03860013845a8004e002600198309800660032003783da800de081200378208800de0be20037804e800de0c16003782fa800de0bf2003782fe800de0cb60037830c800de0c420037801b8038e07c200e382888038e019e00e381928038e0ff600e3808e8038e0b2a00e383088038e024a00e38071805260092014983b980526023200608092c0c94024b06070092c200c024b068b0092c17fc024b05fb0092c17dc024b05f30092c18e4024b04090092c2194024b086b0092c05d4024b084d01224038e07de00e380948038e078200e384a98038e0c0e00e384018038e0ade00e382b58038e038200e384038038e024600e380c98038e05ae00e3830f8038e048a00e380848038e13ca087e8067c1444019f05f90067c17f4019f051d0067c014c019f09790067c0184019f00cd03fb400de0f0a00378117800de045a003780e2800de00ee003783da800de0be2003782fa800de0bf2003782fe800de0cb600378310800de0c0e0037845a800de082200378305800de09c60037804e800de100600378300800de00ea003782b8800de10a6003782b4800de0ada003780e1800de11de00378360800de0b3600378312800de0dba00378031800de019e003780f2800de078200378317800de132200378052800de01f600378131800de122200378192800de012602d6800cc004c00330613000cc080c00330001000cc181c00330785000cc08b40033022f000cc01dc00330a3f000cc0504003301c5000cc15c400330007000cc214c0033056d000cc15ac00330513000cc035400330019001bc1e04006f0067001bc01ac006f00f9001bc234c006f00370071c09d401c701790071c023c01c7008d0071c029c01c70a730071c16dc01c707110071c1b6401c7021f0071c035c01c7050d0071c150401c7081b0071c17f401c705f90071c17d401c705f10071c218c01c705ed0071c1edc01c701c10071c1af401c708670071c07b40e59003783c2800de045a0037851f800de02820037800c800de0f0200378035800de0a260037807c800de11a600378066800de002600378309800de000200378303800de100600378345800de0bfe003782fd800de0bee003782f9800de045e0037803a800de038a003782b8800de000e00378429800de0ad2003782b6800de03860037845a800de11de003782cd800de00c600378471800de0f6e003781ba800de0c760037804e800de01c6003782f8800de0d02003782fa800de0bf2003782fe800de12f2078c800cc004c00330613000cc000400330a3f000cc050400330785000cc08bc0033022d000cc071400330571000cc001c00330853000cc071c003308b5000cc0064006f00370092c1fec024b00e30092c0474024b05950092c0494029301bf00a4c049c029306dd00a4c16840293059d02e94049e0b46012782d38174a024b07850092c08bc024b022d0092c071c024b07fb0092c15a4024b056f0092c15ac024b01c30092c0704024b01930092c2ad4024b08f30092c1b14024b00490092c2adc024b01230092c15ec024b07470092c2494024b01a50092c069c024b05890092c1614024b05c90092c063c0d85012382b48048e0ad6012380b58048e034a012382c881b1a023b0613008ec1e14023b022f008ec08b4023b01c5008ec15c4023b0853008ec15b4023b01c7008ec070c023b08b5008ec1b04023b059b008ec1b74023b0063008ec1d34023b0587008ec15e4023b058d008ec1b5c023b06c9008ec05b4023b01bf008ec05d4023b0653008ec03c4023b05cd008ec16a4023b05ad008ec1ba4023b06e1008ec157c0d7500f1833f803c60d2e00f180c581d2201c706070071c1e1401c7022d0071c08bc01c700750071c071401c705710071c214c01c705690071c070c01c708b50071c23bc01c706c10071c1b7401c701e50071c15ec01c700930071c03c401c700a50071c029c01c500f183c2803c6045e00f18116803c6038a00f182cd803c6038e00f183fd803c6013a00f1806a803c601e2011d80df8047602ea011d808a804760442011d82d780476114a011d83698047601e6011d807d8047603fe011d8488804760ffa0236808ac174c022b067f008ac05f40e7500f18117803c6045a00f180e3803c60ff600f1804e803c6038600f184ed803c602b200f180cb803c60b6600f1839d803c602d200f1833e803c60d8e00f18110803c6042e00f18452803c601f6071a8031c0644149500378003800de0f0a00378117800de045a003780e2800de0ae200378429800de000200378009800de00320037804e800de0c260037851f800de0282003782b5800de038e0037801b8018e155a006380948018e00c600f18029803c6084600f18557803c6011a08b88031c181c00c708030031c1a2c00c705ff0031c17ec00c705f70031c17cc00c705ef0031c0c4400c7032f0031c18d400c70ab10031c291400c708bd0031c070400c7017b0341400de0c2600378303800de100600378345800de0bfe003782fd800de0bee003782f9800de0bde003783c2800de045e00378116800de038a003782b8800de10a6003782b4800de0ad60037845a800de0d5600378477800de0d820037836e800de149a00378544800de038200378475800de149200378538800de02f600378002800de12be0037802680aca00330613000cc15a40033056d000cc1e140033022f000cc08b4003301c5000cc28fc003308b5000cc15c4003308e7000cc064400330129000cc292c003304a1000cc166c00330049000cc23bc0905) (ReplayFast.packedGroup 3 0x5f10019c0274006700f90019c03ec006705f50019c090c006705f90019c06c4006705fd0019c0c940067097903c6400660372001980db80066040e00198303800660f0a0019811680066045e0019803b80066147e001980a0800660a260019806a800660f02001980358006600e2001980668006601f20019800c800ce027a0033804e800ce14e6003382db800ce029e0033806b800ce113a00338118800ce03ba00338046800ce0db200338414800ce0a820033800d800ce08c20668800cc081c00330781000cc0464003300f9000cc033400330073000cc01ac003300d5000cc144c003301b9000cc06dc00330607000cc1e140033022d000cc08bc00330079000cc01dc00330075000cc14740033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33806b800ce0db200338414800ce1236003382a0800ce1036003382fe800ce0bf2003382fa800ce0f56003383d4800ce132e003384d2800ce0fe6003380f9800ce0d5202c4800cc081c00330607000cc200c00330785000cc08b40033022f000cc01dc00330075000cc28fc00330141000cc070c003300190019c1ed4006704090019c09540067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x338116800ce045e0033803b800ce00ea0033851f800ce0282003382b8800ce044e00338289800ce01aa00338065800ce14e6003382db800ce014a00338046800ce014e) (ReplayFast.packedGroup 0 0xce013a00338303800ce0f0a))))))
def a13 : List (Nat × Nat) := [(9,0x10007f03f01f20f006683201820be05402480fa0710248104060020), (12,0x3f81f80f907803341900c105f82b815009203f01f40e80710248104060020), (25,0x5f02e016009b04a01fc0fc07c83c01b00cd06082f01740b6058028013c09404901f80fa074038818409204101f00c0052020), (49,0x1d60cd06082bc15a0a4), (103,0x1c08cba0d406402000fa06102a014008a04101b80c004001f), (120,0xee075836817c0b0057827013608e), (138,0x7141e40ee073033417c0b705802bc12408e), (142,0x2000fe07e03e41e00e6070036019a0c806082f816c0af054027c11c041), (145,0x7a836c17c0bb050027c11c03a), (147,0x1ee0e705f02c015e08e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d83e2805b60dda016d82e1818aa017b071f005ec02f40e55015783c28055e045e015781168055e038a015782b88055e000e015784298055e04460157828e8055e0002015783dc8055e0bee0157854a8055e147e015780a08055e012e0157808c8055e1366015780998055e0416015785638055e0f52015780ab805b60a42016d82fa805b60a4e016d80ac820fa02d3014d00b4c1e1402d3022f00b4c08b402d301c500b4c15c402d3000700b4c214c02d3022300b4c000402d3001300b4c1ee402d305f700b4c2a5402d30a3f00b4c050402d3009700b4c006402d3051d00b4c046402d309b300b4c04cc02d3007100b4c01bc02d3006b00b4c144c02d3020b00b4c20f402d308b500b4c1b0402d306dd00b4c089402d3074d00b4c083c02d3015700b4c1c9c02d30a2100b4c148402d3015900b4c20fc02d305f500b4c1e9c02d3087500b4c039c02d3066500b4c1ddc02d3071d00b4c1ccc02d309fb00b4c00ec02d3065f00b4c13ac02d304e704084055e0f72015782fb8055e152a0157851f8055e0282015781058055e0f0a015781168055e0872015785638055e0f52015780738055e0a42015782fa8055e0e16015783f6820fa029b078500a6c08bc029b022d00a6c0714029b057100a6c001c029b085300a6c088c029b000100a6c004c029b07b900a6c17dc029b0a9500a6c28fc029b014100a6c025c029b001900a6c1474029b011900a6c26cc029b013300a6c01bc029b006b00a6c01a4029b051300a6c082c029b083d00a6c22d4029b022700a6c2b2c029b052100a6c0494029b021900a6c0524029b015700a6c1b74029b021b00a6c053402d3054d00b4c149c02d302cb00b4c056402d3083f00b4c17d402d307a700b4c21d402d300e700b4c199402d3096f00b4c1ddc02d3073300b4c170402d3064703a8405660fe20159844880566020a066280a6c08b4029b052100a6c1ee4029b05f700a6c2a54029b009700a6c04cc029b011900a6c01c4029b006b00a6c01a4029b051300a6c088c029b018500a6c29bc029b014d00acc006c02b309ad00acc1414007d015783c28055e045a015782908055e0446015782b48055e0ad6015781178055e0386015781058055e116a015781128055e03c6015780c28055e0af6015785378055e14ba015781008055e029a0157807381a22029b056900a6c15ac029b033100a6c2b34029b00e300a6c16e4029b099f00a6c08a4029b01f500d24052608720149813e8052608e20149819b80526006e0149805b805260a4e014983a9805260bbe014980828190a024b01330092c01ac024b020b0092c20f4024b022f0092c08b4024b01c50092c1b04024b06dd0092c0894024b074d0092c083c024b00370092c2884024b00e30092c039c024b001b0092c197c024b070b0092c1ddc024b07f904274038e0f4e00e385668038e0bea00e382dc8038e107e00e3808281fc2006f0439001bc0cdc006f00e7001bc02dc0e150019828e800660232001984d98006600de00198035800660f72001982fb80066152a00198289800660416001983c280066107a0019832d80066147e0019845a80066088e001981ca80066096a00198236800660c62001984708006601ce0019830480066003600198344800661442001984f6800660eee00198399800660c8e07508009c000400270a3f0009c0504002707850009c08bc0027022d0009c0714002705710009c001c002708530009c15a4002701c30009c22d4002706ab0009c23bc002706c10009c1b74002702250009c07940027057b0009c00d400270013000cc0064006f0781001bc04cc006f00370071c024c01c700e30092c166c024b07e70092c0de4024b038d0092c039c122500e383c08038e026600e3808c8038e01f200e380668038e044600e382b48038e0ad600e381058038e0f0a00e3806b8038e024200e380518038e14ce00e380718049602d6012580f48069201c707b90071c082c01c706370071c0bac01c700cb0071c094401c705f10071c263c01c700bb0071c03740f6d00d781118035e0ad200d782b58035e045a00d782908035e030a00d780658035e02d600d780f4806920197043f0065c1eac019700e70065c20fc019707ed0385400de0f0a00378117800de045a003780e2800de0032003783c0800de02660037801b8032e0fce00cb81bc8032e061200cb81c68032e01ce00cb805b8207a006f0785001bc08bc006f022d001bc0714006f0019001bc1e04006f0133001bc1d84006f006d001bc088c006f0569001bc15ac006f01c7001bc166c006f01cf001bc00dc0197020d0065c299c01970a6f0065c2974019701e90065c16ac0197018d0065c16bc019701870065c0694019705b30065c164c0197058f0065c2004019706e10065c11140197042b0065c07b4019700dd0065c13f41329003780e7800de0f0200378099800de0ec20037808c800de01f200378066800de0f0a00378355800de0446003782b4800de0ad600378117800de045a003780e3800de041600378090800de030a00378537800de14ba003780f4800de031a003782d7800de030e003780d2800de0b66003782c9800de006e00cb80ea8032e0aae00cb82ac8067a006f0445001bc1d8c08550033832a8075200330569000cc15ac00330059000cc013c00330a0d000cc285c00330379000cc29740033016b000cc166c003305b100d24004e0ad2001382b58004e0f0a001381178004e045a001380e28004e147e0013845a8004e11ce001382238004e072e0013802c8004e0b36001385438004e030e0a5c8000c28fc000301410000c1e140003022f0000c08b4000301c50000c15c4000300070000c214c000302230000c15bc0003056b0000c070c000300750000c0004002706070009c200c00270013000cc081c003301b7000cc06e4003300190019c06cc006701ab0019c06bc006702430019c01ac006700710019c0334006700f90019c0464006702570019c027400670033001bc1ed4006f0325001bc0f84006f05f1001bc033c0be9) (ReplayFast.packedGroup 3 0x5710009c001c002708530009c088c002705690009c15ac002708b50009c004c020b0a950082c025c020b006b0082c01bc020b01190082c04cc020b09b30082c0064020b014d0082c05a4020b02190082c055c020b07270082c1484020b010500adc153402b7022500adc149c02b706dd00adc056402b702cb00adc086c02b7083f00adc17d402b707a700adc21d402b700e700adc199402b7096f00adc1ddc02b7073300adc170402b7064703a840416045a01058290804160b2e010583d2804160a3a0105811780416038e010580e18041604160105845a804160ec2010580c28041601960105805e804160452010580828056e034a015b80b58056e0b92015b82bd8056e02b6016d80e4805b603c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x105852e80416031a0a128009c144c002700010009c1ee4002705f70009c082c002707850009c20f40027051d0009c28fc002701410009c08bc0027022d0009c07140027) (ReplayFast.packedGroup 0 0x10582b4804160ad6010583c280416116a0105850680416142e0105850a8041613c6))))
def a14 : List (Nat × Nat) := [(0,0x8003f81f80f907803341900c105402480fa0710248104060020), (9,0x4001fc0fc07c83c019a0c806082f815c0a804901fc0fa07102080c0052020), (12,0x14108003f81f80f907803341900c105b02b80fe07d03a01c40c004802080c0052020), (25,0x1dc0de067832818c0a2049024410804e), (27,0x17e06402d815c09e04001fc0ec071030812007c036), (94,0x17e0be02000fe07d03d01d80e8071030816407c03c), (101,0x7142fc0c805d02b810007f03b01c40c2054026012007c03a), (107,0x1c50bf05f01ea0eb06d832017c0ae04f82000fe07d03b01c40c2059026012008203e), (113,0xe285f815c09e04902000fe07d03b01840ac054026012007c02e), (130,0x3f81f20f5075836c1a80c806082f816e0ae049012008203f), (146,0xe285042000fe07c83c01cc0d806683201700b605702a013c09204001fc0fa07103501840a804801f00e0060029), (164,0x17e06402d815c09e04001fc0fa07803881980c205902a012007c036), (172,0x1ac42f808003f81f40e206a03301580a803c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16982fa805a60a42016980c2805a6114e0169841f805a6130601698154805a60402097280adc04cc02b7022500adc1d8402b7011900adc1e9402b7059b00adc1d3402b7006300adc083c02b7058700adc162c02b7015300adc11ac02b7042b00adc18ac02b70a2100adc037402b7077b00ac4054e0b9a015382e58054e039601d480a2c04ac028b006700a2c004c028b061300a2c0004028b07b900a2c17dc028b051d00a2c1e14028b022f00a2c08b4028b01c500a2c15c4028b000700a2c214c028b056f00a2c071c028b01c300a2c28fc028b005b00a2c013c028b005500a2c0cdc028b02a900a2c1194028b03d700a2c0e14028b027d00a2c18fc028b07fb00a2c0374028b04fd00a2c17b4028b011d00a2c18cc028b05eb00a2c185c028b013900a2c1b74028b05a100a2c1674028b05d300a2c06fc028b019300a2c201c028b06a500a2c0b9c028b00a3042b404e60f0a0139845a804e603c601398093804e60af6013980df8048a025700670095c004c025700010095c28fc0257046d0095c015402a5006780098019e0c26006780008019e147e006780a08019e0f0a006781178019e045a006780e28019e0ae2006780038019e10a6006781118019e0ad2006782b68019e04160067845a8019e11de006783608019e0b360067836e8019e043a006780318019e044a006780f28019e149a006784718019e00ce012b804c804ae0f6a012b81fb804ae077a012b81f1804ae0be2012b8304804ae01ba012b82fa804ae133a012b841f804ae0272012b8345804ae1226012b83b2804ae108e012b803d81fb20133051d004cc088c01330785004cc08bc0133022d004cc0714013301c3004cc082c01330a1d004cc01ac0133006d004cc03e401330119004cc04cc01330761004cc035c013300b7004cc0264025700930095c0444025701070095c1eac025704250095c20fc025700dd0095c1dec0fd90111838f804460e5e0111805580b7201af0513006bc147401af0785006bc08bc01af022d006bc071c01af020b006bc1c2c01af0765006bc088401af00e1006bc1eac01af0425006bc123401af083f006bc037401af04fd006bc224401af070d006bc27d4048d0099819580266067a0099808381cba00cf07850033c08bc00cf022d0033c070c00cf057b0033c084c00cf06ab0033c147400cf02230033c15a400cf01c70033c071400cf005f0033c016c00cf004f0033c286400cf03e30033c109400cf038b0033c1fec00cf00930033c037400cf04fd0033c29f400cf02eb0033c0abc00cf00ab0033c13e400cf066b0033c221400cf01110033c25ac00cf096d0033c1cc40ea9001380008004e0a3a0013851f8004e0282001383c28004e045e001381168004e038a001382b88004e000e001384298004e0446001381058004e116a001380098019e0f6a006781fd8019e078e006781f98019e0be20067802c8019e01ce006782fa8019e107e006780338026607ae0099804b802660232009980998026613660099804c8035e0e4e00d782908035e0fda00d783858035e113200d782938056201330785004cc08bc0133022d004cc071401330571004cc001c01330853004cc088c01330001004cc004c013303fb004cc1474013303c7004cc016401330a3f004cc0504013303f3004cc019c01330097004cc0464013309b3004cc04cc013303d7004cc082c013307b5004cc17c4013305f5004cc20fc013300e7004cc1ee4013305f7004cc17cc01330639004cc0d84013307d9004cc2b2c01330681004cc1484013300b7004cc1c2c01330899004cc149c02b1006781398019e06c2006781058019e0fb2006783dc8019e0bee006782f98019e0c72006783198019e0bd60067830b8019e078e006780738019e00b20067828e8019e0f0a006781178019e045a006780e28019e0ae2006784298019e0ad2006782b78019e03860067845a8019e11de006783608019e0b360067836e8019e044a006780f28019e0af60067804c8019e0636006780498019e059a006780558019e020a0067828a8019e09f20067834f8019e00ce00d780328035e023200d780998035e0e6a00d783988035e01ae012b833d804ae0eb2012b8274825c2020b031b0082c1ee4020b05f70082c17cc020b06390082c0a5c020b08650082c05440d5100998105802660f0a009983da802660be2009982fa80266107e009981e38026600b20099828e80266045e009981168026603860099805b802660e16009980958026602660099809680266026a0099834f802660a2a0099814b80266082e00998166802660e6a00998486802660d4200998290824f20027020b0009c1e14002700010009c20f40027065b0009c28fc002701410009c08bc0027022d0009c071c002701c30009c22d4002705130009c004c01330607004cc0e8c01330981004cc130c013304b9004cc113c0133060b004cc041401330475004cc01440133001b004cc1e040133006b004cc01bc013300f9004cc1ddc013306a7004cc222c0133053f004cc1ccc013301ef004cc08340133009900a2c028c028b04b100a2c096c028b014d00a2c1a84028b060d00a2c0d34028b014500adc170c02b7091f00adc05d402b7093b039f4053609fe014d827381c3a020b00010082c004c020b044f0082c28fc020b04b90082c2604020b03a30082c181c020b05130082c082c020b07850082c20f4020b01410082c08bc020b022d0082c0714020b05710082c001c020b08530082c15a4020b01c70082c070c020b08b50082c1aac020b08ef0082c1b04020b059b0082c1b74020b021d0082c0794020b057b0082c00d4020b01cf0082c0414029b078100a6c01ac029b006f00a6c03e4029b0a1f00a6c139c029b015700a6c0834029b009900a6c053402b704b100adc07bc02b706a100adc076402b705c301a64055e13820157840d8055e10560157829b816da029b098100a6c0e8c029b020d00a6c0264029b00a300a6c12c4029b025b00a6c02ec029b065500a6c10c4029b01d700a6c088413b1) (ReplayFast.packedGroup 3 0x17100b9c0d0c02e705cb00b9c049c02e7067700b9c064402e7021700b9c164c02e7059100b9c026402e7076500d2405c60f0a01718117805c6045a017180e1805c60af6017182d2805c60b4601718112805c60ec2017182b4805c60ade017182b5805c6016e017183b2805c60b7201718114805c602da017180d2805c603ea017182c9805c60fa20171839e805c60b8e017180f7805c603e601718093805c60cee017180df805c60d5202b480b6c089402db078500b6c08bc02db022d00b6c071c02db009900b6c123402db019100b6c172c024d016983b0805a604460169828e805a61366016983dc805a60f0a01698117805a6045a016980e3805a6038a01698105805a60f5201698311805a608d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22300b4c147402d3011900b4c26cc02d3013300b4c01b402d3006900b4c184c02d30a3f00b4c050402d3056900b4c15b402d3056b00b4c1e1402d3022f00b4c08b402d301c700b4c071402d301c300b4c22d402d3057100b4c089402d3076100b4c056c02d3021900b4c168c02d305a700b4c169402d301e300b4c15ec02d3021300b4c05a402e3) (ReplayFast.packedGroup 0 0xb4c144c02d3))))
def a15 : List (Nat × Nat) := [(9,0x10007f03f01f20f006683201820be05702a012407d0388104060020), (51,0x2000fe07e03e41e00cd064030417c0b705402480fe07d0388104060020), (76,0x1f80f5079035819a0c806082f81740af056028812408003f81f40ec071035018409004101f00c0052020), (107,0x5f82e012c09403c819a0c806082f81740af056028812408003f81f40ec071035017809c04802080f8060029), (130,0xd806403041700b7054028812809202400a003c018), (136,0xbe032015809c04001f40f4074038818409003c), (149,0x2000fe07e03e41e00cd064030417c0a804901fc0fa0710300104060020), (156,0x1f20f707a839c1a80c105f02ec15e09f049023808203a), (162,0x2000fe07e03e41e00cd064030417c0a804901fc0fa07102080fc060020), (166,0x4a008a03801800a404c005), (169,0x7903ac1c80de067833418c0af051024810804e), (171,0x3b51abc2e008003e81c40d405002280c005e029), (173,0x5041fc0f707903981c80cd064030416c0af052028812408404001fc0fa071035018409003e01e00e0060029), (180,0x2820fe07e03e41ee0f5078036019a0c806082f816c0af04f02480fe07d038818409004101f00c0052020), (182,0x7e03dc1ea0f2073835819a0c806082f81740af051024810007f03e81c40d4061027012008203e01d00c0052020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8218800b60af6002d824b800b601ba002d827e800b602e6002d8386800b6118e002d8335800b6005a012b80f6804ae042a012b8055804ae0c1a012b817c804ae02c606f0804cc28fc01330001004cc019c013304b9004cc004c01330613004cc147401330785004cc08bc0133022d004cc071401330571004cc001c01330853004cc15bc013301c7004cc070c013300990095c11d4025700490095c014c025704970095c0d34025701290095c1fec0257011d0095c04e4025706dd0095c16840257059d0095c174c025701bf0095c064c025708070095c294c04b50099828e802660f0a0099811780266045a009980e2802660ae200998429802660ad2009982b6802660ad6009980e180266116a00998477802660d82009982cd802660dba009980318026603ca00998526802661432009980498026614a60099812d802660326009980ba8070200cf00130033c184c00cf00010033c1ee400cf051d0033c28fc00cf01410033c1e1400cf022f0033c08b400cf01c50033c15c400cf00070033c214c00cf02230033c15a400cf056b0033c071c00cf01c30033c082c00cf08b50033c019c0133012b004cc051401330097004cc046401330133004cc26cc0133009900b4c1ed402d303f700b4c17c402d3060900b4c17d402d3083f00b4c1a2c02d300d700b4c086402d3089100b4c056402d3088300b4c27b402d3066300b4c083c02d3066b00b4c18dc02d3022900b4c15ec02d300ab00b4c069402d3016501664035e0d8200d782cd8035e0dba00d781128035e0e9a00d783b08035e0b0e00d782c58035e02a603f0804cc1e140133022f004cc08b4013301c5004cc15c401330007004cc214c01330223004cc147401330067004cc28fc01330141004cc000401330145004cc025c01330119004cc26cc0133006d004cc04ac01330013004cc184c01330203004cc071c0133020b004cc026401af07fb006bc047401af0219006bc035c02d3022500b4c1b7402d305a100b4c167402d3067d00b4c174c02d3020100b4c064402d3017300b4c107402d3086300b4c040402d305f500b4c0564107d00d7810c8035e0f0a00d781178035e045a00d780e38035e0ff600d781118035e0a3a00d7808c8035e136600d780998035e0f4a00d780e18035e116a00d782b88035e0ec200d7806b805a602d2016d8107805b603c6016d80ac805b60dba016d8315805b60b3a016d82cf805b60b86067680b4c088c02d3051d00b4c26cc02d3056900b4c15ac02d3078500b4c08bc02d3022d00b4c071402d301c300b4c22d402d3057b00b4c024c02d3016900b6c04a402db016b00b6c044402db022900d2405a60f0a01698117805a6045a016980e3805a60ff6016980e2805a603860169845a805a60ae2016980b6805a6091a0169836e805a60b9a016982e1805a60b3e0676806bc04cc01af0761006bc147401af0119006bc26cc01af00cd006bc082c01af0785006bc20f401af07a5006bc08bc01af022d006bc071c01af01c5006bc070c01af0a67006bc1d7401af09a3006bc1d9401af0185006bc244401af0891006bc213c01af062b006bc1fe401af0931017b402660f0a0099811780266045a009980e2802660ae2009980038026610a600998111802660a3a0099803380266147e009980a0802660002009980a280266012e0099808c8026613660099809980266019a009980368026600d200998095802660026009983098026604160099841e802660ad2009982b580266116a009980b4802660dba00998360802660b42009982ce802660b3e009982ca8026604320099804c8035e0af200d781078035e0e8e00d7806b805f60a9a017d8304805f602f2017d80ac805f6107e017d82fa805f60f56017d82f8805f60252017d80d3805f60f6e017d8100805f601ba017d827e81c4a02b3022f00acc08b402b3089100acc01ec02b1017984f681f4a01af0223006bc147401af0097006bc046401af09b3006bc04cc01af00f9006bc01b401af006b006bc01a401af07b9006bc17dc01af05f3006bc15a401af056f006bc15ac01af0785006bc08bc01af022d006bc071c01af0171006bc035c02f3012900bcc069c02f3018900bcc069402f3020100bcc07d402f3074500bcc05cc02f301f700bcc058402f3041d00bcc0dbc02f3032b00bcc18ec02f300b700bcc1cf402f3063300bcc1a0c02f3086704794035e0ec200d783c28035e045e00d781168035e038e00d782468035e067a00d782e58035e016e00d782e98035e032200d680b8c04cc02e3011900b8c033402e3022300b8c041c02e30a6700b8c267402e3018500b8c1cbc02e3021f01504026604460099828e80266136600998105802660f0a0099841e80266045e00998116802660386009982bd8026604260099804c805c60a9a01718304805c602f2017180b8805f61346017d84f6805f6109e00ec80bcc147402f3056900bcc15ac02f3078500bcc08bc02f3022d00bcc070c02f3020b00bcc04a402f30a5d00bcc080402f3017300bcc107402f307b700bcc040402f305f100bcc17d402f3083f00bcc1e8c02f3007b0448405ce01ba0173827e81c4a02e3022f00b8c08b402e301c300b8c082c02e3046500b8c1eac02e3010100b8c20fc02e307a300b8c01ec112100ed828e803b6134600ed84ce803b6135200ed84f6803b601da017181d5805c60a4e0794804cc1e140133022f004cc08b4013301c3004cc15ec01330569004cc15ac013301c7004cc1d8401330171004cc0d0c013305cb004cc19dc013305d3004cc085c01330593004cc164401330191004cc1d94013301a5004c405c60ec2017183c2805c6045e01718116805c60386017182bd805c60a3a017182b4805c60ad60171805b805c60eca017182dc805c60452017180b8805ce02520173852e805ce034a01738100805ce03ea017382c9805ce0fa2017380f7805ce0cee01738215805ce01ba0173827e81c4a02e3078500b8c08bc02e3022d00b8c071c02e3009900b8c123402e3019100b8c172c0ba5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d808c800b6005a012b823a804ae01ba012b810c804ae1056012b83bd804ae0cd6012b810a804ae0152012b8055804ae0f26012b83ca804ae05f2012b80b0804ae0126012b812d804ae069a012b84ef804ae0f2e012b815c804ae03ea05e4806ec181c01bb0803006ec15c401bb0853006ec088c01bb056d006ec1b0401bb059b006ec1b7401bb0063006ec1d3401bb0431006ec083c01bb00dd0095c1dec0257066b0095c02a40f29002d84c0800b607f6002d828e800b60f0a002d8117800b6045a002d80e2800b60ae2002d8429800b60446002d82b4800b60ade002d82b6800b60ad6002d80e3800b60386002d845a800b611de002d8360800b60b36002d836e800b600c6002d80f2800b6149a) (ReplayFast.packedGroup 2 0x1381058004e0f0a001380008004e107a0013828e8004e147e001380a08004e045e001381168004e038a001382b88004e000e001384298004e0446001380e18004e116a00138009800b60c26002d8033800b60c0e002d81fd800b60972002d8401800b60132002d83c0800b600ca002d8034800b600da))))
def a16 : List (Nat × Nat) := [(9,0x8003f81f80f907803341900c105f02a012407d0388104060020), (107,0xbf04001fc0f907903c01cc0e406c03341900b805b02bc1500a204902100fe071030812007c028), (110,0x35785f02000fe07c83c81e00e6072036019a0c806082d815e0a805102000fc07d038818409003c), (118,0x1d58d5e17e0be058010007f03e81dc0e807103301840bc05a0228104076020), (172,0x1ac438a17c04001fc0fa07103501980ac03c), (184,0x5fa0a083d419a0c1051027810007f03e81d80e206102080f8076020), (185,0x9601f40e203c01800b4054029), (188,0x75635785f01f808003f81f40e807103301840ac03b)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1980d580066035e0019804b8006600d2001980358006602320019800c800b60c0e002d81d1800b607f6002d84c0800b60972002d81a6800b6092e002d823a800b60a26002d806e800b6132e002d83b9800b60432002d8415800b61036002d83bd800b600fe002d83bb800b61072002d8010800b6002a067a800cc004c00330207000cc28fc00330141000cc000400330011000cc06bc00330097000cc04cc00330119000cc0334003301ab000cc06cc003301b9000cc06dc0033020b000cc1e140033083d000cc147400330007000cc22d40033022d000cc15c40033003d000cc0064005b079b0016c0e1c005b083701c640066012e00198099800660a3a001983c280066045e0019811680066038a001982b88006610a6001980e380066116a001980168006604320019806b800660a2600188016c04cc005b01190016c03e4005b00cd0016c1ee4005b05f70016c17cc005b020b0016c1e14005b083d0016c088c005b022d0016c00b4006f0171001bc1534006f0609004c400b60a3a002d84d9800b60416002d841e800b6045e002d8116800b6038e002d83d5800b6067a002d8249800b6107e002d805b800b60c12002d8345800b61122002d8063800b61106002d829b800b60cd6002d8061816da00330571000cc214c00330223000cc0464003309b3000cc15b4003306c1000cc056c0db900118009800460372001180db80046040e00118105800460f0a0011800080046107a0011832d80046147e001180a080046045e0011811680046038a001182b880046000e00118429800460446001180e380046116a00118008800660c0e001981fd8006613020019826180066097200198227800660c1600198289800660f02001980358006600de0019800c800b6092e002d80d6800b60352002d81a6800b608ea002d800d800b60eee002d80a6800b60d4e002d835082412003303fb000cc1e0400330119000cc03e40033044f000cc181c00330a65000cc1dcc0033016700ab400460026001181038004600020011851f800460282001183c280046045e0011811680046038a001182b880046000e001184298004604460011800c80046005a0011801b80046035a00118033800460b2e0010801bc1e14006f022f001bc08b4006f01c5001bc15c4006f0853001bc088c006f051d001bc081c006f0097001bc0464006f09b3001bc04cc006f00cd001bc082c006f0a3f001bc03b4006f0037001dc0f8c0077018500ae400de02660037808c800de019a00378117800de045a00378289800de02de00378073800de1226003783d5800de08ca00378065800de107e00378510800de00f608908008c1e140023022f0008c08b4002301c50008c15c4002308530008c088c0023051d0008c081c002300970008c0464002309b30008c04cc0023020b0008c1bbc002300670008c086400230011001bc1ed4006f03c7001bc0f5c006f031b001bc17c4006f00e7001bc02dc006f05f5001bc1c2c006f083f001bc040402b100118033800460432001182da800460f0a0011811780046045a001180e2800460ae2001184298004604460011828e80046012e0011808c800461366001180378004600d60011810580046116a00118113800460a2600118008800de0a9a00378112800de0dba0037810d800de006e003b8107800ee02b2003b841f800ee0bea003b83d3800ee0f52003b843a800ee01ce003b8332800ee10ee003b84b7800ee0eee003b8399800ee0c8e0750801bc1534006f0097001bc0464006f051d001bc1e14006f022f001bc08b4006f01c3001bc15ec006f0213001bc00dc007700b1001dc02dc0077011f001dc0c1c0077026b001dc1cdc007706630327400de012e00378066800de0f0a00378116800de006e003b8291800ee0a420718801bc1534006f0609001bc025c006f00f9001bc082c006f0785001bc20f4006f022f001bc08b4006f01c3001bc00dc00770101001dc1e8c00770795001dc20fc00770883001dc17d4007709a103d3400de012e00378099800de02920ac08008c144c0023051d0008c025c002301190008c26cc002301330008c03e4002300710008c01a40023020b0008c1e140023083d0008c08b4002300370008c2b54002305210008c02f40023054f0008c182400230011001dc1fbc007700c1001dc0314109d0011801b800460f72001182fb80046045e00118116800460e1600118073800460f4e0011831e8004604f6001181bb80046066200118071800460bea001182f6800460f2e00118008800ee107e003b8319800ee007601258383804961122012582f5804960042012582798049600fe0125830b819ea00cf07850033c08bc00cf022d0033c071400cf05710033c214c00cf02230033c147400cf00970033c046400cf09b30033c04cc00cf020b0033c22d400cf06c10033c1b7400cf02250033c1d3400cf00370033c083c00cf05110033c2b5400cf05210033c049400cf00e30033c0c6c00cf00e70033c02dc0e15002d83c2800b6045e002d8116800b6038a002d82b8800b610a6002d8111800b60032002d80db800b6040e002d851f800b60282002d80d8800b60352002d80168019e0266006780768019e14de006783b28019e00ce012b805b80c2201db00f90076c082c01db083d0076c08bc01db022d0076c071401db08530076c088c01db08b50076c153401db02250076c182401db06dd0076c086c01db06c10076c086401db00990076c10fc01db07ab0076c268401db083f0076c220c0d150099809980266023200998066802660a3a009984cb802661346009984f680266109e00ec8033c1ee400cf05f70033c17cc00cf01710537400b60a3a002d82b6800b60ad6002d83c0800b600c2002d8547800b6078e002d818d800b607c6002d8281800b610aa002d8073800b6016e002d8083800b60402002d84d4800b602620044800cc081c0033020b000cc1e140033083d000cc28fc00330141000cc22d40033022d000cc0fcc00330781000cc0064005b01b10016c06a40079) (ReplayFast.packedGroup 3 0x1181178004600ee00118302800461006001180e2800460ae200118429800460ad20011851f80046116a001184738004608ae001181d380046080e00118056800460c62001183cf8004600b200118073800460cb6001182fe800460bf2001182fa800460be2001182f6800460022001384778004e09020013800d8004e13260013812f8004e05e2001385308004e0a36001380bd8004e119a02bc8008c1814002304d50008c182c002304e30008c02ec002306250008c097c0023001f04c940006147e000180a0800060f0a0001811780006045a000180e2800060ae2000180038000610a6000181118000604160001845a800060a3a0001800080046107a0011800980046040e00118008800660366))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x22d0016c0714005b059b0016c15a4005b056b0016c145c005b00190016c23c4005b01e90016c061c005b01a50016c059414490019828c8006614660019845b8006603c2001980a5800660cae09d48009c15a40027056b0009c01640027004f0009c29b400270a7f0009c0e04002708f10009c05ac0027059b0009c16c40349001183c280046045a) (ReplayFast.packedGroup 0 0x5b07850016c08bc005b))))
def a17 : List (Nat × Nat) := [(0,0x4001fc0fc07c83c019a0c806082a012407d0388104060020), (8,0x8003f01f20f006c03341900c105702a012408003f81f00e20600248104060020), (9,0xfe07e03d41e40e6072036c17c0ae03f81f008203f), (12,0x7e03d41e40e606d83341820ba05101f008203d), (22,0x7e03d41e40e606d83341820be05101f008203d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83008002e038a000b84298002e0ad2000b80e18002e116a000b84778002e04d2000b83608002e0f56000b836e8002e0bf2000b80f28002e0bfa000b83178002e014a08488004c000400130a3f0004c0504001307850004c08bc0013022d0004c0714001305710004c001c001308530004c0024001703b70005c104c001709690005c0a34001703b50005c1314001704d90005c118c001708210005c01dc001700790005c02740017065b0005c1efc001705fd0005c289c001705f90005c2294001705f50005c03bc001705f10005c17b4001706330005c17ac001706170005c1324001702670005c0044001702070005400460f0a0011811780046045a001180e28004600ee001183df80046144e0011806a8004602be00118046802ea001704630005c0edc001707850005c08bc0017022d0005c071c001701c30005c22d400170a6d0005c29fc0017004b0005c0144001706950005c05d40017048b0005c048c0017097d02bd400260002000983028002610060009834580026147e000980a0800260f0a0009811780026045a000980e2800260ae2000980038002610a6000982b7800260ada000982b58002604160009800880026107a000981fc80026089a0009825b80026050a000984ac80026107e000982898002600b2000982f5800260bea0009830b800260be2000982f6800260012000b80db8002e0372000b80058004e00560013850e8004e00c20013842a8004e0a2e001383498004e092a001380a58004e034206e68005c039c001700590005c144c001703a10005c0e7c001706050005c1e140017022d0005c06c4001701a90005c1a04001704950005c02dc001705170005c283c001707410005c176c001706a10005c04340017006b0005c139c143d0009830280026100600098345800260416000983c280026107e000982fa800260be2000982f680026050a000984ac800260bd60009830b80026089a000980738002600b2000981fc800260a26000981d080026147e0009825b80026107a0009811780026045a000980e2800260ae200098429800260ade000980e38002603860009845a800260026000982398002600560009856b8002600c20009812c800260a120009828d800260d260009800d800260012000b8005800d6069600358498812ba00370259000dc028c0037001b001ac0a14006b0959001ac17ac006b0617001ac0e84006b0a03001ac2204006b02b7001ac219c0f0d002b8239800ae0036002b8073800ae0c0a002b82b6800ae0ad6002b8035800ae00de002b8510800ae0eee002b80a6800ae10ee002b8445800ae1036002b8100800ae005600358407800d6085e0035812c800d6032a08548009c1134002700e70009c0164002703a10009c0fe40027020b0009c1e140027083d0009c1814002708030009c08bc0027022d0009c0714002705710009c214c002705690009c071c002701c30009c22d4002706ab0009c23bc002706c10009c166c002706dd0009c0894002701e50009c15ec002700350009c00b4002701cf0009c176c002700cd0009c04cc002707610009c1c2c002704af0009c085c002700b70009c213c0027034b0009c1484002706910009c0eac0027020d00ec4004600020011830280046100600118345800460bfe001182fd800460bee0011851f80046028200118003800460f0a0011811780046045a001180e280046116a0011803a8004600ee001183df8004600220013804e8004e006e00138009802c6152a00b18058802f6017a00c183da8030607be00c182f880306081e00c182fa80306014a00c18045803060bf200c18380803060bfa00c1809b8030601f600c18427803060f2a00c18384803060a620670805ec1e14017b022d005ec0354017b08a5005ec02ec017b00fb005ec023401a100b18000802c60c0a00b18401802c60d1600b182ff802c60bf600b182fb802c6002600b1854a802c60f0a00b18116802c6045e00b1803b802c6038a00b183df802c6006e00b18003802c6147e00b180a0802c6002200b1804e802c60be600b180e3802c60ae200b18058802f6011a00bd8045802f6014e00bd8380802f601f200bd805d802f606d600bd81ef802f60c7200bd814e802f60a2200bd8030802f60a3600bd828c802f605aa00bd8433802f6077e00bd8530819d20177009d005dc1c04017700f3005dc144c0177003b005dc14240e2100b18000802c60c0a00b18401802c60d1600b182ff802c60bf600b182fb802c6002600b1854a802c6000e00b1851f802c6028200b18008802c60f0a00b1845a802c6045e00b18116802c6081e0ac68009c0004002707850009c08b40027022f0009c01dc002701c50009c1efc002700370009c001c00270a3f0009c0504002700110009c0274002700790009c01d4002706050009c200c0027068b0009c17fc002705fb0009c17dc002705f30009c004c016302070058c06c4016301a90058c0264016307b50058c09e4016303690058c0f44016303230058c18e4016303ed0058c17c4016300b70058c17d4016305f90058c17f4016300ad0058c0dac016306330058c1a84016305eb030b402b6125200ad840d802b6121200ad8086802b6025e0708804cc144c013300d5004cc22940133003b004cc03e4013300f3004cc1424013301d1004cc02340e21001380008004e0f0a001381168004e045e0013803b8004e038a001383df8004e006e001380038004e147e001380a08004e0022001382b88004e10a6001382b48004e03860013845a8004e11de001383608004e0dba001381128004e03ca001382bd8004e002600998033802660fce009981c88026606d60099828b800ea00cf07850033c08b400cf022f0033c01dc00cf00750033c181400cf08030033c071400cf059b0033c00b400cf021d0033c00ec00cf07b50033c17c400cf05f50033c17e400cf05fd0033c206c00cf084f0033c225400cf01370385400ee0bb6003b807c82292006f0605001bc289c006f0a39001bc1e9c006f05fd001bc17e40be9) (ReplayFast.packedGroup 3 0x5690009c15b4002701c50009c28fc002708b50009c15c4002708e70009c04a4002700630009c05dc002708ef02cd4002e0012000b83098002e0002000b83028002e147e000b80a08002e0f0a000b81178002e045a000b80e28002e0ae2000b80038002e10a6000b845a8002e00be000b802d8002e009e000b802a8002e004e000b80058004e07be0013813480fb2001707850005c08b40017022f0005c01dc001700750005c200c0017068b0005c17fc001705fb0005c0714001705710005c214c001700d50005c002c002707a90009c0aa4002705f50009c13f4002705f90009c17f4002708490009c28e40027008d0009c2294002700f303884002e045a000b81178002e00ee000b803a8002e1006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b845a8006e11de001b83608006e0dba001b81128006e03ca001b82bd8006e00ce001b80168006e0442001b85178006e1472001b83d98006e0bfa001b82e58006e0bf2001b808a8006e0bea001b80df8006e0326001b82f88006e11e6001b82f68006e0f6a001b841d8006e01aa001b80538286a002707850009c08b40027022f0009c01dc0027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b82b88006e10a6001b851f8006e0282001b80008006e0012001b83098006e0016001b80098006e00ee001b83df8006e0c0a001b82b48006e0ade001b80e38006e0386) (ReplayFast.packedGroup 0 0x6e000e001b83c28006e045e001b81168006e038a))))))
def a18 : List (Nat × Nat) := [(4,0x4001fc0fc07c83c019a0c806082b81500920388104060020), (5,0x2000fe07e03e41e00cd064030417c0a804901fc0e204902080fc060020), (8,0xaa80fe07e03c019a0c104001f80f8071030812408203e01800bc052020), (9,0x2000fc07c83d41e00d8066830417c0af054028810007f03e01c40c004902080f8060020), (13,0x2000fe07e03e41e00cd064030417c0b705402480fe0710248104060020), (27,0x71507f03f015c07f03e01c40de064), (29,0x3c0100071037018409204101f00f0052020), (76,0x76a07802e810007f03881b80c806102a012408a04101f00c0052020), (86,0xed46af04001fc0e206e03201780a003e01d80c005e00e), (93,0xf004001c40dc068030812408203e01800a4040008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x595000ac1b74002b04fd000ac183c002b05a1000ac1674002b00d9000ac19f4002b05b7000ac0804002b00f503894004e040e001383c28004e045e001381168004e038a001380008004e0016001382628004e00ee001383df8004e03860013803a8004e0f62001384b48004e1042001382708004e147e0013826c8004e013a001382098004e01aa001381db8004e0012001382b88004e000e001384298004e0ad20013845a8004e11de001383608004e0c4e0013836e8004e03ca001385268004e0af6001383168004e148e001380528004e0102001381ad8004e1506001381638004e000a0013848781c8a001700090005c0004001706050005c28fc001701410005c001c0017020b0005c1e140017022f0005c08b4001705710005c002c0027083d0009c0fe4002704b70009c0a14002704c10009c25640027039f0009c144c002705eb0009c185c00270013000ac006c002b01b3000ac06ac002b01af000ac0d2c002b0495000ac017c002b0473000ac02dc002b0517000ac28e4002b05db000ac01ec002b007f000ac14dc002b006b000ac2504002b0779000ac005400cf0021033d4006e0ae2001b83c28006e000e001b80008006e0012001b80058006e0026001b81fc8006e0a26001b851f8006e096e001b81058006e107a001b83028006e0282001b81178006e045a001b80e28006e10a6001b80e38006e0036006782398019e005a0067802f8019e0252006782178019e143a0067828c8019e09fa006780368019e01f2006780998019e1442006780338028e103600a3829c8028e0a6e07028033c036400cf07030033c1c4c00cf021b0033c152c00cf06dd0033c08940b7d005f82398017e0a26005f83028017e092a005f828b8017e0bb6005f807c8017e0266005f85108017e00be0067840d8019e0a720067829b81c0a00bf010d002fc245c00bf0921002fc089400bf0547002fc1b7400bf021b0381400b60cb6002d8301800b60a26002d81d0800b60c0a002d83c2800b6045a002d8110800b6145e002d851c800b6095e002d829c800b60a6e002d82e5800b60c36002d8035800b601f2002d83bb800b60b6e002d80ff800b60146002d82e9800b603260258800dc15c400370785000dc004c00370285000dc2564003705eb000dc185c00370605000dc22d4003704c1000dc182c003703f9000dc144c0037020b000dc20f40037065b000dc0e8400370a3f000dc12dc0037022f000dc08b4003701c5000dc214c00370569000dc15b4003701c7000dc23bc003706c1000dc166c003706dd000dc087400370063000dc089400370a4d000dc10bc00370a1d000dc125400370519000dc13f40037006b000dc01b400370133000dc1d84003704af000dc1734003705cb000dc045400370193000dc0964003700a3000dc23e4003709eb000dc216c003709dd000dc1a340037053d03884004e07420013845a8004e040e001380278004e00aa0013824a8004e04d204728005c0024001700010005c181400170a3f0005c0504001707850005c08bc0017022d0005c0714001708b50005c01d4001700770005c1efc0017000b0009c081c002701ab0009c06bc002701770009c004c0037036b000dc1e64003707e1004c4004e0f0a001381168004e045e0013845a8004e147e001380048004e0016001380d98004e040e001380a08004e035e001380008004e0356001380fd8004e01160013803b8004e02ee001380478004e0026001b81ef8006e07da001b82888006e0a2e001b80308006e00e6001b80668006e01f2001b80998006e005a07008009c1e140027022d0009c22d400270a3f0009c002c002702070009c0504002700090009c06ac0027022f0009c01dc002700010009c06bc002701770009c06cc002701c50009c1efc002700750009c1814002705710009c001c002708530009c071c002700990009c088400270a2f0009c28e4002707b30009c17f4002705cb0009c00ac002705f90009c00d4002707ab0009c19dc002705170009c085c00bd000b83c28002e045a000b81178002e00ee000b80048002e0002000b83028002e1006000b851f8002e0282000b80e28002e0ae2000b80038002e10a6000b83098002e0016001380098006e003600678033802f60f6a00bd81ef802f60be200bd8288802f60bea00bd82fc802f60bfa00bd851c802f6016200bd8030802f60a2e00bd828c802f607da00bd809480efa0163009d0058c0334016300f90058c0eac0163008b03804019e000e006783c28019e045e006781168019e038a006782b88019e10a60067851f8019e0282006780008019e0012006783098019e0016006780098019e00ee0067803a8019e0c0a006784018019e0d16006782ff8019e0bf6006782fb8019e0be60067806a8019e00ce00b1804c802c6007600b1805d802c6025200b1828c802c603d600b18002802c6144a00b1831d802c60d72083a8033c006c00cf00070033c1e1400cf022f0033c08b400cf01c50033c15c400cf08530033c28fc00cf01410033c000400cf00090033c184c00cf000b0033c004c00cf00770033c1efc00cf06050033c071c00cf01c30033c22d400cf02210033c28bc00cf0a390033c1ecc00cf05fd0033c172c00cf05f90033c17d400cf05f10033c00ac00cf00350033c19dc00cf02170033c170c00cf005f0033c145c00cf05190033c1eac00cf012903db4017e0f0a005f81168017e045e005f803b8017e0c0a005f851c8017e0bfa005f82fc8017e0bea005f82f88017e01aa005f82898017e013a005f82ed8017e00d6005f80398017e019a005f80998017e0e36005f80168017e011a005f80948017e0e22005f827e81eda006b059f001ac16940db9002d803b800b60c0a002d851c800b60bfa002d82fc800b60bea002d83d4800b60f56002d8280800b60be2002d82f6800b601c2002d806f800b600ea002d84a3800b603f6002d805b800b6014a002d83e7800b60ce2002d83fa81fca005706c10015c166c005706dd0015c1d34005705870015c162c02a5) (ReplayFast.packedGroup 3 0x513000dc02ec00370543000dc16dc003700f9000dc03cc00370061000dc14240e21001583c280056045e0015811680056038a0015803b800560f7e001582898005612d2001581db800560b36001583138005600c60015821b800560a320015827e800560076001582ed800560a820015803581dc2002707850009c08bc0027022d0009c0714002700010009c002c002704c50009c01dc002707bf0009c28fc002704d90009c0274002704130009c0354002709690009c0edc002700090009c0504002705710009c001c002708530009c071c002701c30009c081c0027005d0009c004c002b048b000ac0124002b0053000ac12a4002b035b000ac04a4002b07fb000ac0474002b0139000ac10dc002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x180e2800060ae2000180038000610a6000182b7800060ada0001851f80006116a000180a0800060002000980048002e0016001382098004e12d2001382628004e09b20013803b8004e0f7e0013800980176002a005d82ca801760c1e005d800d8017603d6005d800180176000a005d813380176058e005d80bd81b2a0037009d000dc03540037) (ReplayFast.packedGroup 0 0x60f0a0001811780006045a))))
def a19 : List (Nat × Nat) := [(0,0x2000fe07e03e41e00cd06403041500920388104060020), (10,0x7f03f01e40f007303341820af05202000fc07c038818409204101f00c0052020), (13,0x7802000e206b030812408203e01800a4040008), (21,0x4001fc0f907903c01cc0e406c033c19a0c805c02d815e0a8051024810804e), (22,0x6af07f03f01900c105f02bc12408404001fc0f8071037818409004101f00c0052020), (26,0x2000f9073836018e0b8), (88,0x3811abc28208003f81c40dc0610248114060020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4490007c144c001f06090007c17d4001f00610007c1854001f05f10007c01a4001f006b0007c01b4001f006f0007c0334001f01190007c04cc001f06b10007c17b4001f06330007c17ac001f06170007c0194001f00e90007c11bc001f00670007c20dc001f014d0007c1244001f01ad0007c210c001f00b70007c1a84001f068f0007c1f44001f07070007c13d4001f000f033d40196097600658304801960c2a0065835880196112e0065810580196107e006582fa8019608920065841e801960966006581fa80196045e0065811680196038a006584298019600ca007f8237801fe00ce007f841b801fe0922007f803f8021e0a6e0778803fc196c00ff0569003fc15ac00ff089b003fc028c00ff0689003fc1cdc00ff0201003fc08a4034d0065825d801960c120065830a8019604160065841e801960cb6006581cd8019607ea0065811780196045a006580e28019610a6006582b4801960ad6006580e18019611de00658360801960b360065836e80196043a006581128019603ca006582bd8019600ba006584e480196092200658478801960402006580c38019612e6042c802ec226c00bb09b7002ec244c00bb001f002ec124400bb08f1002ec08040b81003182b8800c60f0a00318003800c6045e00318116800c6038a00318429800c60ad6003182b4800c6000200318004800c6147e0031809d800c60a3a00318111800c60ade003180e3800c603860031845a800c600ea0031803b800c600ba003180db800c603720031805c800c600fe003180cc800c600c200318032800c600d600318037800c600e200318066800c602660031803d800c60062008783da8021e12aa008782f88021e0bea008782fc8021e0bfa008780478028a0063007b0018c15b40063056b0018c00c4010f01ad0043c22ac010f06090043c1854010f0087005ec028c017b05fd005ec17e4017b05f5005ec17c4017b07a7005ec1ea4017b09ab005ec1a24017b04fd005ec0804017b085503db4028e0d6200a3842781662010f008f0043c17f4010f05f90043c17d4010f07a70043c019c010f089b0043c1914010f071b0043c0224010f0087036c4023e0d62008f832d8023e00be008f84278023e1136008f804f8023e0ce2008f84868023e049e008f810a8023e05c6008f80a381a6200f7008f003dc023400f7008b003d401fe0372007f83c2801fe045a007f8117801fe00f2007f803b801fe0a3a007f844b801fe0bfe007f82fd801fe0bee007f82f9801fe0362007f80d4801fe00fe00a383da8028e12f600a381e68028e04ee00a384aa8028e063e00a381f48028e0be200a382f58028e016e00a380838028e0bea00a3830b8028e0bf200a383508028e0bfa00a3832d8028e113600a383a08028e103e00a3828a8028e025a00a3814d8028e11fa00a380f981aa200ff01a9003fc06c400ff0785003fc08b400ff022f003fc01dc00ff0075003fc147400ff01c3003fc082c00ff0513003fc018400ff0239003fc01ac00ff0073003fc033400ff0119003fc04cc00ff008f003fc023400ff008b003fc1c4400ff06d9003fc22ac00ff0505003fc13f400ff0609003fc185400ff06b1003fc017c00ff0235003fc17f400ff00b7003fc17e400ff020903d5401760f0a005d811680176045e005d803a801760ae2005d800380176038a005d8429801760ad6005d82b4801760002005d800480176147e005d809d801760a3a005d80e180176116a005d815d8017600ba007f81b2801fe0332007f8047801fe011a007f8045801fe00c2007f8035801fe00e2007f8066801ee00f6007f83da801fe12aa007f82f8801fe0d62007f82fa801fe00be007f82fe817e200f706d9003dc019c00f705f5003dc17e400f705fd003dc017c00f706b1003dc185400f7024d003dc12140c110067843a81ea200bf084f03c6401760ae2005d83c280176000e005d811780176045a005d80e28017610a6005d82b5801760ad2005d8000801760012005d851f801760276005d815d8017600ee005d803a801760a3a005d844b801760bfe005d82fd801760bee005d82f9801760446005d80e180176116a005d8477801760d82005d836e80176044a005d80f2801760af6005d802e8017e00c2005f828a8017e0a26005f814d8017e0f6a005f84bd8017e079a005f84aa8017e082e005f82f88017e0d0a005f83588017e0bea005f80558017e0bf2005f82fe8017e0cb6005f84278017e1136005f83388017e026a070a802ec04ec00bb0785002ec22d400bb0069002ec033400bb0133002ec002c00bb005d002fc1f9c071d005d811680176045e005d803a80176038a005d82cd8017600ba005f83908017e0cbe005f83858017e0452005f83048017e016e005f830a8017e0d62005f84278017e0bfa005f82fc8017e0bea005f83d58017e0be2005f80d28017e0bda005f80b58251a00bb01cf002ec087400bb0213002ec08b400bb022f002ec01dc00bb0075002ec071c00bb01c3002ec004c00bb08f1002ec07a400bb0187002ec063400bb01a5002ec16cc00bb0a13002ec07d400bb0165002ec164c00bb08ab002ec182400bb0615002ec017400bf05fd002fc17e400bf05f5002fc17c400bf07a7002fc17b400bf089b002fc251c00bf0945002fc191400bf07c7002fc24740b8d005d8358801760442005d832d80176109e005d844d801761026005d83c68017608a2005d810682002002704430009c1eac002704a30009c03ac002705f90009c1824002705fd0009c18540027068d032d4002e0266000b808c8002e019a000b83c28002e045a000b81178002e00ee000b803a8002e0a3a000b80e38002e0386000b80838002e030a000b83b28002e0e3e000b82f38002e017e03a48004c225c001305ff0004c17ec001305f70004c08bc0013022d0004c0714001301c30004c22d4001302070004c01640013005b0004c013c001300550004c2a540013037d0004c0cd4001304430004c23bc00130a230004c25f40013059b0004c284c0013057b0004c063411e1) (ReplayFast.packedGroup 4 0x18c1e140063022d0018c08bc006300770018c003c00630a3f0018c00040063013b0018c1474006308970018c17fc006305fb0018c0714006305710018c001c006308530018c088c006301c70018c070c006308b50018c081c0063005b0018c013c006300550018c184c0063025d0018c00c400cb07a90032c0ce400cb04690032c0f6c00cb02a90032c121400cb05f50032c1fec00cb04fd0032c182400cb05f90032c047400cb06150032c17f400cb02190032c04e400cb065b0032c1a3400cb08450032c1b7400cb01030032c168400cb059d0032c21f400cb067d0032c044c00cb02010389400c60f0a00318116800c6045e0031803b800c600ea003180e2800c60ae200318429800c60ad2003182b6800c6038e003180e1800c6116a00318477800c604d200318360800c60b36003181f4800c60f56003181a0800c609460031836e800c6043a00318031800c60bf2003183fd800c60c12003180f2800c60852003182fe800c60c2a003182bd800c601260031827e800c60cb600318358800c60d1a0031853e800c605da00318427800c6056200318055800c6133600318064819c2001f0a3f0007c0004001f013b0007c1474001f08970007c1e14001f022f0007c08b4001f01c50007c15c4001f00070007c214c001f05690007c15ac001f020b0007c22d4001f00090007c00c4001f03f50007c12cc001f083d0007c12ec001f02830007c0e6c001f03990007c20fc001f))
def a20 : List (Nat × Nat) := [(4,0xe284001fc0f9078036019a0bc05c02c815c09203f81c008203f), (5,0xa083c81e00cd06082f815c09204001fc0fa07603a01c00c204902080f8076020), (7,0x8003f81f80f907803341900c105702a012407f03e8104060020), (9,0x1e40f005d02b80fe07003781a80c803a), (24,0x10007f03f01f20f006683201820a804901fc0fa04902080fc060020), (46,0xe806ed0bf04b81e00db06402f81780b204001fc0fa07603801a80c804801f00c005e029), (47,0x70235785801a808003f81f40c2054028012408a020), (51,0x63405b02b8150027), (61,0x2c013609403c81e00d405b02b815008003f81f40e006102c815009204501f00e0060020), (81,0x1d00d5e17e04001fc0fa06e03201840a803e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28b0018c0ecc006303b10018c259c006308210018c196c006305fd0018c17e4006305f50018c17c4006305ed0018c18cc006305eb0018c185c006307850018c08b40063022f0018c01d40063040d0018c144c006301430018c1474006301c30018c22d4006305710018c00ac006300610018c01a40063006b0018c01c4006300cd0018c046400630031001fc06e4007f026d001fc0234007f008b001fc0294007f00a7001fc1b64007f07c7001fc0b0c007f0067001fc084c10f10031822e800c612ce00318410800c60cb6003182fe800c60bf2003182fa800c6045e00318116800c6038a0031803b800c60f7e0031803c800c600ea00318206800c60ae200318018800fe0c4e003f8461800fe11de003f8244800fe00ce003f84d5800fe0a0a003f801f801060082004b82968012e0f8e004b80548012e0212071e8018c0a2c006303b30018c0ec4006309670018c20840063065b0018c17f4006305f90018c17d4006305f10018c17b4006306330018c17ac006306170018c034c0063001f0018c1b64006307710018c1ff40063008d0018c0014006304fd0018c0994006301b50018c219400630a61021a400ae08ba002b81d9800ae045e002b8116800ae038a002b80e1800ae116a002b8103800ae0096002b8028800ae00ae002b8253800ae0912002b81ac800ae11de002b84be800ae0b36002b82bd800ae13c6002b8478800ae031a0a128007c1474001f00010007c001c001f020b0007c28fc001f07850007c22d4001f05710007c04ec001f000f0015c00c4005703f50015c20f4005704bb0015c144c005706090015c1854005706b10015c01fc005700610015c0334005701190015c04cc0057002b0042c06ac010b01af0042c1244010b08370237400ae0a3a002b851f800ae0002002b809d800ae0062002b81fa800ae0a26002b82b8800ae0f0a002b8003800ae001e002b803f800ae00c2002b8099800ae0232002b8066800ae00da002b8035800ae0506002b81cd800ae0732002b844b800ae0416002b841f800ae0bea002b82f8800ae0bda002b8319800ae0bd6002b830b800ae116a002b825d800ae0c12002b830a800ae0d62002b841e800ae0cb6002b8259800ae045e002b8116800ae038a002b8429800ae0ad2002b82b5800ae038e002b8042800ae08de002b841b800ae0922002b8094800ae085a002b8044800ae0c42002b8015802ae0ef600ab839b802ae01b600ab8114802ae0c2200ab80c58069a011304fd0044c14e4011305370044c25cc0113070d0044c1de4011307110044c13c410dd002b81fa800ae09fa002b825d800ae0c12002b830a800ae0cb6002b81cd800ae0c42002b8051800ae1026002b8256800ae0056008982ca8022604320089830880226108a008982a481c4a010b07850042c22d4010b04bb0042c1824010b06150042c1ac4010b039b0042c082c010b083d0042c1474010b022f0042c08b4010b01c50042c15c4010b08530042c15a4010b08ef0042c1b04010b06dd0042c0894010b0a4d0042c1244010b09a30042c213c0ec9007f81cd801fe116a007f8103801fe009e007f802a801fe0922007f8134811ba0063000f0018c28fc006300010018c04ec0063051d0018c1e140063022f0018c08b4006301c50018c15c4006300070018c214c0063056f0018c15ac006301c70018c22d4006300750018c00c400ff007f0042c06dc010b01b90042c06cc010b01ab0042c06bc010b02330042c0664010b00850044c0184011300cd0044c0464011301330044c22ac011306090044c1854011306b10044c094c0113023f0044c02dc011300a70044c1714011300890055c0a6c015702150055c02ac017308f3005cc0b44017301470333401fe0062007f83c2801fe045a007f8117801fe00ea007f8007801fe147e007f8000801fe0276007f828e801fe038a007f82b8801fe000e007f8429801fe038e007f80e1801fe116a007f8309801fe04ba007f803f802e6033200b98030802e6019a00b9808c802e6026600b98043802e60c1200b9830a802e60d6200b98044802e60f6a00b982f8802e60bea00b982fc802e60bfa00b98427802e600be00b98042809fa0113051d0044c0184011301330044c0464011300cd0044c01ac011307850044c08b40113022f0044c01dc011300750044c080c011302230044c070c0113020b0044c0194011305fd0044c17e4011305f50044c17c4011307a90044c022401730129005cc1edc017304fd005cc1dc4017304fb005cc008c017300b9005ec02f4017f0845005fc1a34017f0103043e402f60f1e00bd8322824fa0173008f005cc040c01730543043e4023e0d1a008f83268023e0f1e008f83228023e0e4a008f83388023e1202008f80548023e014a064e8044c1474011300610044c0464011300730044c01ac0113022d0044c08bc011300790044c01dc011307ab0044c041c011307890044c24840113099d0044c13dc011304f50044c151c011309d10044c1ab4011304fd03b84021e1396008784558021e05fa008784988227a00cb00650043c028c010f01030043c150c10f9007f83c2801fe045a007f8117801fe00ea007f80e2801fe0ae2007f8429801fe0ad2007f80e1801fe116a007f8477801fe0d82007f836e801fe044a007f80f2801fe149a007f82bd801fe0426007f803f8021e0f6a008784aa8021e07d2008782f88021e0d62008782fa8021e0bf2008782fe8021e109e008783ca8021e0eca008780528021e026a027e803fc1e1400ff022f003fc08b400ff01c5003fc166c00ff021d003fc01dc00ff0075003fc147400ff0223003fc070c00ff0513003fc018400ff006b003fc033400ff0119003fc04cc00ff007f0043c17f4010f05f90043c17d4010f07ab0043c17c4010f01070043c1d94010f05ed0043c1c7c010f00b70043c251c010f00ab0043c024c10f5007f8032801fe0c2a007f8304801fe0a6a007f85038201200cb065b0032c1ac400cb068d0032c028c00cb005f0032c034c00cb05410032c02240db1) (ReplayFast.packedGroup 3 0x4350014c0474005304fd0014c1654005301390014c183c005306dd0014c036c005305a10014c1674005305d90014c06fc005301930014c201c005302650014c0c040053009f042b40016040e000584b380016104200058270800160f0a0005811780016045a000580e280016097e0005803b800160f7e000580e18001600ea000583d880016076600058206800160ae200058429800160ad2000582b680016038e0005845a8001611de00058360800160b3600058313800160dba000580318001603ca0005852680016086a000582bd800160c5a000582538001609fa0005805280016009a000581ac800160ff6000580498001614fa0005818080016058600058002800a613360029801481d620063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d30002c12fc000b00310002c0a2c000b03b30002c0ec4000b09670002c2084000b065b0002c17f4000b05f90002c17d4000b05f10002c17b4000b06330002c17ac000b06170002c01dc000b07bf0002c1034000b051d0002c071c000b01c30002c081c000b00050014c1224005300490014c014c005304a70014c0d64005301290014c1fec0053) (ReplayFast.packedGroup 1 0xb00070002c1e14000b022f0002c08b4000b01c50002c15c4000b08530002c15ac000b056f0002c15a4000b02230002c0004000b000f0002c28fc000b))))
def a21 : List (Nat × Nat) := [(2,0x4001fc0fc07c83c019a0c806082a012407d02080fc060020), (7,0x4001fc0fc07c83c019a0c806082a012407f03e8104060020), (21,0xe284001fc0f9078036019a0bc05c02c815c09203f01c008203f), (24,0x2000fe07c83c01b00cd06082f01640ae054025012407e03e81d00e00610248104060020), (50,0x74035785f82f8160094035010007f03e81d00c806102a012408a03e01e00c0052020), (67,0x17e0be03c81e00e006a030417c0a2049021010007f03e81cc0e003e), (68,0x155025812803e819408a03c01c00c005a029), (71,0xe8016004001fc0fa07203801bc0d406603201840a804902280b8044020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2181178008600f20021803b8008600ea002182b8800860fae00218108800860d56002180e380086038a002180e180086147e0021845a800860f5e0021847380086000e002183da80086080a002182f8800860c12002182fa800860bf2002182fe80086001e00218281800860a0e0021828a800860532002184048008603be00218317800860042002382b28008e033a002380cd8008e14ae002382ad816ca004307b50010c17c4004305f50010c17e4004305fd0010c196c004306310010c0f2c004300e70010c10140043051d0010c0f9c004301070010c0084004705670011c2154004702010011c0114004701310011c045c004709130011c03f413d9002180ce800860336002180ff800860ab60021852c800860e960021810c81fe2001f00070007c0f2c001f00e70007c2614001f051d0007c0244001f00610007c203c13f1000782898001e0122000780f88001e01420a8a8001c0004000701bb0001c15c4000701e70001c1f5c000702110001c06f40007022b0001c28fc000707850001c22d4000700590001c016c0007004f0001c000c000f000f0003c0f14000f000500034003e0f0a000f81168003e045e000f803a8003e0fae000f81088003e0d56000f80e38003e0386000f82b28003e033a000f80cd8003e0b06000f82ad8003e0af6000f836d8003e0b66000f80a88003e14ae0a688003c013c000f00590003c1e14000f022d0003c08bc000f00770003c071c000f01c30003c290c000f0a770003c24c411e900058072800160ece0005807d82292000707850001c1aac0007022f0001c08b4000701c30001c28fc000708b50001c239c000703330001c11040007097d0001c29e400070151036d400060f0a0001811780006045a000180e2800060ae2000180038000610a6000180008000e000a000381d68000e09ba000384ab8000e075e000381448000e10420003832d8000e0bfa000382fc8000e0bea000382f88000e0bda000383198000e0bd60003830b8000e0006000f80118003e0042000f80d78003a004705170011c1464004704a50011c04a408650021826e80086090e0021802a800860f0a0021811680086045e0021825e8008600ea0021851f8008609a2002184ab8008610420021832280086038a0021803b800860f7e00218205800860a260021809f8008600f2002182b88008610a6002180308008600d6002180368008600e6002180668008602660021833880086004a002180948008608660021827e800860ee20021801180086004200298461800a60cf600298017800a60e26002982a1800a60a8a07408012c121c004b09570012c2084004b04dd0012c1294004b05010012c1fd4004b07c70012c083c004b06b30012c00a4004b010d0012c08641185000f83c28003e045a000f81178003e097a000f803a8003e147e000f82688003e12ae000f84108003e0c8a000f82708003e038a000f803b8003e0f7e000f80e18003e0f62000f82058003e0a26000f809f8003e075e000f82b88003e10a6000f82b48003e0ada000f845a8003e11de000f83608003e0b36000f83138003e0dba000f80318003e044a000f80f28003e149a000f82198003e0c5a000f82528003e0a32000f827e8003e014a000f80408003e009e000f80308003e0ed2000f80358003e03e6000f83b88003e03fe077c8001c0004000700050001c0a24000703af0001c0eb4000709570001c20840007065b0001c17f4000705f90001c17d4000705f10001c17b4000706330001c17ac000706170001c1374000707850001c08b40007022f0001c12f4000700750001c28fc000704d10001c1914000701c50001c01dc000707bf0001c070c000707b10001c102c000705130001c04fc000700790001c15c4000700070001c214c000705690001c15ac0007045b0001c002400070a290001c000c001f023b0007c121c001f0039000f4000e12ae000383c28000e045a000381178000e097a0003803b8000e0f7e0003822d8000e1452000384108000e0cb6000382fe8000e0bf2000382fa8000e00ea0003851f8000e09a2000383228000e027e0003803c8000e0816000382b88000e001e000382438000e00ce0003800f8000e0ca20003804f8000e000600258407822ba003f0a29000fc144c003f013f000fc1a7c003f0741000fc01bc003f0133000fc1a24003f070b000fc152c003f00ff04614003e045a000f81178003e00ee000f83df8003e1452000f84108003e09c2000f84298003e0ad2000f84778003e0d82000f83138003e0dba000f80698003e003e000f81128003e03ca000f83858003e0c5a000f804081db2000b00010002c1e14000b022f0002c08b4000b01c50002c15c4000b00070002c214c000b02230002c15a4000b056f0002c15b4000b056b0002c28fc000b051d0002c003c000b04d30002c1034000b04bf0002c259c000b028b0002c0ec4000b03b30002c050c000b05130002c2084000b065b0002c17f4000b05f90002c17d4000b05f10002c17b4000b06330002c17ac000b06170002c00c4000b00050012c0184004b006b0012c01b4004b01190012c00fc004b01af0012400fe0f0a003f8117800fe045a003f80e2800fe097e003f803b800fe0f7e003f803c800fe00ea003f8206800fe0a26003f84b3800fe0a3a003f82b8800fe10a6003f8244800fe007e0041809480106086a0041827e801060ee20041801180106004200418461801060cf60041806d80106005e0712801fc1224007f0967001fc2084007f0143001fc1474007f0853001fc088c007f04a7001fc265c007f07c7001fc083c007f0029001fc1654007f060f001fc042c007f087d001fc151c124100298360800a60e9a06dc8012c1e14004b022f0012c08b4004b01c50012c01dc004b07bf0012c01e4004b05130012c0ecc004b09670012c071c004b08b50012c15c4004b06ab0012c23bc004b059b0012c189c004b00630012c10d4004b04fd0012c1dc4004b099b0012c07fc004b00250014c0b0c0053019f0014c05540bd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d0014c01dc005300750014c09040053011b0014c039c0053054d0014c03dc005306090014c04d4005300fb0014c212c13ed002583c280096045e002581168009600de002580668009601f200258099800960ed60ace8011c1e140047022d0011c08bc004700770011c01d4004701bb0011c08ac004701c30011c020c021d002183c280086045a) (ReplayFast.packedGroup 0 0x14c1ed4005305f10014c17d4005305f90014c17f40053))))
def a22 : List (Nat × Nat) := [(0,0x10007f03f01f20f006683201820a80490104060020), (1,0x7f03f01f20f006c83341900c105b82b815009203f81f40e204902080fc060020), (2,0x3c010007f03881840b004f0248104052020), (3,0x3c81c00cd06402f01600ae05682a01440a0049021010007f03e81c40c806002c012408a04101f00c0052020), (7,0x79038019a0c805e02c015c0ad054028814009204202000fe07d03881900c0058024811408203e01c00c0040004), (15,0x73e38a81fc0c205e02080f807803701800bc052020), (16,0x1f80f907b03c01b20cd064030417c0bc05b82c015c0a8050024810007f03e81c40c004902080f8060020), (17,0x2020fe07903c019a0c105702480fe07d038818409204101f00c0052020), (18,0xa083f81e40f0066830417c0ae05402480fe07d03881840b004902080f8060020), (20,0x3c81e00e406282e815c0a804f024810007f03e81d00e206102c012408a04101f00c0050020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1390 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1390 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1390 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1390 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1390 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1390 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1390 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1390 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1390 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1390 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1390 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1390 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1390 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1390 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1390 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1390 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1390 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1390 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1390 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1390 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1390 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1390 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1390 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1390 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1390 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1390 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1390 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1390 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1390 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1390 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1390 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1390 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1390 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1390 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1390 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1390 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1390 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1390 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1390 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1390 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1390 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1390 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1390 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1390 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1390 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1390 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1390 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1390 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1390 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1390 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1390 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1390 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1390 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1390 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1390 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1390 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1390 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1390 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1390 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1390 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1390 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1390 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1390 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1390 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1390 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1390 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1390 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1390 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1390 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1390 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1390 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1390 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1390 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1390 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1390 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1390 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1390 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1390 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1390 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1390 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1390 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1390 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1390 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1390 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1390 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1390 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1390 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1390 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1390 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1390 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1390 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1390 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1390 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1390 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1390 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1390 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1390 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1390 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1390 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1390 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1390 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1390 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1390 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1390 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1390 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1390 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1390 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1390 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1390 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1390 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1390 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1390 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1390 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1390 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1390 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1390 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1390 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1390 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1390 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1390 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1390 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1390 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1390 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1390 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1390 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1390 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1390 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1390 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1390 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1390 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1390 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1390 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1390 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1390 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1390 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1390 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 46, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1390 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8750) : outRef i%2≠0 → outRef i/2<1390 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8750 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8750 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8750 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8750 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8750 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8750 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8750 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8750 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8750 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8750 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8750 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8750 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8750 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8750 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8750 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8750 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8750 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8750 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8750 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8750 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8750 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 46, newAt (1344+i.val)<8750 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1390) : newAt i<8750 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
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
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
