import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x808e0077fe9fe40e743a0358039a0e8cd633a3a0067fe5fe30c24d1b3468e893a402813a2c27f3a1a0057fe020e0840d650564d5d055cd5a7fddfe10e31fe009d892f09cc92b09c492808041531cd01501ca414e1c94396050013c0c140c303040c0094024e093420702dc0b604c012d else 0x2e60ba35408ba554115a829b4a6f526ca7352755a68245fbd7eb48db23714214f143ad0ec13d451343130c58314512428951194294f4015e4f353cc03a93a34e7d39e815604d809a00a7ff5fe7451e04c810a0378025ffc7f9893480da0248021ffb7f947001d04d6b1ce51421cf8e2f) else (if page < 3 then 0x641991a64259075dc188e61557665d9136658516a35b8e0b782da0aa82420668172054812a04080b60128011fee57395d059ea0b582a608a819605b814e04980fe02c80460037fb55bc59b524c458516745a153e826d02b40d951140e1513597609a3d994a25298e533968e54818a029 else (if page < 4 then 0x68c9eee7b514d964ade7f7b01e904d3d3417081d776e9924f4941b1845c517445b91776851d0a6879d4f6875cfd6839cfc6889d756885d017525a1c7521d2f74a9d2673757fe71619df6f799ed67b1b5c6761c1067d59f46f419e96ed5bb06eb1b2f5fb5b22611d9656589961626990c else 0x516509d40f8f713a74e6035c8d262ea0a7625008eb1d1c6df0ed431a087816403bde647995e687d49dc77735da87da9d8a7bedd5e758dee37595ee67db5d177475ebc7469f5a7d8dc5d7ca9f2870c1c3270d1bf46fd9edc6fe1b9e7ad1b9a7c49f1d68d1a2e68b5eae68c5a307b69a33))) else (if page < 8 then (if page < 6 then 0x103c415103840d103040a1024408101040310043fe0fd43fc0fcc3f20fbc3ee0fb03eb0fa83e70f783dc0f6c3d80f5c3d50f503d30f443cf0f103c311dc3bf0ef03bb0ee83b90ee114a5c9d7195c1d6e95b316c75aad67c59bd661595164758d9616574d5be56bd59e562957755154a8 else (if page < 7 then 0x252c85c207082520688192058810203c80d1f707ca1edc78e1e307871de876a1d955e44c1863d18f063b12fc4ac12cc4aa12884a712844a0125448d11d047a11cc47211c447011bc46e115c454114c44f1120446111444110fc43810d843510c442e10b442410a0423108841e106c41a else 0x3b5ced63b54ea23730dd23728dc9371cdc63660d963314ca73294c722d14b332cecb272cb8b232c6cb192c60b0e2bd0afb2bccaf22bc4aef2bb4aea2b08ac02afcabb2ab4aa82a8ca942880a0e2854a03282ca0127e49d4276c9d327489d127389cc272c9a42670987260097325a494f)) else (if page < 9 then 0x39251411b78d241b551a11b60d1c0380d18037cd1631b80d41b4c0d21b380d11b305c70a1425d093c24c04f412803840c202fc0b884020f04bf92f44bf52f24ba52f04ba12e64b6d2df4b652d84b452cf4b392cd4b1d2c54b0d2c24b04f9c3e68f993e60f973e58f053b70edb3b68ed8 else (if page < 10 then 0x6b8dadd7c91f1f6b71f187c413956fa9d5277fddbf6e31d0c76f9af06c35cc06c0de3172e579772cdb006bf1afa62357ce5d9d7635f6157458d16c55ac16af3a6ce9a5968d7035bd3dc58fcd234ed562b24f945424f545356947454ec556a196d5ac1965587560556d55a521a450c8d2 else 0x83ba0ed83ae0ea83a60e8839e0e683960e38389298507522149a88ef654c1ca7b35a762431d436551de668817485cc48502c88fce1bc0c004cd129b4a812f86c4d22f5cb534e5f21f197e19f857e11f7574e5f737d89f5971e1f767da1f5f7cddf356cf9e9d6cf5f1c6c31e897c45a73)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x60c6fc1a700063bbc9041bbc0d723dd7b501bdc7676617490118a3f315000c00a00a41ad06ae1ab46ac1aa86b51aa46a71abc6a84000f35388d35229e4c5d317160a55f14ef588963858f9627568d56652443b7171567f5a7d65850796e25ab56ae77f520e76ed13883fa0f683d60ef else 0x71c033576d4b5469817475cadc195c993486899d1838b162083cd3c409557b35ed0a342218a7b1df071065619525ce0688013921500e1f885a7521403f9c4d4545a2a0af98f15ced74a7e1cb7879010b13cb849f0cd07fe0355157588470b632890222ac70906a5a1183c53405434b81) else (if page < 14 then 0x60258c76031c497659d99765dde16079995651193d6525d4163d98f472a973a7729d382074bee06f033767e5f34300ca47338121e2d589564cdda964c7d33339ad3513db20f9297ce6479b8001405da1b5a54e4828b427b0134cfd4859cac44fc8fc4cc9ae771cc340580006d69c4696 else (if page < 15 then 0x9ad32f03d0fbd11f938f075939146252a44a89269499835d30041c333a0cfa0b5c1c10b6c2ea0ce03430d643570b3819519f019212006910ad9a2567c1dd67765aeb6371c4b7bf98da793dd6c7d4576260bd83363ed8fd60ddde47781de256c1bc97b399507319c070b81c4760f580e else 0x69498dd5de826d38a538e38c468368586f63d6489428e48f00730d2e1a400dd21f513a3528d09354c92324886c604947121af411b245891708e46951a7522c744dd107585d9a67b923f03612426345a1f685d3266288bd6686132e4d19b3c61e833a23c49844549c72223121b19e4a63))) else (if page < 19 then (if page < 17 then 0x5d2d6182da1619487d54e2d60bd57755b9976452350b95bdb727d32c0b3d32048f46f51bc599a777116a4cf5b684cc1aee4ce534a09e19d5229909b5555f0d28cc8853cd8e244005353507d4f05248f37389560956913544008a7a1ded46509f134909b9335229154d55e55541b8c689 else (if page < 18 then 0x2f5089a83dd26d7ad81b0694d4d12051a645290d89347cbff4b55dda091011927642456959a5a695ce6c6de5626752979469058eb28b129a33c1a6722e1cab1a1ccf5489950f20849d72be1a4e5521a4b3e85c43691916d69b5d006fc19456998d8783e9c7a71b9a6953994d233c5c74 else 0x56c52394bf0b6d206c91336408112d84da522c15503a29d060ae95da599d6a466919a530147972ad8f3c34e81942db8b62066160806401910ac41992c29de576f0dcf3e7ce26652c6bc2e8419f4b892ca228d2f906cc8966b94d782208d792da555368f8959775da4268e922a4a41a5e)) else (if page < 20 then 0xf8932768019b92a3068e40d07631dc874b41ac08b34958cf1dd43f90f2c4000f281cb19e193335b4d6c22446e767406e51b653281a7c89b1e6c6e007708c363519e35f999f269c0407105ce985c18a404c744781351b6c28e8be867acbe64c48be71510a482f895ad6d1db735c15153 else (if page < 21 then 0x301da2925799b72038af02bb8aeb2574c062da8a442f8c3e82734815634075e3008ba941a96133d4c4b2406dd592fac4d14c84bf963213223b513232fa4eac3bdcbf53b64f5766e06e11f559bd1d88ed3252467508819b41ec4bed4560bad48b99bc556970468d92ec104c3ff10a44cf else 0x8404c042fb12a52f9525b2740be466ed164)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x839408c68f20e502460e569399923fde0e52244a2d83960e51a520e5839599b83960e583960e583960e5839410966220e5690a0e583960e583960e566519ed274a0e583960e5678e0e52fb469f28ba0e523be0e5839477e04ac8c10004a3f2dc91355bcc27e09f59fd1ad8bee2fbcbeb else 0x83960e583960e5839599683960e583960e5839422866d889468ae0e54b060e583960e5022894319e60e583952d02f5a0e58394aeb57620e583960e5664e0e5665e0e56668b9a1b888bb204094283960e583960e583960e583960e583960e583960e583960e583959c9658598928fa0e5) else (if page < 3 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5839500f83960e583960e583946cf674e0e56788a6c22260e5715a0e583960e583960e5661e0e583960e583960e583960e583960e583960e56634a2883960e583960e567960e519d20e5 else (if page < 4 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5))) else (if page < 8 then (if page < 6 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else (if page < 7 then 0x83960e583960e583960e583960e583960e583960e583960e583960e566be0e5839528383960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5)) else (if page < 9 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else (if page < 10 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5) else (if page < 14 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else (if page < 15 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5))) else (if page < 19 then (if page < 17 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else (if page < 18 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e51a2a0e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5)) else (if page < 20 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else (if page < 21 then 0x83960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e583960e5 else 0x83960e583960e583960e583960e583960e5)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4bc2532f08fcbc23b2f08cef017809c01fbc05e02b007ef01780ac04f780ac04e00fde031017803f780c405e027de03101780ae5a11f9684765a119da02d0128037680c405a025da02d0158097680c405a02bd603b01780afb01780ac017ac07602d015f602d015802fb01780b40572908fca423b880a404a009c4052027004e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc0520278f84763e119f806c02e00f8e8466d80ec03600bb603b00f806fb00f806c0176c07601d00df601d00d802fb00f807403764032015004d701b805c00f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805e780bc03e00f9e02f007801e7807c01e0079a02d00e8036680b401a0059a01d0068016d00e803400b3405a00d005cd00e80340176807401a00b9202900c802648064012005a4032009002c9014802400f48064012007,0xa4b0a350a1f0a0909f309c509970969093c090e08e008b2089c088608700842081407e607b8078a075d072f070206d506bf06a9067c064f062105f405c60599056c05560540051404fe04d004a204750447041a03ed03bf039103630336030802db02ae02800252022401f601c8019a016d013f011100e400b60088005b002d0000) else (0x1fc0be04f00fff02f815c03ffc0be057027ff02f816c03ffc0be05b027ff030817c0b7f40ba04d00efd02e815403bf40ba055026fd02e816c03bf40ba05b026fd03081740b7590a8d6421f59086d902a8124033640ae04900cd102781340934e06701b80bc050027812808dbc09e04b007ef028813c01fbc0a204f023ef028813c097b409a045006ed026812c01b4409a04b006ed02881340973c09a04b005db0278134097840b2051024e702b812408f3c092047003e7027812408f5c09e049023e5026811400b940aa049022e5026812408b5409a049022d042774109bd042534108fd0423b4108cff01f80ec06f3b09bcec25f3b096cec23f3b08ecec2337603b015806e6e12d9b84a66e11f9b84766e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc06e02700bdb81dc072037b701c80dc02f880bc05a029,0xa1109e309b509870959092b08fd08cf08a108730845081707e907d307bd07a70779074b071d06b9068b065d062f060105d305a505770549051b04ed04bf049104630435040703d903ab037d034f03390323030d02f702e102cb029d02870271025b0245022f021901ea01d401be01a80192017c011800e900ba008b005c002d0000)) else (if page < 3 then (0x28413a091046e682b413a08dcd04e824411b5a09d04882367412208d042ce824411a08bc9054824411392091044821664122089042c081fc0fa0418103f81f40c30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2c37f0a7dfc2837f09ddfc26f7f097dfc25b7f094dfc23f7f08edfc2330207f037817e040fe07702fc081fc0ee06fbe85e6fa161be8536fa141be84eefa137be84befa12dbe84a6fa11fbe8476fa1198103e81d40bb0207d03a81b7f81f40f603bfe07702b80dff81dc0ce037fe07903b80df881b40d2051b78567f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604ffe07103781aeda159fa06d02680b7e81b40ca04dfa06d035813748194092029f206903280a74819c092029b08506c2129,0x8da08ab087c084d081e07ef07c0079107620733070406d506a606770661064b0635061f060905f305dd05c705b1059b0585056f0559052a04fb04cc04b604a0048a0474045e04480432041c040603f003da03c4039503660338030a02dc02ae0280026a023c020e01e001b2018401560140011200e400b60088005a002c00160000) else (if page < 4 then (0x3841a20cf048f883841a20cff1068833c19bdc0d0067832818c08e0276e833419608ddd066832c18bd60cf066832f5c19e0c9063c001820be05e02e016004080030417c0bc05c02800817e0bb05b827efc1760b7057fd02f81780bb05902a8135760ab04d80eef417609b01dfb02f81700b7059029812dee0b704b80dfdc16e0a701bdb829c12e037f705f82dc06fe20b10548247c41820b1054f882c415a091f106082c415b820b10568247c41620ad054d882b4152091c105882b4153e20b10578247c41820b1057e082c415e091c105882bc153e20b105782b6c415e0ad048e082c415e0adeb05d82bc157d60bb05682aeec15e0ad055f382dc15e0a7b7057829c10f010708304143c20a104c8247841820a104ef0828413a091c10508274123820a104e82668413a099048f0830414209fe1050827c123820a104f82470414209f04ed0827c13a091db05d827c137b60bb04e826eec13e09d04deb82dc13e097b704f825c10f6e09f04c825e8412208f044d882bc12208fcf04f824411f5e09f048823ebc12208f045d882b412208d,0xc860c570c280bf90ba30b740b450b160ae70a900a390a0a09db09850956092708d108a208730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f604c7049804690439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xcb025d880c6bc05f5a02dab015d480a69c04f4a0259f00fce80766c037320199700bca80563c01f1a00d89004c3801e1400b0107883841830107c83841830107c83c41830107c83c41c3f20f706b82dfe41ee0e705bf883bc1d20b1f107783b41d3e20ef07582bfc41de0eb067f883b419a0adf1076839415be20ed0728337c41da0eb056f883b41d60cd8083e41e20e9f90748324153f20f107482a7e41e20e9064fc83a41ca0a9f907883a41cbf20f1074839f841ba0d9050c041c20df06cf0837c1ba0d9e106f833c13fc20df06b827f841be0db04ff0837419a09de106e835413bc20dd06a8337841ba0db04efc83841b2099f90708364193c20d906a8267e41c20d906afc83841b20d7f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419e091,0x9d809c309ae09990984096f095a09450930091b090608f108dc08c708b2089d08880873085e0849081907e907b90789075a072b06fc06cd069e066f0640061105e205b305840554052504f604c704980469043a040b03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0xf804f02400f001e00879827812001e0084f02400e601e00878027812007000f00438013c09003000780219809e048013003c010c804f024009001e00860027812004000f0042b813c09001700780215809e04800b003c010a804f024005001e0084f024004601e0087c027012007800e0043cc13809000e0043c01380900380070021c009c0480180038010c804e024009001c00860027012004000e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0043e013009003c0060021e009804801c0030010e004c02400c001800864026012004800c00430013009002000600215c09804800b8030010ac04c024005801800854026012002800c00427813009000f0060021380980480070030010f004801c0026010e00480180026010c00498240080010c00480100026010ac04800b0026010a804800a00260109e04800780260109c0480070026010980480060026010cf05d82dc09e03b01bc04103fe07ffd03efc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f940cbc2061df02fee81776c0b7b2059d702bea8157440a39a04d,0xd200cd70c9b0c5f0c160bcd0b840b3b0af20aa90a600a1709db09920956090d08c4087b083207e907a00757070e06c5067c063305ea05a10558050f04c6047d043403f803bc03800344030802cc02900254021801cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 7 then (0xc004f027008001e00e79838013006000c7c03001300780200063cc1800980200063001300730200063c01800980380100031c00c004c0180080018ce060026009c04000c66030013004c0200063201800980240100031800ae04c010005c018c0056026008002c00c6002a01300400140063c013c0980380078031c009e04c018003c018c004f026008001e00c79827013001c00c70027013006000e0063001380980200070031e00e004981c00c1f00c004981e0081f00c003c0100027e00c00380100027c00c00300100027f00f304801e0021f00f004801e00e0010f307802400e0010f004801cc0e0010f807002400f00600087983801200600087002400e606000878038012007003000438019c0900300138021e00cc04801c0098010f806002400f00400087983001200400086002400e604000878030012007002000438018009003001000219c0c00480138080010cc06002400980400086403001200480200043e015c09003c00b8021e00ae04801c005c010e005702400c002e0086002b81200400170043e015809003c00b0021e00ac04801c0058010e005602400c002c0086002b01200400160042b815809001700b0021f00a804801e0050010f005402400e00280087002a012006001400430015009002000a00215c0a804800b8050010ac05402400580280087c02400f0023008798240046010f004801c0046010e00480180046010c00480100046010ac04800b0046010a804800a0046010,0x110810bf1083103a0ffe0fc20f790f300ee70e9e0e550e0c0dc30d7a0d310ce80c9f0c630c1a0bd10b950b590b1d0ae10aa50a690a2009e409a8095f092308e7089e0855080c07c30787074b070206b90670062705de0595054c050304ba0471042803df0396034d030402bb0272022901e00197015b012c00f000b40078003c0000) else (0x3381800ac0270100059980c0056013008002cc806002b00900400166002b815804001700b3e01800a803c0100051e60c00540100051e00c005401c0080028e006002a00c004001466030015004c02000a3201800a80240100051900ae054012005c028c005702a008002e0147803800e0060011fc03000f0040011f003000c0040011e002b008002c011fc03cc13c07800f7c03c013c078038007bcc1e009e038007be01c009e03c018003de60e004f018003de00e004f01c00c001ef806702780f004e00f78033813c070027007b8019c09e030013803de00cc04f01c009801ef806002780f004000f79830013c04000f6002780e604000f78030013c070020007b8018009e030010003d9c0c004f013808001ecc060027809804000f64030013c048020007be015c09e03c00b803de00ae04f01c005c01ee005702780c002e00f6002b813c040017007bc015809e03800b003d800ac04f010005801ef3054027805001ec0054027808002800f7c03cc13807800e7c03c01380780380073cc1e009c0380073e01c009c03c0180039e60e004e0180039e00e004e01c00c001cf806702700f004e00e7c03001380780200073cc18009c0200073001380730200073c018009c0380100039c00c004e018008001cce060027009c04000e66030013804c02000732018009c0240100039f00ae04e01e005c01cc0057027008002e00e6002b01380400160073cc15009c01400730015009c02000a0039f009c03c008c039c009e04e018003c01c,0x1156110d10c4107b10320fe90fad0f640f1b0ed20e890e400df70dbb0d7f0d430d070ccb0c820c460bfd0bc10b780b2f0ae60a9d0a540a0b09cf0993094a090108b8086f082607dd0794074b070206b90670063405eb05af0566052a04e104a5045c041303ca038e0352030902c00277022e01e5019c0153010a00ce008500490000))) else (if page < 9 then (0x1c80dc05304072037ea015ea0259402bd4073c8057280b404b6809400b94052025a404a005b4052025ac0475402a005aa01d00af402a005aa01900ae402a005e806402b7009cb015802eb007802eb006802f600d005ce00f003f802400f1404a0059401a005a803400b2802400bda8eafb08d5ff00c003c01cc081f00f006001e00e0040f307803000e0040f006001cc0e0040f807003000f00600207983801800600207003000e60600207803801800700300103e019c0c003c0138081e60ce0600138081e00ce06001c009c040e006703000c004e0207c03301800780260103c01980c00380130081c00cc0600180098040ce066030009c04c0207c03201800780240103c01900c00380120081c00c80600180090040ce064030009c04802066032018004c0240103e01800ae03c010005de00c005701c008002ee006002b80c004001767030015c04e02000bb301800ae026010005d900c0057012008002ef007002b00e00600167c030015807802000b30015807302000b3c01800ac0380100059c00c0056018008002c,0xc5d0c3d0c1c0c080bf40be10bcd0bba0b990b790b580b380b180b050ae40ac30aa40a830a640a450a330a1209f209d209b30993097509540934091508f508dd08c508890840080407c8077f0743070706be0675063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce009200490000) else (if page < 10 then (0x79824f5c127e60d7db06bea824fcc1abae0d5e406a033018a0840225e82ec13b7a0bb056e082f4177f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82969412bea0bde50568296b414a085ad05482975413a095d504c8256741320958f046822e3c112087950448216341120858b043fd03a8157e81d40cbf40f2075ee073ea073de06b015ed03580af781b40d7bc0ce027d2067013e9033811f781a40cfb40ca025d2065022ed0348196f816c0377c0b604bba05b00ddd02d812ef81740b77c0ae017b2055022dd02c8156d804f9816eb804f9815ed815ed8156b8157e80f4077e4072037e406e019,0x79b07860771075c07470732071d070806bf069d067b06590637061505f305d105880573055e05490534051204f004ce04ac048a046804460424040203e003cb03aa0389036803540340031f02fe02dd02bc029b027a02590238021701f601d501b40193017201510130010f00ee00da00c600b2009e008a00760062004100200000) else (0x6ae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bfdf810007f03d01d809e03ef30640122fc08003f81f40dc05e01f00eef807f03e81e80f205c01e5f023807f03e818407602000e806bb81760b0057829811d2803281240700290130022000fc07083781b40d806a0340199f20f207083681b20929d01e807c03c01d80a8035f80ed0738330159dc0be05802bc14c08e8003e41ec0f107282e2000f107703a01a00ad048d782881240910478212ec14409f04d82181090106082600f00700300062020c104f01e00e006000f4041820ae03c01c00c002e8f017807c02000f806802d6004001840bc05c0280082000e106082f81760b804e8102fc07f03d01d80dc05e01f5f810007f03d01d80bc03ef0060022810c08403801037817c0a004f826812d820bb02080ee8812408a0430213841820be05e02e0160040e606b033818e086f907a8357ec1e7ee0f3f5079fd83bc1d7da0eb055fd83b41d7de0e9073f683a41cbe40ea0730390145e60ebf3073f98397ec1ba0dbdf06e836f7c1ae097df06b831f641ae097df06c835f741aa095dd06a8317741b20d5f206d03581a8092,0xd6b0d530d3b0d230d0b0cf30cdb0cc30cab0c930c7b0c630c0c0bea0b860b2f0abe0a750a1e09ad0964090d08d10888083e07e7079e075506fe06a7065005f905a2053e04e70490043a03f103c20386033002f402d202bd02a802930271024f022d020b01e901ad01980183016e014c012a010800e600c400a20080005e003c0000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x27813005e02c00f804001f00c805801c008a803b01a007c03701900c0052026012005a7010007d03a016c07602000e8052600b004401200800340140060025b00e006d035019009802cf406e01f00f007603001780a804c01a8003f81e80ec05e01f008003e01a00b5600f006002d015008003a01a002c7813c07f02780f805e02000f806b3415a0a2049023410d55010804f00f803c009e40f1077839019e0a2f907883b81d80d005867828812409104782121804c016004001a00a0024e80fe07d01f00f007602f016807c03b5903901a80cc064011520190058028012808802400a0030012de022009002800c0048403a0110078038019009002800c0040016fa07401e00e006402400a4ec0e803c01c00c80480149b81d007803801900900292f03a00f007003201200525207401e00e006402400a5fc0e803c01c00c80480148f81d007803801900900291903a00f007003201200528207401e00e006402400a4740e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040ba45a7051027804401eba45a9051008ae8169c144022e046ed07001836d1ac41ac056d60687067013b971c0c1cc0e40330193a01c541d40e6035019b961c5c1cc066e2c6ed0720193811b641b405adb06af06a0153581a1c19804cb005550490240024010afc555049004bb51cfc1e40f003901c3ab1d041e0070eac72d07501ab441974190048ed60f803c76a3a083c80e5d5c1e4072e202eb8803ae202db88036eac72fe286ede046dbd60689,0x119e1114108a101a0fab0f540ed80e5b0deb0d7a0d310ce50c9c0c530c0a0bb30b350aeb0a6e0a24099a094308ec0895083e07e70790073906e2068b0634060205d0059e056c052004ee04bc048a0458042603da038e035c032a02f802c602940248021601ca019801660134010f00dd00b800a2008c007600600048003000180000) else (0x1e40f1077839015e0a2ae04f01b80bc03e01800bc04c02000f805801dc4059f9035019e0be050027c134092047007bc81c20df06a027c1254409f049024411e084c8054026011208604278833c17c0af055029813fc404982078810007883041700ad0204001e20ee074038415e0918003c41dc0ec06802a6a00fe06802780f807603801b80c005e02d014f4037681a80cc064e046b1e2031408bc408f00f804001f00c8038017d80bb05802b4144092046021ab4144092048823410d69813801cb4c09800c5d0051027804401eb5009c04c0070031c40bf04d81fc08003f81e80ce04100b7702f81600af055023bb817c0af055029811d9809c04802341140848c02600b005701c00dc04001900a7202d015006e02200c805c014004be03f010007d03a01840b603c01dd540050018009ac41e7c0c1e60f00385f01f808003e81b00c205b01e00eeaa0214014006f107083781b80d80504001fc0fa07a03c817009e03e01e00dfcc182091bc03b01b807c03a0190065e02c015a0aa0520233401900b005402801300910460213cc13e0910478213811abc1e7fc07f03e81d80dc04f01f00c005e02600ff101820bfe200cfa01760b805682a41480a2049024410c02ce004801a80cc0640300043880ae03b00e006002f013008003e0160075e02b00f804001e40ec07403001580a803800c540260070030014809804001900b0016fc08003f81e80e206701f00dfab1c0c0d40660324d80de06701f00e006e03200b5e02741340990488233d01b007c03b01800b405402400d71026c07f03380bc03e019e204d80fe06701f00e005e016e2047c15006801c00c005202000c8023941920b805802a4123bb0d5fe20c105f02f01700a002075638183900fe06f032013f8019a0be05c02b813c09c030010005e01f,0x149d145413bd13a7132a12e11298124f11f911d6117f112810de104710080ff00fcd0f690f060ebd0e980e730e340df50d770d2e0ce50c9c0c2b0bbc0b4b0b190b010acf0a5e0a2c09e30966094408ef08a6083607fa07d5074b072807120688063205a7050f0492042e03ef038b034202d3027c0218019a0151013900e3008a0000)) else (if page < 14 then (0x3401400910470230111a00b0050024411c08cd0058028012208c0444001c20de06c03401410007883b01d00d00584001e20ee07603401610007883b81d00d00584001f20f40740360171b00b80500264128088c005082781380980486f02f814009f04b023af814009f04d025811dbc0be050027c13408efc07683a81c80cc0567602f01600ad0550233b01780b00568290119d80bc05802b41540a4cc056027011a08a0427c83cc1e20d805bf903bc1d20e4055dc82dc0f004000c71010007f03d01b80bc0410104600ea05801000640111e04f017807602000f805801d0007883841b80d80500247b51b6c1b5c4060024c0fa05e01047c13808003e816c07602000ef03079008efc08003f81d80c205b01f00ef880fe070030413e093048807b880fe060824c12201e00e7c83841820be05e02e013e040e20274127820be05e02e015e09d0488103e41c20c105f02ec17009d0207f02000fe07a03380f806e03001780ab880e106082c0081d58e0607d036819805bd00e070007d03a016c07c03c01d80a803b2c05601f40ca03c01800b4055d00d8068032418c0c4e2024c0837e07f02000fe07a03380f806e02fe203c419e0af0550247c41dc0ec074032415e0910385e010007d03c819c070037014dd004e024c0393a09601e807c03c01d80c005a024005f2035019006e02901380480140049601f40d603c01d80c005a024be03f010007f03e81d00d803c01df883ac1760b00568292f008003f81e40e806801c00de3c09e03f815c07c037010007c035820be05c02c013e09d0206c02e014009904b0252000f907903c41dc0e406803341600a2ba011e05102780ae04f01f00880400190074001f20f207083781a00cd05002480c155005e01f0078013c81c20df06a033c1251c04e01f409a03c016808003a014,0x14ba1471142813df1395134b130112b7126d122411db11921149110010b7106e10250fdc0f930f570f1b0edf0e7b0e310dcd0d760d510d070ca30c7e0c1a0bb60b5f0afc0ad90a760a1309960959090d08f50885082107d807b5074406fa0697063306010583051404b0043f03f60392032102cb02820204017700f900ba00710000) else (if page < 15 then (0x23805c01e008003a014005c001c20c105f02ec13204087013805c010007802800d6e03801bc0d406602700baa007003001440980480085200d0058028012408c044a401a00a004902301100114c03601700a004d0250112f008003c81d80e805801c5f810007f03d01d80dc03ebf02000fe07a034819c07d7c04001f40f407402e00f2f807d03d01d00d805c01e4b80dc03e01800bc04c00eb002000c205e02e01600412803400e005202601200225006801c00c00520260124b00d803c01800b40540249601b007802d01500900192801c00c005202601200225806c01e00c005a0240065300d805c028013408800c8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260074b807c03001780a804c00e8e017007802000e80680191802c00e004001900a00223005801c008003201600a46007002000c8058028008a801c00c005102701200211c02e00f004001d00d00523805c01e008003a0140064001e20ec06782bc12300070837819a09d048fc83d81ca0d806482e2000f907b03d01920b8dc05e028013a09a04a6e02f013a09a04a0232000e106f03701a00a08003841bc0dc06c0342f014009d04d02501190107f03f01e00e00607f03bc1d40e606702ba020fe07e03e01e00e0c40520250118088042f402e01520a60520223a01700b00548290111d80d0066832818808cec06e034019a0c40466c03401920c60620222000f907b03d01b00b8f907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7e03741b40d40660273f01c00dd06d03501997c0b005782a814c08eee05f02c015e0aa0537f037c1b40d6067027a5806c01800b405400c8003841b80d80680283a01b00d00648318111a00b0050024411c088,0x141a13c3136c131512be1267121011b91162110b10b4105d10060faf0f580f010eaa0e530dfc0da50d4e0cf70ca00c490bf20b9b0b440aed0a960a3f09e80991093a08e30899084f080607bc0773072a06e00696064d060305ba0570052704de0495044c040303ba0370032702dd0293024a020101b8016f012600dc009200490000) else (0x2000f207083781a80d0064828013a092e105e02741340940465d827c13a091042c7009a03c01d808003a019005cb009a03c01780b4054029e203040832805401a006e02f01680a63005801b808003e01900a4001e20eb07403841520918f01fc0b603b010007c02d7c04001f40f406501e00b63009802c00dc03e01d00cc700fa05501d808003e01d8e01f40aa03c01000740352801b80c005e02d01480225006803280e006002901347009a03c01000740340149600f006002d015007400b6e0a9050027413208700c5e00fe07d03c81240700379b81d80dc068033811804d4903a01b00d00650220092fe07603701a00ce0460135fc0f405e02e016c09401abe81e80bc05c02d81280357d03a01700b00550220052fa046013005801c008003c640ec05e02c015c08c0168c81d00b805802a811002919023009802c00e004001e3a07a02f01700b604a00d47c0f405e02e016c09401a8f812805401a00700300171c02e00ec04001f00e80523807d02d80ec04001d00a5f80fe07d03b017808203b8003e41e80d806482a7e41e20ee07603041530007883b81d00d0056f883b81d80e807082c3b015e0ad05202741237c03f81f40f205c01dc7005a02000e806800b7c03f81f40e206501df602f015a0a90488232000f1077033415a091f106682f015a0aa048f102000c105c0244081760a004e825012208ba002ec10004101d8083c41ca0bc05682a81230006082ec13e0990204001820bb05782a4081e40df06e835012fb409e04e026c1153c05c01f00f006e02000f80740340190075841f808003e81e80b803c0100074035d80dc05d82c015a09d04600ec05801ca081fc0fa07a03c818407c03c01bc001f20f107403601a00b8058028a3c05e01f00dc04001f00d0066fc07f03b01b80b604f01f00ee3004901c008003201600a5f010007d03a016c07601d,0x154a14cc1483144713e3138c1369131212bb1264120d11b6115f110810b1105a10030fac0f550eff0ea80e510dfa0da30d4c0cf50c9e0c470bf00b990b420aeb0a940a3d09e6098f093808ee08a5085b081207c9077f073506eb06a20658060f05c5057c053204e9049f0455041903dd035302d5025801e70176011200ae00570000)))) else (if page < 19 then (if page < 17 then (0x15e0a204f824811e084e060e403901a80cc064e205f823c08003f81840b603e010007fb51abc0e406a0330192fc0f907903a019e0c905b827c12408003f81840b603e01deb102d01580a974014409e049007b811abc2fc17c0b003f01f20e805c02000fe07d03081580a803e01d8083e41ec0e806a83241710007c83841bc0dc0680267e41e20ee07083401920b0be03f010007f03e81d009a03bbf45d109602b015007d02680f006000cfe07e03c01c20de06783341800a004ef10147c408003041220408e017007803b010007c03a00ce2030416009d0488102f808003e81c40d605c01dc780c205b01f00ec04001f00b4780bc03e01d808003e01d00b4001c20de06c034018009e04c0243e41ec0f407883841b00b88003e41b00bf05b8264122037e203041700b00500103881000608274133c407c838418209902070836c1760a004e8253880f1070830413e040e203c41c20c10578102b00dc04f01f00f007603001780b404001d005f0833c17c09f04b02478811e03f816c04001f00cf101820b804080c758835c0b4054dd80da06b0352c08270039604130018ba60ac0165d305400a2fd82b805d8dc180040cbe0c8024689067013b4483300997e015802cbf00a80146db07001836d83680b5970180040c680ae0175a9051027804401eafe09c04c0070031a1c19c0cc0270132fa07a01f00f00760300168090017f20f106082f81780b805781038803001780a404001f00c802f88100070830413a0408c01600aa037010007c033c08d5e05a02b0153811b0c1aa05a02b702357835c0b40548c016006e02000e806402d1804c017c0ae03801b8080032014,0x12e5129c125011d2118610c7109510560f6e0f250ece0e780e140d940d170d010cc40c600c160bbf0b5b0af70a860a3009cc0982094508fb08b20868081e0787073e06e706aa06780646062105fc05d705b2058d05680543051e04f904d404af048a04650440041b03dc039d035e02ed028a022601dc01850146010700c800710000) else (if page < 18 then (0x2fc17c0b004001f80f905c02000fe07d030816c07c03c01d80823807d02d80ec04001d00cf3e376df010007d03d01a40ca03cf907983c41c20c9e20504150098034016005202000c8023f01f20f2078838419e0cc0500274125c407c83c81e20cf0500274132092043813be41920c005c028814009904a02481140600200062000f907903841b80d00678280125d58e0607d036819809b7e03880f907903c41980a204900b00517c05e02b415408c03e81e80b803c012eb10e203f00fe07d03081780b8050010555066030014404c0204001f20f60708354171e80b803e01d80b404001d006002ff813c09203e013008003e016007002000fc4060024c08001cf405c01f00f007602f010007401800be203e41e40f105782b414409d0497c83c81e20e106482e014009f0497e03e41e40f1070835019e0cc06482741252e03f819c07c03701800bc055c408003e41d00e10500267971c0c38810007c83d01e207f03b8193c41ca0bb05782b7880f907903c415e0ad0510217c81c20d805f02e016e0a204f8264125c407903c415e0ad0510232e8028813809200e6b10e205f82f80fc04001fc0fa06102b015007d2802480e006e03001780a4049c407c83c81e20cc05682a41440928c03e41d00b704c01dc0ea03801b8080033e20ec05d82bc15a0a4d6211807c83841b205401c00dc04001900a7102fc0c005401fc0fa06702080c0052024bf04001fc0f907903c41de0cf05c028810007f03e80f8077d00dda07f037819009f5541800a204c0248080018aaa0c0051027012404000e555060028813c092020007b880f206682bc1440a004f8274125abc1c006002d01580a9f20f206d0364132092b4e0c0057028808002e8003e41c20d506803341410007c83c81c20d406803341700a004c824be41e40f107403841b00cd05d82dc1640a204900dfe41e40f107083781a80cd06482dc125f20f1077034019a0ad054fc835419a0c904edf02dc13e09d04d026411de40f107403341760b805b82b41520a20495fa2e883c419a0c905d82e014409201600a3b51c0fe41e40f107503a4145f20f2078838419a0b0057828bc81e20cd05d82dc15e0ad051024be41e40ee07083681a80d0067832817c0b705902c415e0920277703781a00cf065021c09d2803400e006e03001780a40490007c83c41d00d8067833416e0a2,0x1ac219f6199f1987193018f4187617f9176e16ca1659160d158d150f148f144313f9138a130112c4124811d7116710dd107910220fa20f660f020e850e2e0def0d550cf10c800bf50bac0b1f0a9409d50989093008d7087e080d07c10778072c06d5064a05a6052904d30497044103b7032a031202c9026601f6012b00d500710000) else (0x76a37687102fc17c07903c010007f03e8173a01bb42f808003e81bc0cc06102d80efa083c81e00c00380103811abc38811e079038417009e04e826412407f02a008003fc407c03c81c20c004f82480f004000c7a03781ac0bc05c02d80f807803b00d5f807883b01760aa01600a3880f8079038418009f04901e00ac0540200063a007102fc0f806002000fe07d03c01c00de06602b0150080038018009804001fc681c407883b815402e0147400e205f82f80f8078830013e09c04001fc0fa07803b01900b604001c00c004802000ceda35783841b209902b0152dc070037819809c03b01680af8810007903c417c0af054f401e00e006403001680a804801400670235787102fc17c04001fc0fa06e0360183b5030416207f03e81c40de06deac7030e203e00fe07d038f101fc0fc07c03c81e00c105c027c13a090e203c81c209f04e8242e807101fc0a204f027012407f03e818404174814409e04c0078031d003880fe07e03c015c0a204f024810007f03e81c006002d00f74037687101fc0fc04001fc0fa03001780b7a01bb43880be050027c13408003f81f40c805e01c00c005e026e201fc0ae0260100064028008e806af0e205f01f80f907903801700a004c825012407f03e81840ac02000ff100fe07d030816c05402000feaf0e203800fe07d0300158060029013009004001f00c8058011ac41c0060e061c407901f406002d014808003201600a0023ab1c0c38807d01800b405202000c80580280088c82040fa03c01c00c804802000e8050019f40aa03c01c00c804802000c805801169c1900a204f012003df20f30740384171f20f407383601920b805bd5506002a014409202000a2aa830015c0a2049010005d7e01f20e705c02dc1600ad05480a3b81760b005782b413e08e8e82f01600ad05501f40f407402e00f007003200a70235781fc0be05400ff0235787102fe07d02a008003a019004555070030014409203001500815541900c00510248090040e201fc0f405b01e00a804001f00cd5507903c01800a204901c00811802b812406e02000c8023e81e80b603e01e00ec05402000e8067811abc1278d8ba20ec05d80b8058028ba00a204c00631a03b017602e01600a38817e08f02000fe05b01f008003fac41e406a03301900b4054e203e41e40e10510274132092ba40a204f027003c01c8003e41ca0d806482e3e41e40e105d82dc14409f04c824be41e40bb05b827c13a09904974035785f80fe07d032015009e04101ddf810007f03e81b80b604f01f4001f20f207403841b00d006682dc13e092,0x1d4f1cc21c421bf61b351ab71a3b19e2194a184817ef16d3167a161615bf154314b6145013f7136c132212951249117b10ee10200fbc0ec70e630d950d700cd60c3c0bb10b350ae90aad0a5709fe09a5093208dc083707eb076b070506ac063b05d5057e050204dd0484045204060395033c02d8028c024201d2016f00ef008b0000))) else (if page < 20 then (0xba40a204c0240030010e203c41c20c10488103e41e40f1070833415e0a2048fc83c81e20e106f028013a092048f102000f907903c41800af04f0274124040012807b8811808003c81c20d4068027c1340910100064029d58e061c40bf04001f20f407882000fe07d03200bf841800a10488100038018ba40fc07c83c81e20e106a02e01440a004e024812201c00c7102000f9079038418009e049018008001e00e0063ab18d8ba21c407802b815808003f81f406155038813609704780fe02f010007c032004bf45d10e202e015e099048823004b760af056829012208cba01c407903841a809200e0062e9028813809000e00438817f05702a013c09c04801fc0ae03801000580215c0a804f024006e02700f00438811c08c03e41e40f1070830012007d02a010004e02000e806402c010bf45d109402b015003701800980117e038817f07883a012207603a00f8078038010006402c014e203c81e20e4057829812208ec680ae05400dc04f8d8ba20ae05400dc04fc40bf82780fe07d03c01800ac054010007c03a0198f04601f20f107083701780a004e824407c038010007c032016e106682f014009d04a02474419742300fc07c83c81e20e106802e014009201b808003a01900b6b034385f01780a004e824410007f03e80ec02bc407c83841820910204701f20e106f033c17c0a004f824407802000e80538817f06002e013c09204881fc0fa057020008003a019e2047818009e04e02600fe05702000800317f07f03f01f20f207883841800bb050027813409804902440ec06002f015c08001c00c005aaa009c01a00a004eb10e204601f20f2070836414009d0490150040019f206e03581760a004e8248119c407f03e41e80f207883841ac099048ec02dc140099048821ff81f20f107083601ac0ce0500278123e40e106e835819a092e203e41e40e104c824008001e00871023c0f9079038413209003f815c08002000863405702b007602beac7030e203e01e007f03ee3409d02b815807f03e80f807601f00ef101fc0fc07c038018209904881032f03001440900200042bf0240021c407903841bc0a004f82678811e04f01fc0ae02000f80776d07101e608003f81f4080020e203e41e60e104f8274123c408f03e41e60e1060026410007f03e8100041c40bf05f01f20f3070830013209104001fc0fa040e203e41e60e106082000fe07d02000838807f03e80800237c08e02000fa05b01d808003bc40bf83cc1c20c003f81f40f205b02000838817e0be02000fe07d03c816fe41e60f10700304170098e203cc1c20de067827c133c0c38817e07c03cc1e008003f81f78185f02f00f304001fc0fa0790388190078037,0x1e941e481dfe1d9b1d2b1c861be11b3a1ae41a23197e18f1186417f117a8174216f6165115ee1508149513d41370133112e512401174111e10430fa90f5f0eba0e080d7d0c560c170b700b0d0a8f0a4609c90980090f0877083807df075f06ee06a2067d062605c2055c0505046d03c8034a030d02a9021e01ba0164010d009a0000) else (if page < 21 then (0x38817f0be03e412208003f81f4041fc0fc07c83cc1c00d805b8247ab071023c0f9060827012208003f81f408002000e7101e409f04e8248123c407c83c81c00c004e82440c004c0200063880fe07e03e41e80f206d033018009e04e8248122070030010003df80f9079033018009e04e8248122070030013808001ef9079036818009e04e8248122070030013008001ee204a02300fe07c83c81b40c004e02440ea070030010004001ce203e410007f03e81c4041c40bf81fc0fa07803701a80d0064030816c0b204e024008003f7d03d01e00d406102f01700b6059027013009003e01e00ec04001de041c40bf03e418209e04802000fe07d0300100041c408f03e41c20c104f02400fe05b0200080038010e203e41e40e106d030013e092048813808001ce203f81f80f9079038018009f0488180080018bc05682a81520910467101fc0fc07c83c818009f048818008001c00c71010007f03e8168041748afe1c4060828413207f03e8184044020eac70331b17443880ae05602a010007f03e80c35817e438817e07903041620ad04f827410007f03e8187ab1c0cc6c5d10e205f82820f907903c412409004001fc0fa04101c00b7a083c81e00900380042fc08003f81f40c204f01f00ec05fc407c83c41820adeac7030e202000fe07d02f0170082020ba00a20480043880fe07e03e01c00c104e8244081c403f81f40e206102e013c041c4079033c15e0ad0490244119c4078830413a09102071026c0f807903c418009d04881e00ec05702000f8059c4078830413e0910207101fc0fc07c038012609102000831b17443880f907903c41dc09204880b8059ac0ba21c407c83c81e209204881300596004001fc0fa0610278134041ac038817e060024410007f03e819c08002cbe01fc0fa06102680ec05be40d606682ec14009d04902478813607c83c818009804902440fe076033810007001800b5f80e203f01f20f2078838013a0910160063880f907903c419a0ad0490247ab18d83880f0060827012409104001fc0fa04000e006358071025c0ec060029012206e026010007c02ceac6360e203c01820b804e024812208003f81f408001e00e71026c11803b00f8052025010006402c0148c0190098037016009404402000c8050024010006802b880f907902bc1520990490247880f90790398180098049024408002e0140063ab1c0c38808003f81f40da06402f0104041da8d5e17e04001fc0fa07a03881b407c037eac5d10e203e41c209104001fc0fa07203681780980410128082fc17c07c83c41c20b804c824410007f03e8104077f20f207883841b809f0490247811a1c19c07f02f8153ab18d8ba21c4078030416209104001fc0fbf20f206d035016e0a004c8250125c407f03f01f20f2070030013e099048818008174814409e0480078021580a8051027812002500f00438810007c83c81e20c005782741240900200094021c407c024c120010,0x215e20ed208a1fe31f991f0e1e351d841ce01c141bbd1af11a18197118cc1834179c175316bb167115e4154a149613ae136212f112b4123412021191112d10c9107f0fcd0f830f120e850e050da10d140cbd0c5a0b9b0b0e0aaa09f6095c089b0810075e06fa066205d50548047a03d503720326029902290191014500e2003d0000) else (0xe205f82f80f9079030014409c04882000fe07d030016c08203e01d808003dc40be03e41e40c004f824410007f03e8180041c0cdda1c40bf03e41e80f207882000fe07d03201800bc0410105f81f20f407903c41c20da05c027c12409104001fc0f403ee205f01f20f2060024410007f03e81000417e0be03e41e40f1070836817009d049024410007f03e81e807c03ce205f81f20f206d030013e09104001fc0f40700300100039c407c83001260910300100041f20f207883841bc0da04f8248123d58dda0f907a03c81e20da05c02480fe07703501900c0037,0x6d005dd0545047703b8032d02540195013100c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1354 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8449 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i else 0x1000000000000000005000000000000000000000000000000002040000000000010000000410020001a0000001080000024800000140000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8450 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8450 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8450 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8450 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8450 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8450 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8450 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8450 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8450 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8450 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8450 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8450 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8450 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8450 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8450 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8450 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8450 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8450 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8450 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8450 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8450 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 10, refAt (1344+i.val)<8450 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1354) : refAt i<8450 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8450, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1354) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8450, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1354
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6768054c296c015302a90054c0a9c0153058f0054c16340153058b0054c0d64015303650054c1e74015301030054c02a406bf029101afc03a406bf00f501afc29f406bf028903b1402a614b600a982c6802a60b1200a98053802a614fe00a982c7802a606ca00a983ce802a6015a00a98489802a60152035f823e80d7e06b2035f832080d7e0b02035f82be80d7e0af2035f82ba80d7e0ae2035f829480d7e0a4e035f853680d7e0b16035f827480d7e0552035f815380d7e10c6035f81af80df606fa038781eb80e1e07b60387849c80e1e14260387842980e1e11ee0387814b80e1e046e038784aa80e1e0512038782b380e1e075e03878004823d206fb04ff01bec218c06fb058f01bec162c06fb01eb01bec265c06fb019901bec1fec06fb019301bec29f406fb062d01bec0a2406fb089501bec1ba406fb037d01c3c099c070f018f01c3c1d1c070f053301c3c09940f3d035f82c680d7e14b6035f82c780d7e06ca035f83ce80d7e0156035f84c680d7e06b2035f829480d7e0a4e035f853f80d7e14da035f82c580d7e09d2035f81d180d7e074e035f849c80d7e1426035f842980d7e11ee035f814b80d7e046e035f81af80e1e0512038782b380e1e070e03b78004823d206cb035901b2c18d406cb051501b2c29fc06cb0a5b01b2c124406cb058d01b2c162406cb00a701b2c121406cb02a701b2c266406cb058301b2c0d94076f043501dbc03d4076f064501dbc18f4076f06c501dbc1594076f04bf01dbc12cc076f0125043e40d9606b20365832080d960b02036582be80d960c6a036582de80d960ae6036582b780d960b160365853680d9608760365836d80d9605120365840e80d960af60365827f80d9614fe0365827480d9614b6036582c680d960b120365805380d9610c6036582c780d961272036584c980d9611ee0365811b80d9606f2036582b380d9607ea0365824080d960012036581b280ede118603b7827780ede132e03b780d480ede138e03b781e480ede0e9203b7801e8244a06cb098d01b2c1e0406cb0039036940d6614fe0359853680d660b160359827480d6614b60359814580d660922035982c680d660b120359805380d66090a0359815380d660b22035981b280d660fea035983d080d6604aa035982cd80d6606b203b7807a80ede0c8a03b7831e80ede0d8a03b782b280ede097e03b7825980ede024a03b7833280ede0c0e03b782bf80ede0af603b782bb80ede074203b7827b80ede09fa083881d0c15cc0743056f01d0c163c074304eb01d0c1fd40743062701d0c296c074302a901d0c218c0743058d01d0c0e84076f087301dbc255c076f094901dbc2174076f06bb01dbc073c135103a182b980e860ade03a1852d80e860b1a03a1809480e860b1203a1805380e86090a03a1843180e8614f203a181db80e86118603a182db80e86006203a184c680e8608ce03a1804e8155a06b30a5b01acc124406b3059101acc29b406b3036501acc1fd406b3058b01acc13a406b307a101acc095406b3059b01acc1ac406b309c501acc163c06b304eb01acc189c06b30a7f01acc0a9406b3058d01acc04a406b3058901acc029c06b3048501acc218c06b305b501acc0d64074303e701d0c181c0743057f01d0c15ec0743057701d0c15cc0743056f01d0c16dc074303b701d0c151c0743091301d0c00d40743003f01d0c027c0743098d01d0c155c074303a101dcc2174077306bb01dcc073c135103b783fa80ede14b603b782c680ede025203b782c480ede014e03b7824280ede033a03b7853c80ede109e03b7832c80ede038603b780e780ede006203b784c680ede135203b7804e8155a06cb0a7f01b2c162c06cb04e901b2c296c06cb058d01b2c162406cb00a701b2c0aa406cb048501b2c0a9c06cb058f01b2c2a2c06cb079d01b2c040c06cb036501dbc0a44076f00e901dbc03d4076f064501dbc1b14076f08ff01dbc1d8c076f02a101dbc0a8c076f072b01dbc08ec076f0289038b40d9614b6036582c680d960b120365805380d9614fe036582c780d961516036583ce80d96015a0365848980d9601660365835480d960922036582c880d960b160365827480d9605160365809480d9605520365824280d9610c60365854880d9610e6036582b780d960ae6036582bb80d960af6036582bf80d960c0e0365854980d9606ca03b7854480ede128a03b782da80ede077203b7815080ede097e03b7854780ede01ee03b7824d80ede094603b781e780ede0e2603b782ab80ede04ee03b7825a80ede0d4a03b7830b80ede0d4e03b681dcc1aa407730a5b01dcc12440773059101dcc16340773012901dcc1214077302a701dcc1a5c0773076901dcc21a40773049b01dcc28dc077307eb050c40d960b1e0365854980d9609de0365843180d9614b6036582c680d960b120365805380d9614fe0365854580d960f3a0365805680d9612260365835480d9615220365843980d960ade036582b980d960aee036582bd80d960afe0365830380d9601520365823e80d960922036582c880d9614da0365814580d9609120365809480d9605520365815380d960b36036581ea80d960d62036582ac80d96121e036580d480d960cc6036581b280ee6138e03b982e380ee6054203b9825f80ee6120a03b981e880ee6126e03b9829d80ee60eda03b9814780ee6093603b9843280ee60e2603b981e680ee6096603b9808780ee60cca03b981d980ee60d4e03b980bc80ee6148603b8849bc1ac4126f0663049bc1604126f057b049bc15fc126f0607049bc162c126f04e9049bc218c126f0589049bc0a8c126f008b049bc0494126f0783049bc1994126f0597049bc0a64126f0739049bc24dc0a3505c782c68171e0b1e05c783ce8171e0b1205c7823e8171e14b605c782488171e025205c782428171e054e05c783128171e0d2e05c783b48171e10d205c782e38285609360a148549c218c15270a5b0549c1634152705890549c029c15270a7f0549c163c15270a8b0549c1e74152700ad0549c244c1525) (ReplayFast.packedGroup 4 0x1afc296c06bf058d01afc162406bf00a701afc02a406bf016501afc04cc06bf091301afc163c06bf013f01afc1e7406bf013701afc29b406bf028b01afc04a406bf02a901afc121406bf02a701afc218c06bf082d01afc2a1406bf035f01b2c13bc06cb0a7901b2c29c406cb087301b2c0f0c06cb03c501b2c0a0406cb00eb01b2c094c06cb0a7501b2c29cc06cb04df01b2c240c06cb00f701b2c047406cb00c701b2c0a7406cb03b501b2c28e406cb07cf01b2c27dc06cb010f01b2c09ac06cb009901b2c1ff406cb026103ad40d7e14b6035f82c680d7e0b12035f805380d7e0152035f80b280d7e0266035f848980d7e0b1e035f809f80d7e0f3a035f809880d7e0552035f815380d7e06be036581ca80d9607860365847e8298206bf058d01afc163c06bf00a901afc04fc06bf079d01afc2a1406bf0a5b01afc162406bf00a701afc059406bf013301afc244c06bf013101afc29b406bf058b01afc13a406bf028b01afc156406bf035f01b2c0dfc06cb03c501b2c1eec06cb08fd01b2c094c06cb026501b2c0d8406cb01ad01b2c1a3406cb0a0b01b2c077c11c1035f82c680d7e0b1e035f805480d7e027e035f83ce80d7e150a035f80b280d7e0262035f853680d7e0b16035f827480d7e14b6035f814580d7e0252035f82c480d7e014e035f843180d7e150e035f848480d7e11fa035f81ba80d66151a0359854180d660a5a))
def a0 : List (Nat × Nat) := [(84,0xe205f01f209104001fc0fa020), (428,0x2fc0f907903c41c20da05c027c12409104001fc0f403e), (431,0x3880f9079030012208003f81f40c0020), (464,0x6340e205f01e40c105c024812208003f81f40c2020), (1179,0x1d00cba1c408c03e41e80f206c01fc0ee06401c0080032014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6d006ac162c01ab04e9006ac263c01ab058d006ac04a401ab0589006ac029c01ab0485006ac163c01ab00d5006bc189c01af04eb006bc035c02ff06bf00bfc1ae402ff084b00bfc05fc0317081100c5c29340317019d00c5c1b240317018b00c8c04c40323016500c8c23f40323091301614062e0b1a018b82428062e0252018b84c78062e14b6018b80548062e0b16018b82748062e0c4e018b82c78062e09d6018b85368062e01ae018b835f8062e0d72018b84258062e02fe018b84088062e149a018b80ce8062e04ae018b80c58064603220a6680cec267c033b058d00cec205c033b02d900cec0b54033b02db00cec014c1245019180548064614b6019184c7806460b1a019182c480646014e01918364806460f02019184898064605420191825f8064613e602ee80c5c162c031704e900c5c189c0317058f00c5c13ac031706bf00c5c02a403170a5b00c5c263c0317058d00c5c053c0317015100c5c263414c9017f8054805fe14da017f852d805fe131e017f82c6805fe05a2017f817c805fe05c6017f8364820fa01af058f006bc13ac01af0627006bc218c01af0a49006bc15bc01af0573006bc15dc01af057b006bc15fc01af0607006bc162c01af04e9006bc251401af0341006bc16d401af0581006bc095401af0811006bc293401af057d006bc07bc01af0579006bc09f401af01d5052b40356015200d58536803560b1600d582748035614b600d5814580356092200d584c7803560b1a00d58094803560b1200d5805380356090a00d5843180356066a00d5819980356134200d5815d803560ab200d58129803560afa00d582c0803560cc600d5806a8035e05e200d7807c8035e006a00d7806b805fe121e017f8165805fe0902017f841f805fe1246017f800f805fe00a2017f80a8805fe0be6017f82b2805fe0546017f8044805fe024a017f825b805fe0aa2017f838a805fe10fa017f811a805fe046e017f8196805fe0626017f80048157201af0a5b006bc263c01af058d006bc162401af00a7006bc0b7401af06c9006bc244c01af014f006bc0594131900d5843180356131e00d5805480356134200d582be803560b0200d583318035614da00d5819a8035604a600d5852d80356051600d5815d803560ab200d58248803560b2200d582c3803560b1600d58274803560b1a00d58094803560b1200d5805380356090a00d582c78035603d600d584ac80356118e00d5816e80356059600d5848e8035608b600d5847e8035604ee00d582fd80356029e00d5815080356097e00d5838c8035613e600d584668035603ba00d58192803560ad200d5833880cc201530a6d0054c296c0153058f0054c16340153058b0054c02a401ab013f006ac050c01ab079d006ac035401af0635006bc10ec01af06db006bc0a2401af00d700bfc10d402ff00e900bfc03d40ec500d782c68035e0b1e00d780548035e027e00d783ce8035e01aa00d7831a8035e14b600d782c48035e014e00d780b28035e026600d784898035e079200d780988035e132a00d784cb8035e06f200d7847e80e6a01ab0a5b006ac163401ab0589006ac029c01ab00a9006ac059401ab0133006ac244c01ab058f006ac04fc01ab079d006ac050c01ab0a6d006ac162c01ab04e9006ac0a9401ab0491006ac04a401ab02a9006ac121401ab02a7006ac218c01ab0591006ac067401ab00e9006ac03d401ab0541006ac159401ab0763006ac033401ab00d5006bc1b0401af0a7b006bc189c01af04eb006bc217401af0a41006bc29e401af06bb006bc09f401af01cf006bc166c01af095301d9403560b1a00d58242803560b1200d5805380356025200d5852d80356054a00d5805480356033a00d580748035601ea00d580a1803560a8200d580b2803560aca00d583b180356019a00d5806280356051200d5814e80356050600d582c5803560d8a00d5804280356011200d5804580356054600d5814880356092200d582c880356026600d58489803560b1e00d5809f803560f3a00d585368035609d200d5814580356054e00d58431803560c4a00d58416803560d9600d582ba803560ae200d580c88035610e600d581bf80356078a00d5845580356077a00d582b78035609de00d5811a803560e7200d582b9803560e2e00d58437803560b7a00d5826f80356054200d58280803560afa00d582c0803560cc600d580d98035612aa00d5811e803560f9e00d5813580356006e00d581af8035602fe00d58399803560e1e00d5851480356076200d5801580356078200d580f8803560e0600d5835580356031600d580fa807e2005700d50015c035c005706030015c11c4005705d70015c11740057002b01b2c1f2c0c85035f839a80d7e0e5a035f80bd81c3a047b029d011ec0a0c047b027f011ec034c047b03c1011ec07c4047b01f9011ec1c0c047b017102f2406ce03460a0a80c8c296c0323019d00c8c03d4032306cb00c8c16340323048500c8c1624032300a700c8c04a4032302a500c8c02a4032300e900c8c050c0323054100c8c05940323056500c8c1d8c032300cd00c8c03140323028900c8c0a74032306c500c8c0a8c0323058f00c8c04fc0323079d00c8c29b40323058b00c8c13a40323028b00c8c218c0323067b00c8c07ac03230a7900c8c0e5c0323038f00c8c08d40323073900c8c21bc0323087700c8c14040323039300c8c064403670a3500d9c293c036701e100d9c0e440367038b00d9c06cc047b06a3011ec08f40a3500cd806280336026200cd8018803360e9600cd83e78033612ea00cd806680d7e01a60a6880cec296c033b049100cec1644033b058d00cec1624033b00a700cec02a4033b016500cec04cc033b091300cec163c033b013f00cec1e74033b013d00cec29b4033b058b00cec13a4033b02a500cec04a4033b02a900cec1214033b035f00cec1e84033b09c500cec151c033b025500cec067406cb06c301b2c213c06cb0a7901b2c070c06cb01cf01b2c29ec06cb054501b2c102406cb003101b2c014c0aad) (ReplayFast.packedGroup 3 0xcb83898032e0ed200cb84608032e053600cb81508032e02c200cb83b18032e051200cb80628032e065a00cb811a8032e0e2e00cb81288032e0a0200cb82688032e112e00cb82708032e065e00cb85188032e146a00cb8065805fe11d6017f818e805fe0662017f83e8805fe11ae017f826b805fe0bd2017f804c805fe064a017f82f3805fe04fa06b6806bc0a9c01af0a5b006bc03d401af00e9006bc239401af058d006bc04a401af0589006bc029c01af0485006bc00c401af078f006bc1d8c01af00d700bfc059402ff00cd02b24035e14b600d782c68035e006200d782458035e091200d782c48035e014e00d781538035e0ac200d780a78230201ab0a5b006ac124401ab0591006ac02a401ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb806a8032e10c600cb84d08032e0afa00cb82c08032e01ae00cb816e8032e09de00cb81538032e14b600cb807a8032e01d200cb84728032e050600cb83318032e057600cb85368032e066a00cb82488032e0b2200cb82c58032e09d200cb81458032e091600cb82448032e0b1a00cb80948032e0b1200cb80538032e055200cb82428032e0cf6) (ReplayFast.packedGroup 0 0xcb82c78032e131e00cb80548032e054a))))
def a1 : List (Nat × Nat) := [(21,0x1d58e065540be83900fe07403781640a204f01e00e006402d013006402c00a), (84,0x7101f209104001fc0fa020), (101,0x38817c07c83c818008003f81f4080020), (102,0x5f40f407803781840bc05c02d81640a203e01e00ec04001d), (106,0x1c407c83c810007f03e8180080020), (107,0x6b10e202000fe07d03c018404001d), (206,0x3880ae056027813809804801fc0f405b01e0080038010), (217,0x1f20f206d035016e09d04c8250124091), (431,0x1f80e006d03501780a004e8268128091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd582bb803560af600d582bf803560c0e00d582da80356128a00d5809f80356016600d580578035608fa00d5852d80356090a00d582c5803560f7200d5836a80356149600d5804480356053a00d5808e80356022e00d5807580356093e00d5819f803560c4200d582d1803560aae00d580fd8035611f200d5844c8035600d600d583f080c52019703410065c256405f10037852d800de0922003782c8800de0b1a003782c4800de014e003782c7800de0056003783ce800de015a003780ae800de12260037809f800de0156003784c6800de01660037829a800de015200378536800de0b1600378274800de131e00378094800de055200378242800de10c600378170800de05aa003784f0800de05c600378129800de0ae2003782ba800de0af2003782be800de0b0200378331800de006e00cb807b8032e093600cb82518032e105200cb83898032e0ed200cb82ab8032e03fa00cb84598032e053600cb825a8032e08f200cb825f8032e0bce00cb83348032e0c2e00cb813e8032e116a02d6801bc1604006f0663001bc296c006f028b001bc00ac006f06a9001bc1564006f0253001bc1244006f0591001bc1634006f058f001bc1e74006f015d001bc162c006f04e9001bc1ee4006f0a4b001bc0a8c006f028d001bc03ac006f08e1001bc209c006f0677001bc080c0e5d002b84c7800ae0152002b84cf800ae14da002b82c5800ae09d2002b82c7800ae005600378320800de06160037819c800de1322003781a5800de0b0200378313800de09d6003781a2800de130e00378302800de0afa0037852c800de0af2003782ba815c20057098f0015c02a40057099f0015c15ac00570a6d0015c162c005704e90015c0a9400570a5b0015c1634005701290015c1624005700a70015c1214005708630015c163c005700d50015c03a4005700f50015c00ac006f0627001bc13ac006f00370065c04cc019701650065c050c0197087b0065c1b14019705650065c1504019707630065c0a8c019702890065c0314019700cd0065c032c01af00d70080c0954020306050080c1c540203019b0080c08d4127500d784c78035e0b1600d782748035e14da00d780548035e005600d7852d8035e01aa00d782c68035e0b1200d780538035e006e00d780b28035e0d8a00d781518035e01ea00d780748035e028600d783b18035e051200d782a08035e018a00d782428035e025200d781528035e0aca00d780668035e019600d7835e8035e010a00d780928035e011200d780458035e026600d7843d8035e026e00d7809a8035e0c4e00d784318035e149200d782b78035e0ae600d782bb8035e0af600d782bf8035e0c0e00d782498035e055200d781538035e0b1e00d785288035e061200d7817c8035e0d6200d784838035e0d1e00d780cd8035e0cc600d781688035e04fa00d7852a8035e0b0200d781908035e0afa00d784a88035e0af200d781948035e0aea00d780e08035e115200d782df8035e13b200d7819e8035e08d200d7830d8035e000200d7851a8035e102600d7834c8035e0bb607788065c0b7c019702e30065c08d401970255038a400de00560037852d800de01aa0037807a800de01d200378248800de0b2200378054800de14da003782c5800de09d2003784c7800de0b1a00378094800de090a003783b4800de054200378065800de02a2003780b0800de006e00d782a08035e0ec600d781448035e018a00d780698035e01ae0101812a80406109a0101837880406046a0101817980406107e02cc806bc1af401af0291006bc218c01af098f006bc292401af056f006bc15cc01af0577006bc15ec01af057f006bc162c01af04e9006bc122c01af02a7006bc294401af02f9006bc20fc01af02d1006bc069401af04cd04a54034e0d7a00d382c78034e09d600d383138034e10c600d382c68034e0d1e00d380c98034e033600d383028034e14a200d380698035e037600d784548035e064200d7851880cf201a706b10069c198c01a705810069c15f401a705790069c09f401a704bf0069c11d401a706270069c218c01a70a490069c15bc01a705730069c15dc01a7057b0069c15fc01a706070069c162401a703290069c27ac01a7094f0069c072413a100cb82c68032e090a00cb80948032e14b600cb806a8032e01d200cb83b48032e054200cb823c8032e08ea00cb83898032e053600cb82c78032e005600cb82758032e0c4e00cb807a8032e10c600cb84c78032e015200cb85248032e0ade00cb82b98032e0aee00cb82bd8032e0afe00cb83038032e14da00cb82c58032e09d200cb82458032e091200cb82c48032e014e00cb81538032e0d8a00cb82b28032e118200cb81518032e024a00cb814e8032e0b0200cb84be8032e0afa00cb85288032e0af200cb812a8032e102200cb83da8032e0aea00cb80f78032e11fe00cb839b8032e0b8600cb82df8032e04fa00cb80808032e117e0596801bc03a4006f014f001bc0584006f098d001bc1504006f0763001bc0b8c006f0289001bc0314006f0255001bc0b7c006f02350378400ae01aa002b8054800ae14b6002b84c7800ae0b1a002b82c4800ae014e002b8065800ae0266002b80b2800ae00560037843d80bc200570a5b0015c0354005700f50015c03a4005700cb0015c050c005707630015c0a240057058b0015c13a40057058d0015c1624005700a70015c0594005706c50015c0a8c005700a90015c263c005702a70015c218c005709a10015c15f4005705810015c2394005700c50015c0cb4005707390015c29b4005703350015c08d4005700890015c022c005705650015c04bc005702a50015c035c005702dd0015c124c005702bb0015c0c140057082d0015c15d4005705710015c16e40057056d0015c1684005706630015c1244005705910015c04a4005704850015c18940057058f0015c241c005702cb0015c1204005708bb0015c21dc005703310015c28d400570a4f0015c034c0057032f0015c0c94005707cf0015c2224005700370015c00ac0639) (ReplayFast.packedGroup 4 0xaf8431802be131e00af8054802be14b600af82c6802be0b1200af8053802be0b1e00af8015802be0f3a00af8056802be02ba00af8489802be006e00af806a802be12b200af8503802be0ae200af82ba802be0af200af82be802be0b0200af8331802be051600af8354802be0ab200af8536802be019600af8129802be092200af82c8802be0b0e00af80578035e08fa00d782c58035e09d200d780948035e0f7200d7836a8035e149600d781518035e011200d780928035e053a00d780758035e0aa200d7838a8035e05ea00d7814b8035e045e00d7811b8035e040600d783458035e0b5e00d781758035e04fa07e0806ac263c01ab0a6d006ac02a401ab0a5b006ac163401ab0589006ac029c01ab058f006ac00ac01ab079d006ac02b401ab015d006ac244c01ab0037006ac032c01ab0491006ac164401ab013f006ac02cc01ab06a9006ac11f401ab0863006ac292401ab056f006ac15cc01ab0577006ac15ec01ab057f006ac181c01ab0129006ac0aa401ab0485006ac251401ab05b5006ac160401ab057d006ac15e401ab0575006ac294c01ab05c1006ac235c01ab0327006ac1a9c01ab00d5006bc126c01af04a3006bc1c4c01af0769006bc155c01af04b5006bc12fc0c4100d582c680356025200d582c480356055200d58053803560b1e00d58015803560f3a00d580ae803560d4e00d5843180356131e00d5805480356149200d582b7803560ae6))
def a2 : List (Nat × Nat) := [(21,0x7101f208003f81f4080020), (27,0x1c407c83c813808003f81f40c0020), (87,0x1c407c83c810007f03e81800bc020), (101,0x1c407903c013a090038018003c010), (105,0xeac1c40be03c81820b804f827412008003f81f40ea0700308178080010), (106,0x1c407c83c81c008003f81f40c0020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17b83b88178a00bb081d002ec15ec00bb057f002ec181c00bb0103002ec035400bb002b002ec296c00bb0491002ec163400bb0129002ec162400bb00a7002ec121400bb0989002ec165400bb039d002ec10dc00bb0357002ec223c00bb0593002ec03b400bb0031002ec1b2400bb098d002ec1e0400bb0663002ec1c4c00bb0913002ec027400bb0475002ec11e400bb04bf002ec0f2c00bb0557002ec25dc00bb04b5002ec199400bb0125002ec28cc00bb005d04b54040e01aa0103852d8040e0922010382c88040e0056010382c68040e0252010382c48040e014e010381548040e090a010381538040e10c6010382c78040e0b16010384d38040e0cc6010382c08040e0afa010382bc8040e0202010383138040e09c6010382758040e0f42010383938040e035e010382988040e0386010380e78040e141a010380888040e0062010383648040e0206017b8489805ee0262017b809e805ee0f76017b847e805ee0aae017b8132805ee122e017b8233805ee0caa017b80c6805ee133a017b811581a320223069f04614040e00560103852d8040e0b1a010380948040e0b12010380538040e090a010380768040e0062010384c68040e01ae0103804e8040e0c0e010382ab8040e0afe010384d48040e0af605768080c296c020304910080c16440203002b0080c269c020306630080c16040203057d0080c160c0203048b0080c12240203058d0080c1624020300a70080c218c0203058f0080c162c0203081d0080c00dc020305bd0080c15ec020300ed0080c1b24020305730080c15fc020309130080c15bc020306070080c246c020308730080c16d4020301eb0080c035c020301310080c23f4020309170080c139c0203096904634035e131200d782ca825fa01ab0a5b006ac124401ab0591006ac00ac01ab098f006ac163401ab0129006ac162401ab00a7006ac121401ab02a7006ac189401ab0151006ac056401ab015b006ac057c01ab0163006ac059401ab00d5006bc0a7c01af00d70080c1af402030a410080c29e4020300cb0080c223c020305950080c12f4020304830080c048c020306930080c1f64020305630080c1a5c020308690080c23e40203049b0080c127c0203049d0080c155c020304b50080c185c020306a10080c12b4020304ab0080c12bc0203008d0080c03940203010101e140396096a00e582c480396024600e5824180396091600e58244803960b1a00e58053803960b1e00e582c580396107e00e583a880396004a00e5830e8039608aa00e580728040e01ce010380888040e0eee010382fb8040e00a6010383bd8040e055a00da8080c06a40203020f0080c0ef4020303bf0080c0eb40203017b0080c075c02030173037d4035e01aa00d782c68035e02ca00d7852d8035e029e00d784c68035e02c600d780ad8035e02a200d780158035e055200d781538035e01ae010184fe80406147a010184d18040607020101841f80d7201af0491006bc164401af058d006bc04a401af0589006bc029c01af0485006bc0a9c01af0863006bc163c01af058b006bc20b401af08db006bc0e7401af0395006bc00dc01af0575006bc230c01af04bd006bc120c01af0693006bc1f6401af0563006bc15f401af0697006bc21a401af0297006bc23e401af038f006bc127c01af0581006bc0a6c01af0391006bc155c01af0663006bc12d401af0617006bc1a8401af0385006bc139401af01d7006bc182401af0891006bc1ec401af0053006bc19fc071500d582c68035602ca00d5852d80356029e00d584c68035602a200d58248803560b2200d5801580356055200d581538035610c600d582c580356134e00d58331803560b0200d582be803560af200d58057803560d7a00d5853c80356019600d5827180356148e00d580d38035610ba00d585068035610e600d583f680356107e00d5813380356122e00d584f180356099e00d5810a81a32019706bd0065c198c019705810065c15f4019704890065c218c0197058b0065c2074019705bd0065c15ec019705730065c15fc0197056f0065c181c019708730065c16d40197083f0065c245c019704e704bc402be005600af84d3802be0cc600af82c0802be0afa00af82bc802be0b1a00af80b2802be14b600af80a7802be131a00af80a8802be055200af8153802be0b1e00af82c5802be006e00af8271802be09d600af83d0802be015200af8313802be0e4e00af841f802be0a6200af8513802be141a069e8054c162c015304e30054c0aa4015306c10511400de10c6003782de800de11b6003782b9800de0ade08c28015c296c005704910015c263c0057058d0015c04a4005705890015c029c005704850015c218c0057067b0015c163c0057058b0015c02a400570a490015c15bc005705730015c15dc0057057b0015c15fc0057002b001bc1e74006f00ab001bc02b4006f00b3001bc04fc006f015d001bc2634006f0913001bc00dc015f05150057c14ac015f062b0057c0b94015f02fd0057c13bc015f01eb0057c064c015f01e70057c09dc015f05570057c127c015f04a30057c1c4c015f07690057c1ee4015f06d50057c12cc015f04bf0057c049410f9003782c6800de0b1e00378015800de0f3a003780ae800de027e00378081800de0a6a00378431800de131e00378054800de1492003782b7800de0ae6003782bb800de0af6003782bf800de0b1600378274800de14b600378245800de092200378244800de0b1200378053800de055200378242800de054e003782c8800de006e00af8148802be01d200af807a802be11fe00af8525802be0e5600af811d821c2006f0a5b001bc1634006f0589001bc029c006f058f001bc00ac006f079d001bc02b4006f015d001bc244c006f06a9001bc14d4006f00a9001bc29b4006f028b001bc263c006f0863001bc00dc015f00cb0057c0354015f02530057c1564015f090f0057c2564015f0a070057c15c4015f05750057c15e4015f057d0057c02bc01af028f006bc03dc01af0855006bc07f41051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11f82b48047e0946011f81c98047e0aae011f84208047e04ee011f81338047e0d4a011f80468047e00e608a28073c04f401cf01310073c00ac01cf0a5b0073c122c01cf04890073c263c01cf058d0073c04a401cf05890073c029c01cf04850073c03b401cf00310073c1eec01cf08fd0073c1d2c01cf05570073c11cc01cf047b0073c118401cf00e30073c0d5c12e100e382338038e08a600e380a28038e028200e382458038e092200e382448038e0b1a00e380948038e0b1200e380538038e090a00e380918038e0d2600e383ec8038e0c6e00e3829d8038e0eda00e3830e8038e0ed600e382508038e096e00e380718039e01ce011f808f805ee0bbe017b83a1805ee12ce017b8252805ee094e) (ReplayFast.packedGroup 2 0x39e0b1600e782c78039e03d600e7802e8039e027a00e7809d8039e020600e7814f8039e01aa00e780158039e14b600e782c68039e025200e782c48039e014e00e782428039e10c600e783128039e01ce011f832c8047e073a011f82418047e0246011f829d8047e0eda))))
def a3 : List (Nat × Nat) := [(21,0x3880f904001fc0fa020), (27,0xcbc1c4060027008001c), (46,0xe205f01e40c004e024410007f03e8180080020), (84,0x75631b07101e00c104e024410007f03e810003c01c), (87,0x1d5838817f078027012208003f81f4080020), (101,0x381071023c0f2060027813a07f030016c080020), (106,0x38817f079024410007f03e8180080020), (107,0x37687102fc17c07c03c81e008003f81f40b805b), (113,0x7102fc17d07c02000fe07d03c81d00e006002e016c07002b00c004001a004), (114,0x3881780a704781f008003f81e40e807003701b40c806002f016c09804a024011805602000f806802e010), (115,0x1c4079038418009f04e024410007f03e8180080020), (128,0xe205f81e40f0060027010007f03e8180080020), (129,0x7101e40f004e024410007f03e8180080020), (136,0x2e8028813801c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58b0057c25f4015f06070057c15fc015f057b0057c15dc015f081d0057c138c0741008581538021605520085802e802160522008580158021614760085852d8021601ea00858074802160922008582c8802160b1a008582c480216014e008582c58021602a2008580b08021602ca008583b1802160f5a0085814480216010a00af853c802be148e00af81e5802be10b200af841f802be04ce00af81bd802be0dae00af80d1802be099a068c8042c00ac010b05950042c223c010b06630042c1604010b057d0042c15e4010b05750042c15c4010b058d0042c0594010b0a5b0042c053c010b098d0042c0544010b02a90042c0a9c010b08630042c02bc010b00370042c1964010b03830042c28f4010b09a30042c16e4010b05bb0042c20fc0ca5005d80158017614b6005d8248801760912005d82c6801760252005d82c480176014e005d82428017610c6005d82c78017600ba00858354802160f3a008580568021601660085809f8021602ba00858489802161312008582ca802160b260085806a8021614f200858439802160ade008582b9802160aee008582bd802160afe008580358021607ba008580428035e0aae00d7824f8035e094600d783898035e0ed200d783dc8035e0daa00d782598035e097e00d78092821e2010b08630042c1aa4010b08730042c15bc010b05730042c15dc010b057b0042c15fc010b06070042c1654010b088f0042c198c010b058d0042c04a4010b05890042c029c010b02a90042c09dc010b0085006bc241401af03d3006bc1a9401af03bb006bc1a9c01af005b033240356005600d5852d803560b1a00d582c7803560f3a00d580ae80356027e00d584c4803560b2a00d58447803560cc600d582c0803560afa00d582bc803560aea00d582b8803560b1200d5805380356015a00d5848980356015600d584c680356016600d5805880356092200d5824480356025200d582428035610c600d5808880356121a00d581d2803560ade00d582b9803560aee00d582bd803560afe00d5803580356075200d5806a8035e0aae00d7824f8035e094600d783898035e0ed200d783dc8035e0daa00d782598035e097e00d78092821e201ab0863006ac044401ab056f006ac15cc01ab0577006ac15ec01ab057f006ac181c01ab058b006ac163c01ab01eb006ac165401ab088f006ac198c01ab058d006ac04a401ab02a9006ac09dc01ab0085006ac241401ab039f006ac210401ab06a5006ac099c01ab038d006ac194401ab005b0332402160ade008582b9802160aee008582bd802160b02008582be802160af2008582ba802160b1a0085809480216090a00858153802160b1e008583f580216097e008582e08021610d200858276802160f4605a28035c181c00d7088f0035c163400d701290035c162400d700a70035c1ea400d70a170035c186400d706650035c044c12c1005d852d801760922005d82c8801760056005d82c6801760252005d82c480176014e005d82428017610c6005d82c7801760b16005d806a8017600ba006b8277801ae0d7a006b853c801ae00d6008583138021609c60085842e8021614820085835d80216039e008584d3802160cc6008582c0802160afa008582bc80216141a008584398021601f20085801a8021612260085829d802160aca0085804f8021602660085809180216024a008582ab802160b2a0085825b802161352008582bb802160af6008582bf802160c0e0085843c8021611f6008583d48167200d7005d0035c1af400d70a790035c035400d70a5b0035c124400d705910035c00ac00d7028b0035c163400d701290035c162400d700a70035c121400d700d70035c01ac010b01330042c04f4010b01450042c244c010b00cb0042c0f0c010b03cb0042c083c010b01a90042c12f4010b04830042c048c010b076f0042c1a4c010b07d90042c14ec010b076d0042c15a4010b02890042c0a5c010b076b0042c0ef4010b028f0042c128c010b03c10042c18e4010b05570042c087c010b04b70042c1404010b06170042c07c4010b01070042c1c0c010b017301d6401ae01aa006b802e801ae0d7a006b853c801ae01ae006b814f801ae103a006b82bd801ae0afe006b82c7801ae09de006b8015801ae14b6006b8245801ae0922006b8244801ae0b1a006b8094801ae0b12006b8053801ae090a006b8312801ae0b16006b84c4801ae0b2a006b821b801ae0796006b8447801ae0b26006b80d4801ae01f2006b801a801ae1226006b8331801ae138e006b829d801ae0aca006b804f801ae0b02006b8044801ae024a006b8042801ae053a006b84b7801ae0aae006b82be801ae00d600e7813b8039e096e00e782de8039e12da00e7843c8039e08da00e7825f8172a01af081d006bc15ec01af057f006bc181c01af0a5b006bc124401af0591006bc00ac01af058d006bc04a401af0589006bc029c01af09a7006bc032c01af0133006bc262401af00d70073c165401cf043d0073c126c01cf05930073c1ea401cf06190073c159401cf011303324017601aa005d80158017614b6005d82c6801760252005d82c480176014e005d815480176054e005d82c5801760206005d814f8017600ba00e782718039e0f4200e784fe8039e147a00e784d18039e01ce011f80918047e1312011f829d8047e0262011f807c8047e0702011f847e80d8a01cf002b0073c296c01cf058d0073c0e9401cf03d90073c152401cf06c9041f401760206005d814f8017601aa005d80158017614b6005d84c7801760b1a005d8094801760b12005d805380176090a005d802e8039e026200e780998039e027a00e784898039e023e00e78073805ee06fe017b81e5805ee01da017b8018805ee0f76017b847e805ee0e96017b825e805ee0906017b82ab805ee08c200e2808fc04c4023f002b008fc296c023f098f008fc1634023f0589008fc029c023f0485008fc10dc023f0395008fc12f4023f0483008fc03b4023f0031008fc1eec023f08fd008fc1d2c023f06af008fc118401c5) (ReplayFast.packedGroup 3 0xaf853c821ca010b0a5b0042c0174010b00f50042c03a4010b02910042c1244010b05910042c00ac010b058d0042c04a4010b05890042c029c010b02a90042c1214010b02a70042c28ec010b00850057c1b14015f05650057c048c015f05950057c223c015f06630057c1604015f057d0057c02bc01af0133006bc050c01af0913006bc150401af0763006bc033401af00d5006bc29e401af0a4701e5403560af200d582ba803560ae200d5843180356006e00d5848680356147a00a88057c296c015f04910057c00ac015f05890057c0174015f058d0057c029c015f00850057c1b14015f01230057c1654015f05930057c0494015f00f50057c1594015f02a70057c0aa4015f02910057c28ec015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d805380176090a005d81538017610c6005d82c78017600ba0085807a80216010a00af8354802be0f3a00af836a802be015600af8056802be027e00af80ae802be0f1600af84c6802be122600af8322802be0c7a00af8362802be0b2a00af825f802be096600af8092802be10f200af82bf802be0af600af82bb802be0ae600af82b7802be0222) (ReplayFast.packedGroup 0 0x5d80158017614b6005d8248801760b1a005d8094801760b12))))
def a4 : List (Nat × Nat) := [(46,0x7101e409104001fc0fa020), (53,0x1da8e806af0e205f82f808003f81f40e2060), (106,0x1d58cbc1c404e024410007f03e810003c01c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5b0035c0a2c00d7005d0035c266400d706cd0035c165400d701230035c160c00d7098f0035c163400d701290035c029c00d7006b0042c0ce4010b00850057c260c015f053b0057c211c015f00f9017e4021600ba008584c78021600d60085819c802160b12008580158021614b60085814580216133200858366802160b2a0085824180216097a008582c1802160b1a0085809480216090a008580a78021602c6008580b280216131a008583498021605ca0085847c80216101a008584c08021604b2063e8035c162400d7002b0035c296c00d7028b0035c017400d709990035c1b3400d705950035c048c00d706410035c160400d7057d0035c13fc00d7058d0035c04a400d700a70035c218c00d7058f0035c162c00d706350035c16f400d7098b0035c15cc00d709890035c14ec00d705690035c15bc00d701310035c0a3c00d700f90035c10b400d708730035c261400d701870035c07ac00d7019f0035c0de400d706e70035c23f400d7019301cd401760056005d852d801760922005d84c7801760b1a005d8094801760b12005d80538017610c6005d82c78017600ba006b8524801ae0ade006b82b9801ae0aee006b82bd801ae0afe006b8303801ae00d6008583ce8021601560085805680216027e008580ae80216131a00858489802161312008581738021605fe008582ca8021612b2008582c980216068e0085807a802160d8a0085836a80216024a097c8035c218c00d7098f0035c017400d70a490035c15bc00d705730035c15dc00d7057b0035c15fc00d706070035c00ac00d70a5b0035c124400d7058d0035c04a400d705890035c029c00d702a90035c121400d702a70035c163c00d7058b0035c01ac010b00e90042c03d4010b00850057c1b14015f05650057c048c015f01250057c0cec015f05950057c189c015f04e30057c13ac015f05930057c25f4015f01330057c050c015f09130057c1504015f07630057c0bfc015f00cd0057c0b9c015f019b0057c181412b50085852d8021600d60085807a8021601d2008584c78021600ba008584cf802160922008582c8802160056008582c680216090a00858153802160b1e008582c580216029e008580a88021602ca008584c6802160c8a008583d680216067600858186802160b2a00858173802160c4e008582718021609d600858447802160cc6008582c0802160afa008582bc802160aea008582b880216010a00af814f802be0c0a00af8069802be14b200af817f802be107e02d28042c163c010b002b0042c263c010b005d0042c296c010b006b0042c03a4010b058d0042c0594010b07ad0042c0cec010b04eb0042c162c010b04e30042c189c010b014f0042c2634010b02e70042c1654010b02a70042c1214010b06450042c12fc010b00f50042c0584010b05410042c1d8c010b00c50042c18f4010b02910042c0aa4010b07270042c0d34010b095b0042c07bc010b0a450042c216c010b095f0042c0484010b0a6b017f401ae131e006b8015801ae00ba006b8500801ae14b6006b8248801ae0b22006b82c6801ae0b12006b8053801ae0b1e006b82c5801ae00d6008580998021602ca0085848980216010a00af80578035e01ae00e381788038e05ee00e384d38038e0c4e00e382718038e04b2053e8042c296c010b058d0042c1624010b00a70042c01ac010b01650042c04cc010b09130042c04f4010b01310042c0174010b002b0042c263c010b01290042c1214010b00850071c03b401c700310071c1eec01c708fd0071c1d2c01c705570071c11cc01c7047b0071c118401c700e50071c0a7c01c700e30073c0cec01cf03470073c211c05fd00e5803580396026200e5852d803960b1a00e580428039611fa00e582c480396014e00e580b280396026600e584898039610c600e584c78039600ba00e58524803960ade00e582b9803960aee00e582bd803960afe00e5830380396005600e5850080396092200e582c880396091600e58244803960b1600e584d380396020200e582c1803960cc600e582da803960c4e00e58271803960b0200e582be803960af200e582ba803960ae200e585038039613fe00e584b48231a00d708630035c263c00d7005d0035c292400d7056f0035c15cc00d705770035c15ec00d7057f0035c181c00d708fb0035c00ac00d70a5b0035c124400d702a90035c0a9c00d700e50035c262400d7033b0035c0d1c00d705950035c1ad400d705930035c09f400d7006b0073c167401cf08450073c074401cf032b0073c2544064500e584c780396005600e5802e80396140200e5852d80396092200e582c8803960b1a00e58094803960b1200e5805380396090a00e58153803960c4a00e582c7803960b1600e580a78039602a200e580ac8039602b600e580af8039602c600e584c680396010a00e5827780396015e00e5806b80396111e00e584ae80396134e00e582ca80396097a00e5824180396024600e582b1803960d2600e583ec803960d2e00e5843480396093600e5824f80396093a00e5847c803960aae00e5825a803960c2e00e5825680396095600e5825780396011a00e580728039e05e200e7817b8039e0c4e00e782718039e03560604806bc218c01af0a49006bc15bc01af0573006bc15dc01af057b006bc15fc01af0607006bc122401af058b006bc198c01af00cb006bc16d401af0581006bc138c01af057d006bc15e401af0575006bc15c401af0a07006bc20fc01af097904ff402be0b1e00af8277802be10c600af8524802be0ade00af82b9802be0aee00af82bd802be0afe00af8303802be0b1600af80f5802be12b200af8199802be0b6a00af8271802be033600af83028269a010b005d0042c296c010b04910042c1644010b002b0042c263c010b058d0042c04a4010b04850042c218c010b058f0042c0b84010b02dd0042c2784010b06b50042c189c010b05710042c15d4010b05790042c15f4010b05810042c198c010b09a70042c0964010b08470042c2114010b01d10042c1df40339) (ReplayFast.packedGroup 3 0x5170035c13ec00d705190035c14ac00d708390035c01ac010b079d0042c02ac010b00ad0042c02c4010b00b30042c04fc010b015d0042c2634010b09130042c2624010b03ab0042c0f7c010b05950042c0d3c010b04ef0042c07ac010b01990042c064c010b07fb0042c110c010b01e70042c18b4010b02770042c1b9c010b06e90042c155c010b028f0042c099c010b049f0042c1b54010b06510042c1c4c010b07690042c12cc010b04bf0042c1664010b05ab02d4401ae00ba006b8015801ae14b6006b8145801ae0b1a006b82c4801ae014e006b8242801ae054e006b84cc801ae0d9a006b82ca801ae097a006b8091801ae00d600858410802160c8a008580b281b1200d705890035c00ac00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d8312801760b1e005d82e6801760ece005d8138801760892005d8031801760536005d8321801760806005d80108017609da005d84f2801760f4e005d84e9802320057098f0015c1634005701290015c1624005700a70015c0aa4005704850015c19ec0057058f0015c162c00570a5b0015c0a2c0057002b002ec017400d705150035c13d400d7) (ReplayFast.packedGroup 0 0x17604c2005d82c4801760902005d80b28017602b2005d82c680176090a))))
def a5 : List (Nat × Nat) := [(21,0x1c404001fc0fa020), (46,0x18d0aa81c40bf83c018009103e81e80ec074038017008003e00c805001a00a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f0042c16dc010b056b0042c167c010b045b0042c1624010b04810042c2074010b057b0042c15fc010b06070042c16d4010b01590042c0534010b014f0042c1634010b01290042c029c010b04850042c1894010b077f0042c1cfc010b00850057c0a84015f04bf0057c1304015f08a70057c008c015f07450057c26ec015f08cd00464021604c2008581a88021607c60085843180216128a008582c0802160afa008582de802160ae6008582b7802160b6e008582b5802160b3e008580b2802160b1a00858242802160c4a008582c7802160ece008582e6802160536008582248021600c6008583218021608020085812e8021603a6065c8014c01740053058b0014c13a40053002b0014c0aac0053016d0014c2184005301650014c05340053066f0014c05ac0053058d0014c04a4005302a90014c1214005302a70014c16240053019f0014c2844005308d50014c0a34005300290042c00dc010b0a5d0042c0e3c010b057d0042c1204010b05810042c02b4010b08750042c008c010b07830042c0214015f047b03b3402b6041e00ad8337802b6055600ad82c7802b6050a00ad822f802b60cee00ad84fa802b6032e0a828042c0a6c010b002b0042c05b4010b00370042c15f4010b05810042c198c010b05890042c1204010b03990042c1644010b08630042c0444010b082d0042c0564010b014d0042c19bc010b058d0042c029c010b058f0042c1e0c010b045f0042c20ec010b08750042c26bc010b091f0042c0e44010b00090042c043c010b08eb0042c1834123100298015800a60cde0029802e800a6142200298146800a6041e002980cf800a610c6002982c7800a60b1600298484800a603d600298274800a60556002980b6800a610c2002980b2800a602ae002980a6800a6029e002982c6800a60252002982c4800a6014e00298242800a6010a00298014802b6054600ad8045802b6011200ad8092802b6028e00ad8470802b60cee00ad8541802b60df200ad80cb802b6051200ad8373802b6100600ad8131802b6030a00ad8055802b606d600ad83b3802b60e9e00ad823d802b6013207408042c00ac010b066f0042c2844010b028d0042c083c010b019f0042c218c010b058f0042c162c010b09090042c13a4010b016d0042c0aac010b08610042c2074010b057b0042c15fc010b04410042c0534010b014f0042c1634010b04850042c0a9c010b05890042c198c010b05810042c15f4010b05bd0042c15cc010b056f0042c245c010b045b0042c2724010b07410042c008c010b026b0042c201c13e900298015800a60cde0029802e800a6142200298146800a60b1600298274800a6033e0029846a800a6041e002982c7800a603d600298155800a602da00298430800a602b2002980a6800a6029e002982c6800a60b1200298053800a6090a00298431800a60c4a00298363800a60052008582408021608b6008583a0802160efe0085839f8021604d6008584fa80216050a0085829680216042600858470802160a0e00858282802160de2008580ef80216111a0085811880216046e00858374802160532008580c2802160cea0085812d80216010a00ad825c802b6097e00ad8323802b610fa00ad8046802b60f0600ad8306802b6008a03ea8042c096c010b02610042c1624010b04810042c0594010b014d0042c00ac010b016d0042c1634010b01290042c1214010b067b0042c1894010b058f0042c1d9c010b05cd0042c09c4010b00630042c1384010b07250042c13b4010b025f0042c1014010b064703a2400a6005600298337800a600ba00298508800a6051a00298431800a60b1e002982c5800a61212002980b6800a6055600298430800a6105a002982ba800a602ca002980ac800a6029e002982c6800a60252002982c4800a6014e00298242800a60c4a0029848b800a6115e002982b7800a60ae6002982de800a60afa002982c0800a6010a002983b3800a608ea0029823d800a60982002983bf800a60e7e0029843a800a6107600298130800a6135e00298413800a60d0200298009800a60b8200298321800a6118a0029845e800a6005200ad84e880232010b08630042c163c010b058b0042c2424010b09170042c083c010b08610042c20b4010b05750042c1624010b029b0042c02ac010b00850056c11fc015b05bf0056c075c015b0237037b4021610c200858431802160b1e008582c58021612120085848b802160ade008582b9802160b7a008582be8021603d6008580ac80216145a00858042802b604ce00ad808c802b6108208288055c0ddc015705910055c218c015709170055c20b4015705750055c1acc015708eb0055c170401570a2901b74021610c200858431802160b1e008582c58021612120085848b802160ade008582b9802160b7a008582be8021609d2008580cf8021611aa008581b680216041e008580f580216105a008582ba8021602b2008582c480216145a0085813380216010e008584208021610520085805f802160fa60085814b80216020a0085837b8021603ae05be802ec162c00bb04e9002ec00ac00bb016d002ec0aac00bb0861002ec207400bb057b002ec053400bb014f002ec19bc00bb016b002ec05a400bb058d002ec121400bb0863002ec163c00bb0589002ec0e5c00bb0431002ec25ec00bb0921002ec242400bb019f002ec1ac400bb0375002ec120400bb045b002ec01ac00bb0741002ec0174010b026b0042c0a8c010b008b0042c2384010b07830042c27d4010b020b020e401ae08b6006b8240801ae0cc6006b82bf801ae051a006b8078801ae01e6006b8404801ae0b46006b8324801ae040a006b814481c1200bb002b002ec05b400bb02ab002ec218400bb0663002ec160400bb057d002ec16f400bb045b002ec162400bb0481002ec207400bb057b002ec15fc00bb0159002ec053c00bb0169002ec163400bb0129002ec029c00bb0485002ec189400bb073f002ec1dfc00bb005d0035c130400d708090035c24a400d700230035c26ec0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x57f002ec054400bb014f002ec05a400bb058d002ec0e5c00bb03c5002ec25ec00bb07e7002ec266c00bb06b10404400a60056002980b6800a6055600298430800a6103a002982bd800a60afe002980a6800a602d6002982c6800a60b1200298053800a6055200298242800a6054e0029802e800a60052008584a2802160866008581ca8021614c2008582c0802160b22008582408021608b6008582be802160b0e008582de802160ae600858042802be025a00af8078802be114e00af8093802be004600af83c1802be13ae00af811a8165a010b002b0042c0aac010b016d0042c2184010b016b0042c0d44010b066f0042c0f8c010b08630042c2514010b05810042c15f4010b05bd0042c15cc010b) (ReplayFast.packedGroup 2 0x15f08630057c1634015f08730057c245c015f002d0057c150c015f01ad0057c0864015f028f037c40216041e008582c58021609d2008584308021605520085814380216137e008580d6802160432008584da802160d1a0085837c802160e0a0085829681e5200bb002b002ec05b400bb081d002ec15ec00bb))))
def a6 : List (Nat × Nat) := [(20,0x7102fe0f9079027c13809103f81f40b4020), (46,0x7102fe0f2078030013c09c03f81f40b4020), (53,0x1c08d0e118080038414009804881f40ba05a01b808003a019), (66,0xe204782000f907903c41c209e04e025012207f02b8100040018), (85,0xe061c407c83c81e20c004c024812207d0368198080018), (86,0xe204601f20f2078838413e0910408154040019), (87,0x174038811e08003e41c20d004f024812203e0100074030016)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5570071c17bc01c7005f0071c170c01c708d701b44035e0b1200d780928035e052a00d780ac8035e02a200d782c68035e0da200d785168035e003a00d7823f8286a019b01510066c1634019b05890066c029c019b02a90066c163c019b01270066c009c019b06910066c09ac137900b18431802c6121e00b1848b802c60ade00b182b9802c60b7a00b182be802c6035200b184fc802c614f200b182c7802c609de00b182c5802c609d200b182c6802c6090a00b18153802c608f600b18132802c60ece00b184e5802c6109200b1814d802c611e600b18413802c60ab200b18384802c6021e00b18128802c606d200b18429802c602f200b180e9802c609ba06e0802ec00ac00bb066f002ec00a400bb0a79002ec163c00bb04ef002ec05b400bb02ab002ec218400bb081d002ec15ec00bb057f002ec054400bb016b002ec05a400bb058d002ec162400bb00a7002ec218c00bb03c5002ec10c400bb097b002ec248400bb090f002ec06a400bb06b1002ec0dd400bb00b1002ec099400bb045f002ec0174019b092b0066c0a34019b07870066c09ac0e6900b182c4802c610c200b1853c802c6078a00b18431802c6121e00b181ba802c6003e00b18240802c612f600b18358802c6035200b18490802c60b1600b18274802c6103a00b182bd802c60afe00b180a8802c6029a00b182c6802c60fe200b183c1802c60e8a00b18144802c6083a00b1812f802c6041600b18485802c60df200b18382802c6051e00b18288802c6043e00b18110802c60f0e00b18368802c60b4e00b18280802c6006600b18226802c60b4a00b18286802c60c7600b1824b802c609e2071a802ec00ac00bb016d002ec0aac00bb0861002ec198c00bb0581002ec15f400bb05bd002ec162400bb001f002ec120400bb016b002ec05a400bb0431002ec06a400bb0353002ec10e400bb058f002ec13bc00bb081d002ec15ec00bb057f002ec059400bb0159002ec055c00bb0151002ec163400bb0129002ec029c00bb0485002ec189400bb047b002ec099400bb045f002ec117400bb0767002ec272c00bb092b002ec202400bb09e9002ec0a6c00bb0425002ec1e1c00bb0127002ec043400bb010f002ec042c00bb0033002ec023400bb069b048a400a60056002980b6800a6055600298430800a6103a002982bd800a60afe002980a8800a6029e002980b5800a60b1a002980148017600ba00b181ca802c6078600b183f3802c6133608a6802ec00ac00bb02ab002ec05b400bb0861002ec00a400bb005d0058c162c016304e90058c20b4016305750058c15c4016301590058c05440163014d0058c19bc0163058d0058c1624016300a70058c0a9c016308630058c18940163020f0058c02c4019b00370066c2434019b01110066c22b4019b057d0066c1604019b00cd006bc120401af001f006bc034c01af07f1006bc1e0c01af0289006bc0e3c01af0235006bc1e2401af0715006bc075c01af01c7006bc0a8c01af09d100464034e0b1200d3800f8034e090200d380ac8034e02a200d382c68034e014e00d383128034e08be00d3822e8034e10ea00d380938034e0d2200d3807e8034e011a00d380198034e0da200d382278190a019b08610066c00dc019b057d0066c1604019b058b0066c13a4019b082d0066c15d4019b05710066c218c019b09f10066c0214019b028504f7402c6005600b18155802c602da00b18430802c6005200b1802e802c60b1600b18274802c602b600b180a8802c60cde00b180588033601e200cd807980336016600cd843a80336138200848059c20740167057b0059c1634016705890059c029c016708630059c1604016705a30059c15f4016709fb0059c28a4016705bd0059c2694016705730059c15bc10e5008584308021605520085843a802161076008584df80216010a00b3826f826d20163002b0058c0aac0163016d0058c2184016300290058c01740163058b0058c13a4016301650058c053c0163066f0058c1634016301290058c1214016308630058c18940163058f0058c1624016300b10059c1204016709c10059c116c016707bd0059c1dfc0167073f0059c22ac016708730059c09840167056f0059c15cc016705bd0059c15f4016705810059c21d4016704c10059c1d9c016705cd0059c0a6c016704490059c018c016706430059c0ec40167025d0059c074c0cb900b18015802c6055600b180b6802c610c200b18014802c600ba00b182c5802c609d200b180a7802c6055200b182c6802c6016200b3823d802ce054200b383de802ce06c200b3810c802ce136a00b381288214a0163002b0058c0aac0163016d0058c053c016300290058c21840163005d0058c02cc0163020f0058c0594016301510058c19bc0163058d0058c04a4016305890058c029c016304850058c162c016307670058c02c4019b04bb0066c022c019b01490066c0494019b05910066c02bc019b08570066c15bc019b05730066c0314019b05bd0066c198c019b058102be403160d6600c5847580316076200c5851480efa016708610059c1634016705890059c11cc0167047f0059c1ef4016703ad0059c0d84016702370059c06b4119d00b1814d802c610c200b180a8802c6029e00b18431802c60c4a00b182c7802c60b1a00b182c5802c6016600b18133802c6016200c583de803160e7e00c582e68031606c200c581308031600c600c580d680316043200c584d980316076200c580e9819720163058b0058c13a4016308610058c218c016302650058c02c4018b05810062c15f4018b05bd0062c15cc018b056f0062c245c018b01ad0062c08640d1900b38107802ce0b1600b38274802ce10c200b38416802ce0aea00b380ac802ce02a200b380a7802ce0b1a00b382c4802ce014e00b38312802ce011a00b38057802ce0ade00b382b9802ce0b7a00b382be802ce0b0200b38058802ce0f7a00b3839f802ce0b9a00b381b0802ce04c200b380d6802ce119e00b384f3802ce046e09d08058c0994016304630058c021410e9) (ReplayFast.packedGroup 3 0x28d0041c209c010706cf0041c0844145d003b8015800ee02da003b8155800ee10c2003b8431800ee0cde003b8487800ee122e003b82b7800ee0ae6003b82de800ee0afa003b82c0800ee0cc6003b8457800ee02d6003b853c800ee04da003b84f6800ee0352003b84fc800ee051e003b80b2800ee02ae003b82c6800ee0252003b82c4800ee014e003b8154800ee090a003b8312800ee0b1e003b82c5800ee0162003b83b3800ee0156003b814a800ee0232003b806b800ee0106003b8043800ee004a003b82e6800ee01c6003b804c800ee0066003b801d803960c8600e583a78039608d60a1a8071c218c01c709170071c15bc01c7082d0071c056c01c701510071c163401c705890071c029c01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29001dc00ac0077066f001dc0174007701a9001dc27e40077028f001dc218c0077090f001dc29e40077026d001dc0aac0077016d001dc21840077016b001dc0a9c0077058f001dc27b400770917001dc15bc00770573001dc16f40077057d001dc1604007700cd001dc21d400770285001dc130400770683001dc0dc40077003b0041c03bc0107) (ReplayFast.packedGroup 0 0x77))))
def a7 : List (Nat × Nat) := [(20,0x38817f07c83c813809103f81f40b4020), (29,0x7102fe0f9079038412207f03e8168040018), (46,0x38817f07c83c81e009103f81f40b4020), (66,0x6b10e204782000f907903c41c209e04e02440fe05a02a0100040018), (88,0x1c40be03f81f20f2078838418009d04902440fa07a02e0100030015), (89,0x35807102740f907903c41c20c004f024812207f03e813008001d), (98,0x1d58e061c407c83c81e20c004f024812207d036819808001e), (105,0x1ac4aa81c40bf82780fe05a010007c032015)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b821e800ee07ca003b8447800ee0cc6003b82c0800ee0afa003b82de800ee0ae6003b82b7800ee0b6e003b82b5800ee0b3e003b801d80176073a005d853c801760352005d81e58017600ba0061824080186003e006180308020e09820083822f8020e1016008382e68020e0e8a008381448020e092a008381388020e088a008383678020e0ece008384f48020e04420083814d8020e082a008383d78033200c305890030c00ac00c3016d0030c0aac00c308610030c059c00c300290030c19bc00c3003b0030c0e7400c30a790030c0f2c00c301510030c05ac00c304370030c017400c3001f0030c120400c301a90030c0d5400c303e50030c218c00c305950030c223c00c306630030c160400c3057d0030c16f400c305730030c15bc00c305b70030c15ac00c3059f0030c05a400c3043d0030c207400c3057b0030c15fc00c301590030c055400c3058d0030c029c00c304850030c163c00c3092b0030c202400c308050030c1e1c00c301270030c28fc00c300d70030c28bc00c300990030c09e400c3046f0030c109c00c300cd0030c00540eb5005d81e580176073a005d82ca80176111e005d8331801760b02005d82be801760b7a005d82b9801760ade005d840e801760af6005d82bf801760b16005d836b8017606f6005d84f180176050a0978801dc00ac00770167001dc00a400770595001dc223c0077016d001dc0aac00770861001dc20740077057b001dc15fc00770151001dc053c0077058d001dc00ec00bb03cb002ec1f9c00bb099b0404400ee0056003b80b6800ee02ce003b8155800ee10c2003b8014800ee06aa003b8337800ee07ca003b8431800ee0b2a003b8447800ee0cc6003b82c0800ee0afa003b82de800ee0ae6003b82b7800ee0b6e003b82b5800ee0b3e003b80b4800ee087a003b80b5800ee086e003b8107800ee103a003b82bd800ee0afe003b8220800ee02b2003b80a6800ee029e003b82c6800ee0b12003b8053800ee090a003b8312800ee033e003b84bb800ee04d2003b8240800ee08b6003b8035800ee0e82003b83bf800ee0e7e003b8135800ee13ea003b8142800ee100e003b8494800ee024e003b8011800ee1376008c8014c00ac0053016d0014c0aac005308610014c20740053057b0014c15fc005301590014c055c005301510014c19bc0053016b0014c1634005304850014c218c005306250014c163c0053058b0014c162400530029001dc29e40077005d001dc00ec00c309450030c0d4400c303e30030c0f0c00c305810030c15f400c305bd0030c15cc00c3056f0030c16dc00c3056b0030c167c00c300610041c12040107001f0041c020c01c709e90071c104401c701e90071c235c01c709650071c100401c703f10071c11a401c700d70071c229c01c704c10071c117c0b9900d780ac8035e02a200d782c68035e0b1200d780538035e0c4a00d780938035e0d2200d7807e8035e011a00d780198035e0da200d782278190a010705890041c007c010704810041c162c010704e90041c0534010706250041c1174010707f10041c1e0c010707450041c0a24010705970041c1114010702350041c1734010702a10378401860056006180b6801860556006184308018602d60061801d80186128a006182c0801860afa006182de801860ae6006183378018600520061853c8018607860061802e801860b1e0061827780186103a006182bd801860afe006180b28018602a2006182c6801860252006182c480186014e0061824280186054e0061853b801861456006181b980186021e006180d180186099a006180308020e0ece008381468020e01de0083839a8020e114e0083813581a4200c3002b0030c05ac00c3016d0030c0aac00c308610030c0f0c00c3058f0030c13bc00c3081d0030c15ec00c3057f0030c055400c301510030c163400c305890030c029c00c304850030c11e400c304c10030c229c00c306910030c09ac00c300990030c184c00c3026103ad400ee00ba003b8015800ee0cde003b8014800ee14f2003b82c5800ee09d2003b8155800ee02da003b8430800ee029a003b82c7800ee0b12003b80d4800ee0076006182408018600c2008381468020e0d9e008381448020e0ab20083810b8020e10920083826d8020e04ca008383f88020e0e92008381de8020e04be008380048020e075a008380eb8020e046e07208030c162400c3003b0030c120400c300290030c00ac00c3066f0030c017400c301a90030c27e400c3028f0030c29e400c3058f0030c13bc00c3058b0030c13a400c302ab0030c05b400c308610030c059400c301510030c053400c3058d0030c04a400c300a70030c0aa400c304850030c0a9c00c308630030c189400c300610041c007c010707870041c1b44010709cd0041c09ac0107021b0041c087c010702210041c08a4010705010041c1a0c010702510041c1c54010708530041c08d4010704df0041c0a840107072d0041c1d9c010701790041c05dc010700cd0041c020c01af045f006bc1d1401af0783006bc173401af0445006bc249401af05eb020c40336103a00cd82bd803360b0200cd82d1803360afa00cd8087803360b7a00cd82b98209200c305890030c00ec00c304810030c00a400c3002b0030c19bc00c3005d0030c06a400c309f90030c083c00c30a790030c163c00c304ef0030c05b400c302ab0030c218400c3082d0030c059400c301570030c053400c3058d0030c04a400c300a70030c0aa400c304850030c0a9c00c308630030c189400c303c70030c21cc00c305910030c15bc00c305730030c16f400c3057d0030c160400c306630030c020c00c302850030c130400c3045f0030c1a0c00c307670030c173400c303c10030c031400c309f70030c046400c305c30030c012400c300cd0030c234400c3074f0030c09f400c30061006bc098c01af06fd006bc05e4076100cd813b8033600be00cd81d88033602f208e68041c06a401070a790041c163c0107083b0041c26e401070a2f0041c23cc1361) (ReplayFast.packedGroup 3 0x5d8078801760b9a005d83b3801760efe005d839f801760892005d8254801760c86005d81308017600c6005d850f801760042005d818e8017611d6005d8462801760c1a0324801dc162400770481001dc218c0077098f001dc00ac0077016d001dc00a4007709a1001dc15f400770581001dc05a400770335001dc05ac00770333001dc05640077014d001dc053c0077058d001dc029c00770625001dc21d400770127001dc008c007709db0046400a602ca002980ac800a602ae002980a8800a6029a00298015800a602ce00298337800a602d6002980b6800a602d200298155800a60b1a00298094800a6090a00298431800a60c4a002982c4800a610c200298014800ee086e003b82ca800ee06aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b815c800ee0cde003b8182800ee10c6003b8416800ee0aea003b82b8800ee0b72003b82b6800ee0b42003b84d0800ee0afa003b82c0800ee0cc6003b819b800ee0b22003b80b4800ee066a003b80b2800ee02b2003b80a6800ee029e003b82c6800ee0252003b82c4800ee014e003b8242800ee0c4a003b8240800ee08b6003b801d801760982) (ReplayFast.packedGroup 0 0x3b84c7800ee0056003b80b6800ee0052))))
def a8 : List (Nat × Nat) := [(20,0xe205fc1e409103f81f40b4020), (29,0x7102fe0f907903000fe07d02d008003a019), (102,0x1ac01980c005601f40da040), (107,0x155038817f04f01fc0ae038010007c02c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8146800ee06da003b801d8030e050a00c382608030e08c600c3833b8030e150600c3837c8030e0d0e00c380cb8030e051200c381b78030e0a6e00c383738030e018600d3805a8034e031e00d3833a8034e06d200d383e68034e0cb600d3826a8034e09da00d380e98034e0ece00d3814d81b820077002b001dc05b4007702ab001dc218400770863001dc163c0077058b001dc19bc00770909001dc245c0077056f001dc15cc007705bd001dc15f400770581001dc05a400770375001dc28440077028d001dc067c007704e9001dc23540077020f001dc0a9c007702a9001dc05ac00770a5d001dc00a400770589001dc21d40077083b001dc26bc0077036f001dc030c00770369001dc22f40077003b0069c11fc06cd00c382c58030e0b1e00c380f58030e005600c380b68030e055600c384308030e105a00c382c68030e025200c382428030e010600c3813b8030e00a600c382e18030e030a00c380e38030e12ca00c383808030e0dfa00c383868030e098a00c380d8819ca010700170041c043c010700830061c1d9c0187047b0061c11e40187073f0061c019c0eb50083800b8020e021e008380988020e026e008383408020e08ee075a801dc162400770127001dc00ac0077066f001dc05b400770169001dc0aac00770861001dc218c0077058f001dc162c00770909001dc0dd400770a11001dc0a340077019f001dc13a4007708d5001dc083c00770657001dc245c007702a7001dc0aa40077016b001dc2974007701eb001dc20b40077058d001dc04a4007700a7001dc22f40077005d001dc228c0077003b0041c099c010704990041c21040107053d0041c047406e1003b82c4800ee0056003b80b6800ee0556003b8430800ee105a003b8431800ee122e003b8337800ee02d2003b81ba800ee00ba003b84e8800ee03a6003b82c7800ee09da003b8093800ee06da003b82c5800ee09d2003b82c6800ee014e003b8242800ee0cf6003b8312800ee0076008380468020e08f6008381508020e01220083839f8020e04c20083837d8020e0c5e008382638020e09aa04e0802ec09e400bb0863002ec163c00bb027b002ec232c00bb067f051c400ee06ce003b82c4800ee024e003b8431800ee122e003b82b7800ee0ae6003b82de800ee0afa003b82c0800ee0cc6003b832b800ee105a003b82c6800ee0252003b8053800ee090a003b8312800ee1146003b84e8800ee011a003b809d800ee0ece003b8055800ee0186003b808d800ee020a07d68014c00ac005301670014c05ac0053016d0014c05a4005302ab0014c263c0053058d0014c1624005300a70014c12140053058f0014c162c0053015b0014c00a40077003b002ec0d3400bb0347002ec0cec00bb0847002ec211400bb06b5002ec189c00bb04e3002ec14fc00bb02ff002ec0cac00bb01d1002ec0b9c00bb05e10191400ee10c6003b84c7800ee0052003b8524800ee0ade003b82b9800ee0aee003b82bd800ee0afe003b8303800ee02b2003b80aa800ee0056003b8337800ee02d6003b80b6800ee02d2003b8155800ee0b1a003b8242800ee0b1e003b82c5800ee09d2003b801d8017609de005d802e8020e0c4e0083835c8020e107a008380f78020e03da008384268020e0b6a008381a08020e0686008380ea8020e03a2008380e28020e0336008381678020e0b220083818a8020e063e008381938020e05ee008382348020e0c1e008380298020e0d66075c802ec162c00bb04e9002ec056400bb014d002ec163400bb0589002ec029c00bb0863002ec189400bb02b9002ec268400bb0305002ec20b400bb0333002ec0cd400bb057d002ec15d400bb0959002ec243c00bb0581002ec15c400bb02f1002ec0b2c00bb05b9002ec007c00bb0481002ec15b400bb05a1002ec034c00bb07f1002ec1e0c00bb0745002ec0a2400bb032d002ec097c00bb0235002ec1bc400bb0715002ec137400bb02a1002ec0a8c00bb01dd002ec1c8c00bb05cd002ec28840625003b82c5800ee09d2003b8014800ee02b6003b80ac800ee02ae003b80a8800ee029e003b8015800ee02ce003b8337800ee02d6003b80b6800ee02d2003b8155800ee131e003b82c7800ee0b1a003b82c4800ee0076005d83138017609d6005d841e8017603de005d802e8020e010600e384258038e00c200e382408038e01c600e58422803960cda00e580ea8039601ca00e7800f8039e13be00e78073803a60fce09ce8073c162401cf001f0073c120401cf02b10073c20dc01cf02db0073c0b5c01cf05a10073c27a401cf0041030d403960b1200e582408039602aa00e582c680396090a00e58431803960c4a00e5816a8039605de00e5817680396140a00e5822d8039600a600e582e6803960256075c8071c218c01c7098f0071c00a401c70a490071c15bc01c705730071c15dc01c7057b0071c15fc01c701510071c053c01c7002b0071c05a401c7058d0071c0b8c01c70a510071c0be401c706b10071c1f9c01c7099b04044020e10c6008384c78020e1492008382b78020e0ae6008382bb8020e0af6008382bf8020e0056008380b58020e0b1a0083817b8020e05c2008383f38020e133608a68030c162c00c304e90030c163400c305890030c029c00c304850030c218c00c3084b0030c0b4400c302c30030c0b0400c309ff0030c211400c3066d0030c15c400c3082f0030c17841065005d82c78017609d6005d82c58017609d2005d8313801760556005d80f68017603de005d841e8017602aa005d82c680176090a005d8312801760b12005d80d0801760f32005d81a08017605c2005d8167801760cda005d84088017603aa005d82408017608b6005d818f80176064e005d818a8017600a6005d8234801760eba005d80958173200770029001dc05440077014f001dc00ac0077016b001dc05b40077098f001dc218c0077058d001dc26840077082d001dc0ccc007702dd001dc15f400770575001dc160400770571001dc00ec00bb09ff002ec26ac00bb09ad002ec1f9c10e9) (ReplayFast.packedGroup 3 0x45b0071c120401c7058d0071c04a401c700a70071c121401c706250071c1fe401c7073f0071c098401c700130071c1e9c01c706430071c0a6c01c700470071c1d9c01c7013b00464034e0b1200d380118034e024e00d3822d8034e090200d382c68034e014e00d383128034e07e600d384e98034e011a00d384a68034e012200d380028034e000200d383fc8190a0187019f0061c0814018706870061c22840ced003b8431800ee0b1e003b82c5800ee0056003b8337800ee1212003b80cf800ee03d6003b8274800ee0556003b80b6800ee10c2003b80b5800ee02d2003b82c6800ee0252003b8154800ee090a003b8153800ee14ba003b848b800ee06ea003b82b7800ee1422003b8107800ee11aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe380798038e08b600e382408038e005600e380b68038e055600e384308038e103a00e382bd8038e0afe00e383038038e0b0a00e382c68038e025200e380538038e090a00e383128038e01c600e5804880396026200e58496803960c1a00e583b380396036e00e58085816b201c705890071c008c01c701270071c163c01c704ed0071c03cc01c7) (ReplayFast.packedGroup 0 0x38e039600e382c48038e004600e382c78038e09da))))
def a9 : List (Nat × Nat) := [(20,0x7102fe0f203f81f40b4020), (29,0xe203e41e40e104f827012207f03e8168040018), (46,0xc6c5d10e203e41e40f105782b4124091), (48,0x71027410007c838418209e04e02400fe07d0380100030010), (65,0x13807d03d017009a03c01680a804001d), (97,0x10007c83c81c20cd04f8248122060), (105,0x31a15503880f006002b815007f038015c09a04001e008003a019), (113,0x3a015503880e605682a412207f03e81d00ae04d017808003a019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6250073c105c01cf05a30073c238c01cf040d0073c21d401cf02850073c130401cf00ad0073c038401cf06770073c172401cf07c70073c00e401cf00790073c270c01cf044b0073c1d0401cf077f0073c108401cf06430073c026401cf011d0073c006c01cf004703a74038e08b600e380158038e0cde00e385088038e051a00e380cf8038e0b1600e382748038e11aa00e381078038e055600e380b58038e018600e382c48038e090200e384318038e0b1e00e384848038e0b1a00e382428038e004600e380718039e030a00e780e38039e0dfa00e783808039e04c200e7812f8039e0e7e00e7801c81d1201c705890071c008c01c701270071c116c01c7020f0071c120401c7058b0071c13a401c7002b0071c0aac01c7016d0071c218401c7066f0071c163401c701290071c029c01c704850071c218c01c700e30073c039c01d300e9007ac040401eb0039007ac03d4020706490081c075c020702370081c0a240f11010182c680406090a010182c480406014e0101809480406001a0101801180406024e010182478040608b601018240804060056010180b680406105a010182ba804060cde01018431804060c4a01018340804060e7e010181f0804060b82010181fd804060026010182db804060f06010182b580406011e010182cf80406011a010180238190a01d3045b0074c102c01d303f90074c1e0c01d3003903404039e0b1200e780118039e024e00e7822d8039e0b1a00e780538039e10c600e780e98039e117a00e78073803a6001a00e9807a803a60e7e00e98130803a601d20101837d80406126a0101812f804060082094c807ac162401eb0481007ac189401eb0039007ac024401eb0783007ac023401eb004101f6403a608b600e982c4803a604c200e98009803a60df600e98321803a604be00e980238253201cf05890073c008c01cf045b0073c120401cf08630073c163401cf040b0073c24cc01cf03e90073c1e0c01cf00090073c00e401cf094d0073c1fe401cf073f0073c010c01cf001303214038e0b1200e380118038e024e00e3822d8038e090200e382c58038e09d200e380158038e02da00e3840e8038e0cde00e382c68038e014e00e382428038e054e00e384318038e0c4a00e384138038e11c600e382068038e0afa00e384e48038e0b7a00e3801c8038e011e00e382b98038e0e7e00e383bf8038e011a00e380238038e008200e383218038e002208e88069c00ac01a702ab0069c05ac01a7066f0069c030c01a705890069c00ec01a704810069c218c01a7058f0069c162c01a709090069c05b401a708610069c207401a7057b0069c15fc01a706070069c00a401a701690069c163401a701290069c029c01a704850069c189401a703970069c25ec01a7045b0069c1ac401a706630069c109401a700f30069c034c01c704030071c033401c700830071c1a0401c700570071c00e401c700910071c04c401c707670071c12fc01c704c10071c199401c708090071c049401c700230071c200401c70615029e4034e005600d380b68034e02d200d381558034e10c200d380b58034e0cde00d380618034e084a00d384bd8034e0d6200d384318034e0b1e00d382c58034e121200d380cf8034e03d600d3840e8034e0af600d382bf8034e088200d380148034e0b1200d380698038e101200e384038038e098200e3833b8038e01c600e780c28039e037a00e780da8039e0dd600e780ed81c3201c7002b0071c05b401c701690071c0aac01c708610071c05ac01c7066f0071c030c01c704250071c03cc01c708630071c248401c7019f0071c162c01c7058f0071c07ac01c7058d0071c04a401c705890071c029c01c704850071c104c01c7000d0071c038c01cf02670073c008401cf06eb0073c18ec0ce900e380158038e055600e380b68038e10c200e380b48038e082600e382c78038e09da00e380b58038e0cde00e380618038e084a00e380798038e12f600e383588038e0cc600e382c08038e0afa00e382de8038e0ae600e3822d8038e10c600e384908038e0b1200e382408038e0b1600e382748038e103a00e382bd8038e0afe00e383038038e0b0a00e382c68038e025200e380538038e090a00e383128038e01c600e7813a8039e039600e784988039e01ca00e780488039e026200e784968039e0c1a00e783b38039e036e00e78085816b201c7002b0071c0aac01c7016d0071c218401c701690071c104c01c706b10071c198c01c705810071c15f401c705bd0071c162401c703f30071c274c01c5000d80068236201c700f30071c116c01c705890071c120401c7002b0071c05b401c702ab0071c218401c7081d0071c15ec01c7057f0071c181c01c701690071c163401c701290071c029c01c704850071c189401c700e30073c024401cf01310073c171401cf060d0073c1d9c01cf046d0073c042c0cc900e3822d8038e0b1200e382408038e033e00e382c58038e0b1e00e380f58038e0b1a00e380538038e0ff200e3839f8038e0e8200e384e18038e002600e3804c8038e085600e383218038e023a00e3800d8038e000200e383a78038e00f207448069c162c01a7058f0069c07ac01a7058d0069c04a401a705890069c029c01a701270069c034c01c701850071c06f401c701b50071c24bc01c7070d0071c0a7401c701db0071c14f401c7028f03754034e0b1200d380118034e01e600d380158034e02da00d381558034e10c200d380b48034e12f600d383588034e0cc600d382c08034e0afa00d382de8034e0ae600d3822d8034e10c600d383378034e124200d382408034e0b1600d382748034e0b1a00d382428034e082600d380698038e04ea00e380e58038e126200e380718039e054200e780728039e007200e783c18039e0c9200e7820e8039e051207b68072c134c01cb058f0072c13b401cb02790072c116c01cb058b0072c13a401cb08630072c163401cb07f90072c1cfc01cb02610072c004c01cb0a5f0072c190c01cb01b70072c097401cb051b0072c08cc0c45) (ReplayFast.packedGroup 3 0x745007ac197401eb04e1007ac04bc01eb029b007ac0a840ecd00e982c4803a6090200e98015803a602da00e98155803a610c200e98416803a60cde00e982c6803a6025200e98242803a610c600e982c7803a6103600e982e1803a6081600e98499803a607f200e982de803a611d200e98321803a603a600e982be803a6001200e9812e803a6004200e982c0803a60e8a00e9832e803a610ea00e98097803a6053600e9826081d9a01cf045b0073c00ac01cf066f0073c284401cf028d0073c067c01cf058b0073c13a401cf08d50073c0aac01cf016b0073c030c01cf05890073c120401cf058f0073c07ac01cf016d0073c218401cf081d0073c15ec01cf058d0073c029c01cf04850073c218c01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101804780406025e010182be804060c1a010182c0804060cc60101843a8040611d60101826081d9a01eb0589007ac120401eb058b007ac13a401eb002b007ac19bc01eb058d007ac04a401eb0485007ac218c01eb067b007ac163c01eb04ed007ac074c01eb08bd007ac1bec01eb06fd007ac18bc01eb025f007ac132401eb04c7007ac135401eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf58015803d6055600f580b6803d610c200f582c6803d6025200f58053803d6090a00f5807a80406104a010182028040607f6010182b9804060b22010183c1804060b7a) (ReplayFast.packedGroup 0 0xf582c4803d60902))))))
def a10 : List (Nat × Nat) := [(6,0xf405c02680f807803b017808003a00b), (105,0xe203e41e40f0070827c13809103f81f40b4020), (113,0x3880f907903c41c209f04e02440fe07d02b808003a019), (114,0x2aa07102380f9079039815a0a904902440b804d01e008003a019), (115,0xe203e41e40f107082b813e09103f81f40b4056026008003a019), (116,0x1c407c83c81e20cc06402b812208c03f81f40b805a02b00b805802000c8050014004), (122,0x7101f20f207883401980c8050026012208c03f81f40b805a02b013405e02c010006402c014)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90080c24fc0203094d0080c00440203004303214038e005600e381558038e02da00e384308038e02d600e3801d8038e06a200e383378038e07c600e384318038e128a00e382c08038e0afa00e382de8038e0ae600e382b78038e0b6e00e382b58038e0b3e00e381538038e055200e385308038e072a00e380b48038e086200e385048038e103a00e382bd8038e0afe00e380148038e0b1a00e380948038e0b1200e380538038e090a00e382088038e01c6010184538040601e2010180808041608460105800680416020a010782008041e135200828082c03c4020b04c10082c00ac020b016d0082c0aac020b08610082c15f4020b05bd0082c15cc020b05890082c1204020b045b0082c19bc020b058d0082c1214020b08630082c1894020b02790082c074c020b08e90082c0414020f00210083c190c020f00130083c11ac020f05c5039f4041601e201058260804160b12010582408041608b6010582c58041609d2010580158041602da010581558041610c20105840e804160b1a0105809480416090a01058431804160206010582cb80416046a01058106804160f120105837b8041605120105814d8041610060105809781d9a020707830081c0384020700b503e34040601e201018260804060056010181558040602da010184308040602d6010181a8804060cde010181f18040610c6010184a2804060b02010182be804060b7a010182b9804060ade010182db804060ad6010182cf804060b12010182408040608b6010180b4804060862010182c68040602520101805380406090a01018312804061452010182008040600c6010180808040e0042010380058040e0c86010380088040e08de010382e281cfa0017000b046f4040610c20101820080406040e010182c48040609020101822d80406128a010182c0804060b160101827480406103a010182c680406014e01018431804060e8a010183c18040610060101812f804060b2e0101814480406046a010183c4804060e2a01018440804060e060101813e8040603ae010181278040604a201018214804060a5e010181f880406023a010184218040604ba010180028190a00c700f10031c130400c700390031c04bc00c705c90031c1cfc00c7006303b34038e005600e380b68038e055600e384308038e02d600e382088038e06a200e383378038e07c600e384318038e128a00e382c08038e0afa00e382de8038e0ae600e382b78038e0b6e00e382b58038e0b3e00e381ca8038e08b600e380b48038e086200e382c68038e025200e382c48038e014e00e382428038e01c6010182118040601e6010180068040601d20101820080406135200828074c15cc01d308630074c162401d302790074c22f401d308e90074c274c01d3094d0074c000401d3000503214038e0b1200e380118038e024e00e380158038e02da00e381558038e10c200e380b58038e082200e381a88038e0cde00e381f18038e10c600e384a28038e0b0200e382be8038e0b7a00e382b98038e0ade00e382db8038e0ad600e382cf8038e090200e3822d8038e02d200e382188038e0b1a00e380948038e014e00e382428038e0c4a00e385148038e080200e384d48038e01c600e98047803a6013600e98069803a6011a00e982ab803a6025a00e98023803a6005e00e982e4803a608de06428071c162401c700230071c049c01c704810071c251401c705810071c207401c7058d0071c029c01c708630071c162c01c708010071c192401c707830071c14f401c702890071c165c01c7011d0071c08d401c7088102144034e0c4a00d382c48034e007200d380478034e0e7e00d383bf8034e011a00d380088034e008e0642801dc162c007704e9001dc00ac007702ab001dc05b400770861001dc19bc0077016b001dc0aa4007702a7001dc218c0077058f001dc067c00770909001dc00ec01a700c30069c034c01c70a110071c083c01c708d50071c0a3401c700e70071c038c01d300370074c0e4401d3038f0074c15f401d305810074c03d401d300e90080c21d4020304c10080c117c020300ad0080c0384020300b503e3403a60b1a00e982c4803a6014e00e98093803a201eb020f007ac067c01eb058b007ac163c01eb01eb007ac09bc01eb04e9007ac218c01eb01d7007ac08dc01eb08bd007ac1e2401eb06f7007ac1bcc01eb07ef007ac156401eb0213007ac155401eb0729007ac065c01eb0187033c403a60b1200e98011803a610c600e98088803a6090200e98416803a60c4a00e981c2803a613a200e98004803a6011a00e980478247a01cf058b0073c163c01cf01eb0073c061401cf01c70073c259401cf07010073c1bf401cf04c50073c19cc01cf04c30073c06c401cf06dd0073c06d40e1900e3801d8038e01a600e380718039e005600e783378039e142200e781468039e041e00e780cf8039e0b1600e782c78039e03d600e782748039e02da00e781558039e10c200e7840e8039e0af600e782bf8039e005200e782c68039e025200e782c48039e014e00e782428039e054e00e784318039e01ce00e98074803d6007200f58056803d610ea00f58404803d60b0200f58363803d60afa00f584e4803d60b7a00f5822c803d604ce00f58045803d6004200f582b9803d6103600f58420803d60ade00f58006803d60b6200f582db803d6023a00f582b5803d60a7a00f582cf803d6051e00f5831d803d60cea06ea8074c00ec01d300d30074c038c01d300e70074c116c01d3002b0074c19bc01d30a110074c0a3401d3019f0074c162c01d304e90074c235401d3020f0074c0aac01d3016b0074c030c01d308630074c163c01d309090074c07ac01d3016d0074c218401d3081d0074c15ec01d300290074c163401d301290074c162401d300a70074c121401d307f90074c1a0401d3073f0074c1d0401d302610074c004c01d3026b0074c03a401eb00f50080c099c0203008b0080c2104020305370080c0a3c020302230080c08940203053d0080c207c0203011d0080c16cc0b61) (ReplayFast.packedGroup 3 0x53d008fc0234023f007302ab4044e040a011380d68038e1142089e801dc162c007704e9001dc00ac007702ab001dc05b400770861001dc05ac00770169001dc163400770129001dc121400770863001dc163c00770589001dc07ac0077003b0071c10c401c703950071c038c022701850089c071c022701070089c108c022700f30089c042c022704010089c020c022702770089c1c340227064f0089c077402270551033f4042e10c6010b82c78042e1196010b833f824ba020f01c70083c081c020f01050083c2234020f02310083c09240d150105837b804160de601058120819fa020304690080c1624020300230080c12040203045b0080c00ac0203058d0080c1214020306250080c1e0c0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1218016804860252012182c480486014e01218242804860c4a0121824080486003e0121822d80486023e0121840480486098201218078804860fce012183c8804860072012182e2804860d0a0121822281d12023f0589008fc007c023f0481008fc1634023f002d008fc029c023f0625008fc049c023f099b008fc03f4023f0093008fc027c023f) (ReplayFast.packedGroup 0 0x4860b1a))))
def a11 : List (Nat × Nat) := [(5,0x3d017007c03b016808003a00b), (29,0x3880f9079027c13809103f81f40b4020), (49,0x4640fa07a02a80f0070032016808003a014), (105,0xaa81c408c81d80b803e01e00e005e02d010007402c014), (113,0x2000f907903841a00cd05c0280132092), (115,0x1c408003c81e20d0066032015e0a004f8270130091), (116,0x31a15503880f907903c41980ae05682480fe057010006402800a), (122,0x38810007f03f01f20f207883841980ae054827c124091), (128,0x2aa07100fe07d02b812405a029010007403200a), (129,0xe805c02a8134092038010006402c014), (130,0x10007903c41d00d006682c015e0a2), (131,0x8003e41e40f106682bc144091), (133,0xe203c81e20b005782b413e08e), (137,0x10007c83c81c20cd05c0264124091), (143,0xe205f813c07f03d015c07802f010007c03a019), (144,0xe046af2aa07102fc09e03f81f40b402f010007c03a019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11803d80046041e0011801d800460b1600118274800460056001180b68004605560011843080046105a001182ba800460ae200118014800460cde001182c680046090a00118431800460c4a001182c48004613f60011851480046022600118008800be0222002f81cc800be006e002f8486800be115a002f81ad800be0716002f81c4800be0b22002f82be800be003e002f8240800be0b02002f80178021610ea008582608021608be00858042802ce007a00b3803c802ce011e00b382e4802ce08de09e88042c1624010b04810042c007c010b08630042c19ec010b058f0042c162c010b07f10042c1e0c010b02890042c0e3c010b0235044e400be0cc6002f82c6800be00a6002f8094800be0b12002f8053800be090a002f8431800be0c4a002f8243800be024e002f807e800be0a7a002f814e800be0236002f808b800be0d66002f8488800be0526002f8238800be0d16002f813e800be03ae002f83ae800be13a2002f804b802320023002b0008c0aac0023066f0008c162c002304e90008c044c0023007b0008c28a4002308630008c27ec002302810008c00ec0023016d0008c2184002300290008c1634002304850008c1894002305890008c00bc002300850008c12040023045b0008c017c002300110059c04b4016700f10059c21d4016705810059c02cc0257057d0095c026c025705d50095c16f4025702710095c15cc0257056f0095c2094025708730095c11a40257001f0095c208c025707450095c075c025702370095c097c0e410011822d800460b1200118240800460056001182c68004602520011805380046090a00118312800460022012b8016804ae003e012b83c8804ae0f7a012b801f804ae0122012b804e804ae0f0e012b82ab804ae0292012b8038802320023045b0008c1624002304810008c00ac0023066f0008c05b40023058d0008c04a4002300a70008c1214002308630008c1894002308ab0008c21cc002303b10008c15bc0023000b0008c15cc002305bd0008c15f4002305810008c21d4002304c10008c018c0023013f0008c0084002306430008c00440257046f0095c17140e7d005f80158017e02da005f82c68017e0252005f82c48017e014e005f82428017e0c4a005f81da8017e1036005f81fc8017e005a005f82de8017e0afa005f82c08017e10ea005f82608017e01e2005f83f38017e013a005f80988017e0b8a005f82ab8017e00be07668042c00ac010b02ab0042c19bc010b058b0042c13a4010b01130042c01ec010b0a290042c218c010b09fb0042c00ec010b016d0042c2184010b058d0042c1624010b00a70042c1214010b09170042c0d84010b036b0042c0da4010b056f0042c00b4010b05e10042c15cc010b009d0042c027c010b05bd0042c1f94010b00850095c16040af9002f8015800be0cde002f80b6800be0b1a002f8094800be0b12002f8053800be090a002f8431800be0c4a002f8093800be0256002f8240800be08b6002f8011800be027a002f808f800be1156002f81d8800be00a6002f809f800be011e002f804d800be01a6002f8046800be0aae002f8096800be008e002f80178050e0b92014382378190a027f045b009fc1624027f0481009fc218c027f067b009fc163c027f058b009fc200c027f0783009fc0a24027f03bd009fc08d41139013d8431804f6076a013d8499804ea0257002b0095c05b40257058d0095c1624025700a70095c1214025703610095c26fc0257036b0095c0da40257009f02f0401ee0076007b8015801ee02da007b8155801ee10c2007b840e801ee0af6007b82bf801ee0cde007b80b4801ee0b1a007b8094801ee0b12007b8053801ee090a007b8312801ee0b1e007b81cb801ee078a007b84bd801ee005a007b8358801ee0cc6007b82c0801ee0afa007b82de801ee0256007b8209801ee00f6013d8212804f601e6013d809e804fe1012013f8260804fe08c6013f83f3804fe013a013f8098804fe0aae013f83b3804fe04ee013f814d804fe019a013f8087804fe122a013f8276804fe037a013f823f824b2027b097b009ec1ac4027b0663009ec1604027b057d009ec16f4027b0573009ec15bc027b058d009ec0f14027b002d009ec218c027b0921009ec1624027b00a7009ec1894027b0127009ec266c027b0027009ec04ec027b003f009ec024c027b009f009ec245c027b0741009ec1d2c027b0557009ec2874027b0473009ec1184027b0453009ec0fcc027b008d009ec010c0c85007b8015801ee0556007b80b6801ee10c2007b80b4801ee12f6007b8358801ee0cc6007b82c6801ee078a007b8016801ee10c6007b8337801ee1242007b82c5801ee09d2007b840e801ee0af6007b82bf801ee0252007b82c4801ee014e007b8242801ee0c4a007b8140801ee0226007b81ba801ee0902007b822d801ee0276007b8404801ee0982007b8078801ee0fce007b801f801ee00f6013d804e804f60262013d82e2804f60f0e013d82ab804f60ece013d8138804f60296013d814d804f600be0a24809dc116c02770589009dc007c02770481009dc16340277002d009dc029c02770625009dc049c0277099b009dc03f40277003d009dc024c0277009f009dc18cc02770745009dc023402770557009dc114c1375012b8015804ae02da012b8155804ae10c2012b80b4804ae12f6012b8358804ae0cc6012b82c0804ae0afa012b82de804ae0ae6012b82b7804ae0b1a012b81e2804ae005a012b8431804ae0cde012b8490804ae0b16012b8274804ae103a012b82bd804ae0afe012b8220804ae0052012b8094804ae0b12012b8053804ae090a012b8090804ae122e012b80d6804ae0432012b8089804ae084a012b8079804ae0246012b8404804ae100e012b83f3804ae007e012b82f7804ae0856012b80ff804ae0d0606f88091c16340247002d0091c1624024700a70091c1894024701270091c266c024700270091c03f40247003f0091c024c0247009f0091c14f4024707410091c155c024700730091c11cc0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb382b9802ce0b7a00b382be802ce0b0200b3843a802ce098200b383f3802ce007e00b3804e802ce026200b382f7802ce0bc200b382ab802ce0ece00b381b8802ce06d200b3813b802ce053600b38276802ce03a600b383cd802ce0bd205e68017c00ac005f016d0017c0aac005f08610017c20b4005f05750017c19bc005f02a90017c1634005f04850017c218c005f02870017c0214005f09170017c0d84005f036f0017c26fc005f002f0059c0174016705c10059c00b4016700f30059c00fc0167001703a540216041e008580d6802160432008584da802160df2008584d8802160a5a06828017c00ac005f016d0017c1634005f01290017c1214005f03610017c0dbc005f036b0017c03cc0245) (ReplayFast.packedGroup 2 0x25701ad0095c0864025700850095c1b3c025704f30095c13e40e2100b38015802ce055600b380b6802ce10c200b382c6802ce025200b382c4802ce014e00b38242802ce10c600b382c7802ce122e00b381b0802ce06de00b381b5802ce0ade00b38016802ce01e6))))
def a12 : List (Nat × Nat) := [(8,0x7101f20f2070833413809103f81f40b4020), (23,0xe205f81f20f2078838419809e04e02440fe07d02b808003a018), (47,0x3880c005702b013c07f03e81680ac038017008003a014), (61,0x7101f20f2078038413809103f81f40b4020), (66,0xe204001fc0f907903c41c20d604f0264124091), (89,0x1c407c83c81e20d006602b813c09804881fc0fa05a02b008003a018), (145,0xe205f813c07f03d01700ae03c017808003e01d), (149,0x38810007f03f01f20f2078838419809e04e0264124091), (157,0x155038809e03f81e80ae03c010007c03a019), (158,0x3880c0057027812407f03d015c08003c017008003a019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d703b3401c6038e007182c7801c60b16007180f4801c60b120071800f801c6041e007182c6801c6014e00718431801c6024e0071807e801c60a7a0071814e801c60cd600718435801c60dea00718446801c6105600718291801c601be00718004801c60c9e00718131817fa00db002b0036c05b400db02ab0036c218400db00130036c00dc00db057d0036c160400db05890036c0a9c00db02a90036c19bc00db003b0036c01ec00db00110036c04ac00db035b0036c120400db08630036c20b400db05750036c15c400db090d0036c007c00db03910036c083c00db058b0036c13a400db058d0036c04a400db04850036c01b400e308750038c130400e3045f0038c03bc00e301030038c0e3c00e302170038c08d400e307890038c074c00e301d70038c0e2400e303850038c043c00e300530038c1fdc00e3013703b3401b60056006d80b6801b60556006d8430801b60026006d801b801b60afa006d82c0801b60b12006d8153801b60552006d8337801b60076006d803d801b60022006d8095801b606b6006d8240801b610c6006d8416801b60aea006d82b8801b6121a006d800f801b60722006d8456801b6041e006d8014801b60b1a006d8094801b6014e006d8242801b60c4a006d8243801b6024e006d807e801b60a7a006d814e801b60236006d808b801b61222006d825f801b6005e006d81c4801b600a6006d8238801b600be006d8368801b60d0a006d8037801b608ba006d800a8258a00bf058d002fc014c00bf0485002fc189400bf0589002fc01a400bf0093002fc1ab400bf006d0046400be03a6002f82a7800be0dea002f811f82232002700110009c01ec0027003b0009c00ac0027016d0009c0aac002708610009c20740027057b0009c00a40027058d0009c04a4002705890009c029c002704850009c18940027058f0009c162c0027002f0009c12040027045b0009c02cc0027013d0009c004c00bf01e9002fc071c00bf005f0038c00b400e3001f0038c1e4400e307bd0038c098c00e3003f0038c024400e3009d0038c1e1c00e305570038c052400e302770038c023400e3027303864017e00f6005f80158017e0556005f82c78017e0b16005f80098017e03d2005f84b28017e0052005f801d8017e0022005f80178017e0166005f822d8017e0b12005f82408017e02da005f84308017e105a005f82ba8017e0cde005f82c68017e090a005f84318017e0c4a005f84398017e077e005f81d68017e0ade005f802e8017e0b82005f82b98017e0d02005f82348017e0b7a005f82e28017e0afa005f82608017e10ea05808009c00ac0027016d0009c0aac002708610009c20740027057b0009c0044002700290009c00ec0027007b0009c00bc002700b30009c04f40027045b0009c1624002704810009c0a9c002702a90009c19bc0027012b0009c083c0027058d0009c04a4002700a70009c1214002706250009c004c00bf002d002fc007c00bf0791002fc1ef400bf0101002fc00fc00bf0091002fc027400bf01d3002fc1e1c00bf0557002fc017c00e301490038c01c40119013d8078804f601e6013d843a8168a020305890080c007c0203058d0080c00b40203045b0080c12040203058b0080c13a4020302ab0080c029c020308630080c1894020307910080c1ef4020300390080c00fc020300910080c0274020307e90080c1e0c020307870080c155c020302890080c0524020307890080c0234020302350080c01c40815001380148004e00760013803d8004e0022001380178004e0166001381078004e0056001380b68004e0556001384308004e105a001382ba8004e0cde001382c68004e0252001382c48004e014e001382428004e10c6001384398004e076a001381df8004e0ade001380798004e001a001382b98004e0b7a001382be8004e0b020013843a8004e098200138009804060b82010180298020a0027002b0009c0aac0027016d0009c2184002703bf0009c03cc002708630009c19bc002708ab0009c116c002705890009c12040027058d0009c04a4002704850009c18940027058f0009c13b4002701d30009c22f4002703ad0009c004c0203073f0080c04c40203092d0080c1d9c020301b70080c0a6c0203088d037b4004e01e60013822d8004e0b12001382408004e0056001383378004e0b1a001380948004e090a001384318004e0b1e001381308004e0026010183218040604ba010180108040600020101832e804060e8a0101814d80406025e07668059c116c0167002b0059c0aac0167016d0059c21840167058d0059c04a4016704850059c218c016700b30080c0404027b002d009ec266c027b013b009ec00fc027b07df047140406005601018155804060b1e010182c58040603d2010184b280406038e010182438040608b6010182c4804060902010181078040609d2010180b68040610c201018416804060aea01018337804060b1a0101809480406014e010182428040610c6010183128040611560101843980406077e010181d6804060ade0101802e8040601e6010182b9804060b8201018005804060b7a0101800b8040608d201018080804f60afa013d849f804f6077a013d82c0804f6116e013d811a81e220167045b0059c00ac0167016d0059c20b4016705750059c19bc0167058d0059c04a4016705890059c029c016704850059c218c0167013d0059c047c016708ab0059c21cc016703bf0059c03cc0167000d0059c02cc027f08bd009fc1704027f00530041402ce105a00b382c4802ce075a00b384e8802ce129a00b38002802ce000206428017c0a9c005f02a90017c00ac005f02ab0017c19bc005f003b0017c01ec005f00110017c04ac005f020f0017c05b4005f08610017c20b4005f00290017c1634005f01290017c1214005f08630017c00bc016709170059c0d840167036f0059c02cc027f056f009fc0174027f00f3009fc15cc027f0369009fc16f4027f010f009fc005c027f057d009fc217c027f0581009fc04c4027f0875009fc13040ecd) (ReplayFast.packedGroup 4 0x27002b0009c05b4002702ab0009c21840027016b0009c0044002709450009c16040027057d0009c16f40027058d0009c0e540027003b0009c0f0c0027002d0009c05a4002704310009c20740027057b0009c15fc002700290009c04a4002705890009c029c002704850009c218c0027058f0009c1044002700130036c229c00db04c10036c03c400db07e70036c00fc00db009d0036c04c400db05ef0036c155c00db09a50036c1d9c00db04290036c09dc00db04ed0036c074c00db079b0036c0a6c00db02010036c17a40bcd001380158004e02da001381558004e10c2001380b58004e0822001384a28004e0b02001382be8004e0b7a001381e18004e02d2001382188004e0cde001382c68004e0252001382c48004e014e001382428004e1336001380918004e013e001380798004e134a001385148108a0023003b0008c00ac0023016d0008c0aac002308610008c20b4002305750008c15c4002300290008c19bc0023058d0008c04a4002302a90008c1214002302a70008c218c002306250008c163c0023058b0008c16240023007b0008c00440027012b0009c004c00db01110036c00dc00db090d0036c0d6c00db03910036c15f400db04810036c160400db006d0038c0e2c00e301e90038c259400e3005d0038c0e1400e303890038c11a400e3010f0038c01c4016708750059c13040167045f0059c03bc0167))
def a13 : List (Nat × Nat) := [(8,0x3880f9079038413809103f81f40b4020), (9,0x3880f907902b813809103f81f40b4020), (23,0x10007c83c81e20ee06802b4144091), (47,0xe2047c15807d03b01bc0ca03e01c00bc05a016), (158,0x1a1c19807d02e81680ac01d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f0058c20740163057b0058c15fc016300290058c1634016301290058c029c016304850058c11ec016302650058c2124016305590058c1b3c0163028d0058c02c40273001f009cc117c02730875009cc2024027305a3009cc16c40273001d009cc047402730753009cc14f402730133009cc12ec02730125009cc1d9c027305910475402c6005600b18337802c6035200b182c7802c604ca00b18424802c60ab200b182c5802c609d200b18155802c6055200b1853c802c6054e00b1801d802c611e600b184fc802c60e1200b18128802c60e2a00b1811b802c60d9e00b18146802c609e600b18431802c6121e00b18136802c602da00b18430802c6105a00b182c6802c6025200b182c4802c6014e00b184f1802c606e200b18058804e613a20139800e804e6023a01398099804e60272014b83a78052e013205ee80a2c206c028b040d00a2c0dac028b040b00a2c16f4028b048100a2c007c028b057d00a2c1604028b087500a2c1304028b045f00a2c03bc0205014382748050e042e0143811a8050e13620143812881c520203013f0080c00440203002b0080c19bc020301a90080c0134020309f90080c0a3c0203058f0080c0aac0203003b0080c218c0203090f0080c29e40203058b0080c13a40203016d0080c21840203082d0080c15d4020305710080c00a40203016b0080c05a40203058d0080c04a4020305890080c029c020302a70080c21cc020309550080c0efc0203010100a1c15bc0287048100a1c14f40287057300a1c0a8c0287008b00a1c16f40287057d00a1c16040287087500a1c13040287045f00a1c03bc0287010300a1c0ef40287021700a1c08d40e29013f8008804fe0056013f8337804fe0352013f8026804fe13f2013f8147804fe0052013f82c6804fe0252013f82c4804fe014e013f8431804fe0b1e013f82c5804fe050e013f8093804fe00f6013f829e804fe136e013f814e804fe02ea013f80bb804fe0a66013f809f8050e03d2014380e38050e0a9a014380d88154a027f0011009fc06a4027f058f009fc0aa4027f002b009fc19bc027f0a79009fc0a9c027f004d009fc0aac027f003b009fc23cc027f09f9009fc0a1c027f0709009fc2124027f0265009fc01ec027f09b7009fc05e4027f0261009fc26c4027f0217009fc0a24027f058d009fc1624027f00a7009fc04a4027f028f009fc00a4027f0127009fc14f4027f0487009fc218c027f090f009fc05b4027f0861009fc2074027f057b009fc05ac027f0169009fc1214027f0101009fc04fc0287011b00a1c04740287011700a1c0dc4028705b100a1c1084028703ff00a1c2444028707f100a1c043c0287005300a1c11c40287006503ad404fe004e013f81b5804fe081e013f8205804fe0fe2013f805e81f22020303b50080c047414e5004d82c7801360056004d8155801360cde004d8008801360076004d843180136121e004d80d48013614f2004d82c58013609d2004d80b68013610c2004d840e801360af6004d82bf801360882004d80148013602d2004d833d801360b12004d81e28013612f6004d81ba801360d62004d824080136003e004d821280136009a010182098040603d20101806f804061012010184038040609820101822f8040601de0101808180406083a0101810b804060416010183ff804060e0a010183ca8040600f6010181288040603c20101839b8040603620101826f804060f3e010182998040602ee010180b8804060dfe010180c481bea01bf058f006fc162c01bf01e9006fc162401bf0861006fc218c01bf090f006fc0dd401bf0481006fc25ec01bf0a79006fc0f1401bf01a9006fc13bc01bf081d006fc15ec01bf057f006fc181c01bf058d006fc04a401bf00a7006fc121401bf0625006fc0a1c01bf0127006fc03f401bf053d006fc0a7401bf0071006fc100c01bf007b006fc02cc01bf09b7006fc10ac01bf0261006fc05d401bf0177006fc22c401bf0539006fc153401bf04bf006fc11c401bf01b1006fc193401bf055f006fc09dc01bf01e5006fc09f401bf0735006fc099412c500b380ff823b200f7021b003dc087c0a01007182c7801c60b16007180f4801c610c6007180bc801c6036a007180de801c613ca00718327801c609aa054c8026c00ac009b016d0026c05a4009b02ab0026c2184009b058f0026c19bc009b00110026c00ec009b04250026c1624009b0a790026c0f14009b08630026c243c009b03750026c007c009b04810026c25ec009b06b10026c06a4009b058b0026c13a4009b081d0026c15ec009b057f0026c1104009b00290026c1634009b01290026c029c009b04850026c1894009b00130026c2024009b08070026c1304009b045f0026c03bc009b01030026c1074009b02170026c082c009b07ff0026c1c14009b028f0026c1a0c009b021b0026c10ac009b05010026c0074009b011d0026c0944009b07530026c14f4009b07150026c00f4009b007d0026c172c009b00890026c08e4009b07450026c1d94009b004d01f9400ee0352003b8102800ee0442003b8517800ee042207048009c06a4002702870009c049c002700fd0009c14f40027011d0009c10ac002701ff0009c23b40027021b0009c087c0a01001180158004602da001181558004610c20011840e800460af6001182bf800460c0e001180148004602d6001180b4800460b1a0011809480046090a00118431800460c4a001182c7800460b16001182c4800460076001180088004e0b6a001382188004e128a001382198004e072a001381e18004e0b2200138009801c603d2007184b2801c6020e007181f8801c608460071823f801c601e600718036801c6114e00718260801c608c6007183f3801c60262007182e2801c60ece00718138801c605360071845c8033200db00f30036c163400db002d0036c04a400db05890036c029c00db04850036c189400db01270036c266c00db00fd0036c009c00db003f0036c024c00db01330036c14f400db07df0036c185400db047b0036c23ac0ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x75280a5c20740297057b00a5c20540297041700a5c00740297078300a5c00f40ea501398014804e60056013980b6804e60b1a01398094804e60b1201398053804e6090a01398431804e60b160139848b804e606ee013981b7804e606e2013982b7804e60b220139800e804e6023a013982b9804e60a7a013982de804e6011601398092804e60afa013983a9804e60b0201398099804e60cc60139843a804e611d601398260804e601de07668058c16240163002b0058c05b4016302ab0058c2184016308630058c00440163066f0058c243c0163058f0058c00ec0163013f0058c162c016302a90058c29e4016301a90058c0134016302a70058c23cc016301430058c0404016301450058c27e40163) (ReplayFast.packedGroup 2 0xa6c007c029b048100a6c2074029b057b00a6c12ec029b012500a6c1644029b014d00a8c040c02a3059700a8c106402a3058100a8c007402a3066300a8c1d4c02a308eb00a8c04cc0ecd014d82bf8053610ea014d8404805360b62014d847580536003a014d83b3805360266))))
def a14 : List (Nat × Nat) := [(8,0x1c407c83c813809103f81f40b4020), (9,0x5f82000f907903c01c20c004e824812207f03d01c00ae04001f00dc05e01f), (29,0x10007c83c81c20cd05d8274124091), (38,0x3880f907903c01c209103f81f40b4020), (54,0x75638187102fc09e03f81f40ae04d01c008003e01d), (56,0x7101dc0af0568274124091), (61,0x1e40e106e835813a092), (88,0x7101f20f207082b812207f03e8168040015), (89,0x10007c83c81c20dc0678280124091), (111,0xe205f82000f907903c01c20af04e824812207f03e81c00ae040), (128,0x7101f20f207082b812207f03e816804001e), (156,0x7101e40ce066030013007f03e81780b4056017808003e018), (159,0x3880f9079038412207f03e81680ae020), (161,0x4001fc0f9078838419c0c905b828013c091), (162,0xcc064030015c09803e81680ac04001b80b804001f), (165,0x3381980c8060017809804001f00e005e02000f806402c014), (166,0x3c819c0c806001fc0fa07a03b81d00bc05c02d015809a04001f00f006e02f010007c032014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8980448052e0ece014b83c48052e025e014b81448202a027f01d3009fc00bc027f06f7009fc090c0bd1001d82c78007609de001d82c6800760252001d82c480076014e001d8242800760c4a001d807f80076003a013f803e804fe0ea6013f813b804fe1352013f8099804fe0b96013f80bc8239a02730589009cc007c02730861009cc104402730351009cc0f8c02730863009cc251402730581009cc15f4027305bd009cc15cc0273056f009cc16dc0273056b009cc167c0273058d009cc28a402730207009cc1004027309a9009cc01f402730429009cc0224026f0137009cc090402730231037b404de0bd2068a8044c16240113001f0044c1204011302690044c1044011309450044c16040113057d0044c16f4011306250044c09f4011301d70044c0fc4011309d30044c11a40113061b0044c172c011305d10044c174c13d1007d82c6801f60b12007d8053801f60b16007d807f801f6003a007d808e801f60ea6007d829e801f600fa0089804481d3a016304c10058c0a14016309450058c16040163057d0058c16f4016305730058c163c016304ef0058c1634016304850058c0a9c016308630058c162c016303730058c28ac01630a770058c068c016304cd0058c014c0163010f0058c03bc0163079f0058c06cc016307670058c0654016301370058c184c016307f70058c05dc016303f10058c1f6c0a65006f8015801be02da006f8155801be10c2006f80b5801be0822006f81a8801be0cde006f81f1801be10c6006f84a2801be0b02006f82be801be0b7a006f82b9801be0ade006f82db801be0ad6006f82cf801be0866006f82c8801be14f2006f81e1801be02d2006f8218801be103a006f82bd801be0afe006f8303801be0b6a006f82c6801be0252006f82c4801be014e006f8242801be0c4a006f8093801be01fa006f8013801be0a7a006f814e801be0236006f808e801be022e006f8214801be0c2e006f8100801be0526006f825f801be005e006f8200801be1352006f8238801be0d66006f8058801be0846006f8080801be06e6006f8240801be00be006f8368801be0d0a006f8037804e608ba0139800a8258a0203058f0080c13bc0203058b0080c13a4020308630080c068c020304cd0080c23c40203079f0080c14cc020301770080c05bc020306130080c1bbc020301950452402c60b1a00b18430802c6128a00b182c0802c60afa00b182de802c610c600b18017802c6135200b18200802c60c4a00b182c4802c6050200b18345802c614ee00b1813e802c603ae00b18240802c60eba00b184e9802c6012e008c8026c00ac009b066f0026c0044009b0a790026c05b4009b02ab0026c2184009b081d0026c15ec009b00290026c1634009b01290026c0aa4009b04850026c0a9c009b08630026c1894009b058f0026c162c009b05890026c06a4009b090f0026c00ec009b004d0058c23cc016309f90058c0a3c0163013f0058c050c016300b10080c07a4020308d70080c259402030101009cc04e40297048100a5c007c0297014500a5c05540297014d00a5c052c02af028d00abc03bc02af06cf00abc21d402af028900abc160402af074700abc15f402af05c900abc16f402af057300abc209402af04690411405560afe015582c6805560252015582c480556014e0155825c8055605420155825f805560982015582c88055610ea01558404805560b0e015582d880556119a0155829e80556053a01558301805560462066a80a5c052c02ab087500aac053402ab010300aac0fec02ab03ed00aac043c02ab046900aac175c0ecd014d820b8053607fa014d81f7805360f06014d8234817220297081d00a5c1604029700cd00a5c165c0297076700a5c04bc0f05014582c4805160902014580e38051610c60145846b805160b1e014582c58051603d20145813d8051614f2014580d480516054e0145801d8051611e6014580a18051613f2014581078051609d20145843080516103a014582c680516090a0145833d8051608ee0145823d8051604ca0145822f8051610920145843a805160ab201458384805160b0201458066805160d9e014583c48051604a201458287805160afa014582cb80516051a0145814b80516111a014580f0805160b7a014583b3805160492014580dc8051604e60145809a8051612da0145800481d820273002b009cc19bc0273016d009cc163402730129009cc1624027300a7009cc121402730863009cc189402730917009cc22bc0273036f009cc0dc40273036d009cc0da402730367009cc15bc027300dd009cc043c0273047f009cc11a402730573009cc16f40273057d009cc160402730875009cc1304027300ef009cc02d402730767009cc0504027305d7009cc1dc402730465009cc032402730643009cc009402730043009cc000c02730019046e4040610c60101846b80406105a010182ba804060ae2010182c680406090a01018312804060b12010184398040612aa010181df8040613ee010181d8804060ade0101824080406021e010182b9804060b7a010182be804060b020101843a8040609820101822f8040601de010182eb81d9a0163058b0058c0aa40163002b0058c0aac0163066f0058c004401630a790058c06a40163004d0058c0a9c0163058f0058c00ec016308f30058c050c0163013f0058c27e40163028f0058c218c0163090f0058c05b4016308610058c20740163057b0058c00a40163058d0058c04a4016305890058c029c016304850058c0404016301450058c02c40273013900a5c12040297001f00a5c052c029b015100a6c053402ab028d00aac03bc02ab06cf00aac21d402ab028900aac16c402ab074700aac007402ab003d03a9405460afe015182c6805460252015182c480546014e0151825c8054605420151825f805460982015182c88054610ea01518404805460b0e015182d880546119a0151808e814f2029b001f00a6c1204029b081d00a6c15ec029b014d00a8c14f402a3011d00a8c16c402a3041900a8c040c10e9) (ReplayFast.packedGroup 3 0x1150044c185c011304bf0044c02dc011301090044c1f54011307750044c1dcc011302890044c097c0ddd006f8015801be0556006f80b6801be10c2006f80b5801be009a006f81a8801be0cde006f81f1801be10c6006f84a2801be0b02006f82be801be0b7a006f82b9801be0ade006f82db801be0ad6006f82cf801be0022006f853c801be0786006f80b4801be0862006f82c5801be09d2006f840e801be0af6006f82bf801be0052006f82c6801be0252006f8242801be0b12006f8208801be00de00898453802260982008980588022609020089800f8022608be0089809c802260846008980778022602060089820d80226046a0089810680226003a0089821480226027e0089820080226019a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8980d1802260c0e008982da802260b1e00898277802260b1600898274802260b1a00898094802260b120089805380226090a0089807f8022601ba00898044802c6114e00b18142802c6098200b18077802c6016a00b180d9802c60ece00b180ca802c6028200b18309802c604c207548044c0374011301270044c02f40113053d0044c04640113) (ReplayFast.packedGroup 0 0x226099a))))
def a15 : List (Nat × Nat) := [(14,0x6340e205f815c09d04881fc0fa07402e013c07002f010007c02c014), (38,0x1c407c83c81c209103f81f40b4020), (55,0x1c407c83c815c09103f81f40b4020), (62,0x38817e03f81e809e02f015008003e016), (68,0xeac6af0e205f81f20f2070027413209204881fc0fa06c030016809e04d02480a404801f), (128,0x3880f907903c419e09d04c824812204e), (155,0x10007c83c81e20d006783341600a2), (159,0x2000f907903c41d00d006782b4144091), (162,0x38810007f03e41e40f107082bc13a09204881f40f405a02b0100032015), (168,0x1a1c38817e08003e41e40f106701fc0fa07502f01680ac02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a90058c0334016307350058c11c40163075b0058c09ac016300690348401360056004d81558013602da004d84308013602d6004d80b380136001e004d821b8013602d2004d821e80136041e004d82ca80136111e004d840e801360af6004d82bf801360882004d8014801360cde004d82c6801360252004d8242801360c4a004d82c7801360b16004d82c480136073a004d8026802c603d200b180e3802c612ca00b181fb802c608fe00b18058802ee101200bb8403802ee098200bb8078802ee08c600bb805b802ee079600bb83f3802ee026200bb82e2802ee0ece00bb8138802ee08d200bb814d802ee11720406805bc163c016f058b005bc07a4016f0863005bc067c016f0185005bc19dc016f06fd005bc1c04016f06e7005bc1bac016f04c5005bc063c0a9500b182c4802c6005600b180b3802c602da00b18155802c610c200b180b4802c6087a00b182c7802c60b1600b180f4802c612ca00b181fb802c608fe00b180e3802c60b1a00b18094802c6014e00b18242802c60c4a00b18093802c6016200b781e5802de133600b78016802de01fa00b78013802de012600b7804f802de0a7a00b78046802de0aae00b7814e802de04e600b7813b81c2a016305890058c00ac016301670058c05b4016302ab0058c2184016301690058c10f40163058f0058c162c016301e90058c2594016303f70058c11fc016301c70058c05ac016304370058c083c0163066f0058c1634016304850058c1894016309770058c067c016301850058c116c016300230058c042c016306fd0058c1c04016304070058c09840163025f0058c11a40163093f03a2401360056004d80b38013602da004d8007801360556004d843080136073a004d82ca80136111e004d8331801360b02004d82be801360b7a004d82b98013602d2004d821e80136103a004d82bd801360afe004d8014801360b1a004d8094801360b12004d805380136090a004d8312801360b1e004d820a80136009a00b181e5802c6005a00b18058802de101200b78260802de01e200b78231802de0fce00b7804e802de026200b782f0802de134a00b782ab802de0ece00b78276802de03a600b7813b802de053600b78496802de08fe09728058c00ac0163016d0058c0aac016308610058c059c016303cb0058c1054016305950058c223c016306630058c16040163057d0058c16f4016301690058c10f40163058d0058c04a4016305890058c029c016304850058c049c0163099b0058c03f4016301230058c027c0163053d0058c03cc016309a50058c0a74016307a5021340136001e004d80158013602ce004d80b6801360556004d843080136082a004d81ce8013602d6004d821b8013602d2004d821e80136041e004d82ca80136111e004d840e801360af6004d82bf801360882004d8014801360cde004d82c6801360252004d82c480136014e004d824280136054e004d82c7801360b16004d80f58013612ee004d80cf8013608b6004d8026802c6084e00b18079802c6011200b18217802c600de00b18404802c6100e00b18260802c60cee00b18398802c60df200b18388802c6051200b180cb802c613ea00b1801c802c6025e00b183e3802c60e7e00b1806881d9a0113019f0044c061c011302270044c1b9c011307310044c1be4011301970044c140c0e21006f808e80042009b002b0026c0aac009b016d0026c2184009b016b0026c059c009b000f0026c10dc009b019f0026c1054009b01690026c10f4009b020f0026c00a4009b066f0026c1634009b01290026c1624009b00a70026c013400df02870037c049c00df09af0037c1cc400df028f0037c089c00df053d0037c0474085d004d8015801360556004d80b68013610c2004d80b58013602ce004d800780136086e004d80cf801360b16004d82c78013603d6004d82ca80136111e004d8331801360b02004d82be801360b7a004d80b480136087a004d810780136103a004d82bd801360afe004d8220801360cde004d82c6801360252004d82c480136014e004d8242801361012004d8403801360cee004d8398801360df2004d84d7801360a16004d829b8013604d6004d80f28013603c6004d83f2801360f46004d804e80136135205568008c049c002300fb029e4003e0056000f80b68003e0556000f84308003e103a000f82bd8003e0afe000f83038003e0052000f83378003e02d6000f80b48003e0b1a000f80948003e0b12000f80538003e090a000f81538003e10c6000f83128003e0b1e000f82c58003e0022000f853c8003e009a000f82da8003e0862000f84a28003e0866000f81a88003e07c6000f81e18003e0b02000f82c88003e0afa000f82de8003e0ae6000f82b78003e0b6e000f82b58003e0b3e000f80378003e03d2000f846b8003e038e000f84b28003e020e000f82008003e019a000f81f88003e0846000f823f8003e08d2000f80448003e0032000f84538003e024e000f807e8003e001e00b1829e802c6085200b1814e802c6040200b1839e802c60d4a00b18379802c60a3a00b180dc81b92003304c1000cc03bc0033045f000cc175c0ecd000f807f8003e08d2000f82c48003e08fe000f82c68003e0252000f80538003e090a000f83128003e024e000f829e8003e053a000f808c8003e022a000f830b8003e0526000f825f8003e001e0019812d8006608ba0019800a8006601760019800281762001f05890007c049c001f001f0007c11fc001f01c70007c163c001f058b0007c07a4001f058d0007c029c001f06250007c0064001f00930007c0234001f02730007c010c001f09d50007c1c2c001f06430007c098c001f02770007c00cc001f000f0058c03240f7d001982c6800660b12001980538006610c600198348800660d120019801980066003206428044c10cc011305910044c29e4011303c30044c162c011304e90044c20740113057b0044c15fc011308630044c163c011303730044c068c011304cd0044c1e7c011308ef0044c106c011300890058c04040851) (ReplayFast.packedGroup 3 0xef000ec040c003b001d005ec107c017b042f005ec1a0c0ffd00bb80d4802ee044200bb839d802ee145e00bb828481c120163002b0058c059c0163016d0058c0aac016308610058c10540163066f0058c29e4016303cb0058c05ac016304370058c06a40163058f0058c13bc016305950058c223c016306630058c16040163057d0058c16f4016301690058c10f40163020f0058c10fc016305930058c20740163057b0058c15fc016306070058c1634016301290058c1624016300a70058c1214016302870058c049c0163006f0058c03f40163007b0058c28bc0163042f0058c14f4016307310058c26dc0163011b0058c045c016306830058c0984016301790058c1994016304d10058c101c0163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d000ec083c003b004d000ec02ec003b0427000ec29e4003b03cb000ec06a4003b026d000ec1654003b088f000ec198c003b0581000ec15f4003b05bd000ec15cc003b056f000ec2074003b057b000ec15fc003b0441000ec00a4003b0589000ec1054003b00b1000ec2024003b0807000ec1304003b09e3000ec1204003b001f000ec117c003b) (ReplayFast.packedGroup 1 0xec003c003b002b000ec05b4003b0167000ec0aac003b0861000ec163c003b066f000ec05ac003b0437000ec05a4003b))))
def a16 : List (Nat × Nat) := [(7,0xe203e41e409103f81f40b4020), (8,0xbf01fc0f406e02b813c07c037), (12,0xfa07a036015409a03c01c00c8048019), (14,0xe203c815c09103f81f40b4020), (38,0xe203c813809103f81f40b4020), (55,0xbf01fc0f405702780f806e02f), (68,0x4001f80e1068033c1980be05d827c138091), (91,0x3880f207083501a00b0057827c124091), (93,0x10007903841a00cd05d8274124091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780438011e0046004784ec8011e10ea004782608173a003b0203000ec085c003b023504804001e131e000780078001e0056000780b68001e05ba0007815c8001e0cde000781828001e10c6000784168001e0aea000782b88001e0b72000782b68001e0b42000784d08001e0afa000782c08001e0cc60007819b8001e0b22000780b48001e066a000785248001e02d6000781558001e0b1a000780948001e0b12000780538001e090a000783128001e064a0007800e8001e10ea000781428001e0982000780788001e08c6000780038011e04de004780168011e0fce0047801f8011e009e004780488011e013a004780988011e0bde004782f08011e0aae004783b38011e063a0047813b8011e00b2004780238026e065e009b845e8026e11d6009b81898026e13a2009b80928026e08fe009b80468026e0b8a009b80128026e08d606428023c163c008f04ed0023c0ccc008f03310023c1a0c008f01fd0023c1634008f04850023c218c008f067b0023c162c008f05890023c1a1c008f089b0023c04dc008f00730023c1bb4008f032d0023c09f4008f03130023c0864008f086d0023c11fc008f08bf0023c2274008f08e70023c0934008f05ed0023c07dc1109000784c78001e0056000780b68001e05ba000782318001e01e2000782608001e064a000784168001e0aea000782b88001e02d20007819a8001e02d6000781998001e0cde000781558001e0b1a000780948001e090a000781538001e10c6000784d68001e140e000781658001e000e004781978011e008e009b818e8026e00a600828023c0cbc008f05890023c1204008f02850023c19dc008f08630023c22f4008f03130023c011c0137032d004dc0384013700b5004dc0024013707c703a44011e0b1e004782768011e0b16004780f58011e09d2004784318011e0cf60047810b8011e046a004781048011e1216004783978011e0e2a004782ad8011e049e004780cb8011e0a260047828d8011e036e01e68003c1624000f098f0003c00ac000f016d0003c05ac000f03330003c26b4000f02cb0003c1204000f02850003c19bc000f08630003c20b4000f05750003c15c4000f0a070003c19dc000f04630003c03c4000f04c10003c0ae4000f03050003c16e4000f056d0003c1684000f01690003c0cd4000f02ab0003c1634000f01290003c029c000f04850003c1894000f058b0003c080c000f06870003c226c000f032d0003c0384000f00470003c0c74000f00630003c002c000f08030003c1d24000f00210003c001c0c85004780708011e0406004781408011e0b12004782408011e08c6004781928011e105a004781828011e0572004782c58011e09d2004784318011e1492004783128011e04f2004781228011e00e6004781898011e13a2004780048011e0e920047801c8011e0f8e004780268011e0e7e004783308011e00420047800d8011e04c20047838f8011e008e009b81988026e0e3a009b80f98026e0546009b81168026e111a0714800dc006c013700c103e2401ce0b1600738274801ce10c6007382c7801ce046e08928026c118c009b00390026c1f1c009b05c90026c1cfc009b077f0026c112c0bf1004780708011e0b12004782408011e08c6004783128011e0f060047801c8011e011e004783e38011e0b92004783bf8011e011a0047805c8011e0896004781388011e008e004d802081772003b002b000ec05b4003b098f000ec003c003b0325000ec0b74003b0169000ec0cd4003b016b000ec0ccc003b0029000ec1634003b0129000ec1624003b00a7000ec1214003b0625000ec049c003b006f000ec0cc4003b01fd000ec0074009b026f0026c00b4009b00fd0026c009c009b099b0026c048c009b053d0026c024c009b009f0026c03cc009b029d0026c1784009b05570026c0cbc009b031d0026c01cc009b08990026c0234009b047f0189400760b12001d809380076050e001d8243800760056001d80b680076131e001d81928007605ba001d815c800760cde001d81828007610c6001d8416800760aea001d82b8800760b72001d82b6800760b42001d80b480076066a001d80b5800760666001d82c6800760252001d805380076090a001d84d680076140e001d816580076044e001d822d800760046001d800e80136065e004d807980136001a004d80268026e117a009b818e8026e00a600828026c20b4009b08630026c2924009b05890026c0c4c009b09d10026c2534009b00010026c00140c85001d822d800760b12001d8240800760056001d80b680076131e001d80b5800760666001d80b480076066a001d80fe80076064a001d815c800760cde001d81828007610c6001d8416800760aea001d82b8800760b72001d82b6800760b42001d84d0800760afa001d82c0800760cc6001d819b800760b22001d8524800760556001d82c6800760252001d805380076090a001d831280076135e001d809b800760e5e001d813e80076116e001d803280076011e001d804d800760c1a001d804680076008e001d84e880076039a001d818e8007600a6001d8359800760fba001d8383800760aae001d82288190a001f00290007c00ac001f01670007c19bc001f016b0007c05b4001f01690007c0aac001f058d0007c04a4001f04850007c1894001f058f0007c162c001f05890007c2184001f081d0007c15ec001f057f0007c1104001f000f000ec1654003b0437000ec10f4003b088f000ec083c003b0663000ec1604003b057d000ec16f4003b0573000ec15bc003b004d000ec09b4003b0a79000ec0f2c003b00bb000ec109c003b001d005ec07a4017b01c7005ec2594017b03f7005ec11fc017b00b1005ec2024017b0807005ec278c017b00bd0064c101c019300cd0064c11a4003100bd8431802f602f208c48058c06a40163058d0058c1624016300a70058c218c0163058f0058c162c016302870058c049c016300fd0058c01ec0163053d0058c26dc0163029d0058c05d4016301770058c14cc0163054d0058c06c40abd) (ReplayFast.packedGroup 3 0x31d0043c005c010f06810043c043c010f04690043c24fc010f00670043c0244010f08670043c021c01370019043a4021e0b120087823f8021e0b1a008780538021e0c4a008780938021e0046008783a28021e0096008c8023c218c008f08c90023c06fc008f087f0085400760b12001d84c780076001e001d80158007602da001d80b480076066a001d8155800760b1e001d82c58007603d2001d84b2800760626001d823f8007610c6001d84d0800760afa001d82c0800760cc6001d8416800760aea001d819b800760b22001d80b5800760666001d8524800760cde001d82c680076090a001d8312800761116001d84448007604fa001d818e8007608d2001d800e8011e065a004780048011e1282))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x335000ec0aac003b058f000ec162c003b0007000ec07a4003b0965000ec0c4c003b047f000ec0b74003b082d000ec15d4003b0571000ec218c003b09a1000ec15f4003b0581000ec05ac003b0333000ec2924003b066f000ec1634003b0129000ec1214003b0625000ec26b4003b0a07000ec0b2c003b045b000ec0074010f032f0043c011c010f) (ReplayFast.packedGroup 0 0x3b0589000ec263c003b000f000ec00ac003b016d000ec05a4003b))))
def a17 : List (Nat × Nat) := [(3,0x3880f9079030015c09c03f81f40b4020), (7,0x7101e409103f81f40b4020), (13,0x8c813c09202f0130058010007), (14,0x3880f9079030013807f03e816804001e), (35,0xe203e41e40f105782b413e092), (38,0x8c81d00b805802a813007803801900b004402000e8048020006), (57,0xe203e41e40f106682b4152092), (88,0x1c40bf03c81c20b0057827412409103f81e80ae01f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x127000ec008c003b094d000ec0234003b061b000ec0004003b0097000ec0294003b069d03214005606820015835f80be2000f000f0003c00ac000f066f0003c05ac000f016d0003c05a4000f02ab0003c263c000f058d0003c04a4000f05890003c029c000f04850003c218c000f06250003c163c000f058b0003c0ae4000f09a10003c0c14000f082d0003c0ccc000f03350003c15f4000f05750003c1604000f05710003c16e4000f056d0003c1684000f0007000ac2564002b090f000ac0bc4002b02cb000ac1204002b001f000ac0074002b01e9000ac235c002b0a03000ac2594002b031d000ac0c4c002b00150019c21d4006704c10019c117c0067093d0019c1754006700010019c0014006706430019c00cc0097005502ab40056131e00158007800560056001580b68005602d20015819a800560556001582c7800560b160015800e8005603d2001584b280056062600158431800560cde001580038005611ae0015818e800561406001580b580056066600158487800560596001584ac8005605e20015815c80056060a00158416800560aea001582b8800560b72001582b6800560b42001584d0800560afa001582c0800560cc60015819b800560b2200158014800560b1a00158094800560b120015805380056090a001580938005601fa0015829e80056053a0015803c8005604fa0015844580056065e0015808780056011e0015800a8012e129a004b80048012e065a004b8104821aa002b027d000ac163c002b058b000ac07a4002b0589000ac007c002b0481000ac09cc002b004b000ac01f4002b070b000ac1d14002b00150032c09dc00cb006503ad4023e0b12008f80938023e003e008f82408023e0b1e008f82778023e0b1a008f80538023e0c4a008f81328023e08ba008f803e8023e011a008f80498023e012e008f83488023e04d6008f804c8023e0ffa008f813081d6a00fb058f003ec162c00fb01e9003ec163400fb0589003ec09cc00fb0043003ec157c00fb070b003ec190c00fb0263003ec09dc00fb0033003ec197c00fb009f02ab401e60b120079800f801e609020079803c801f608ba007d80028250200f3058d003cc04a400f30589003cc029c00f30485003cc189400f30077003cc023400f30093003cc025400f30097003cc029400f306d1003cc1d6400f3069d003cc11340c85007782c6801de0252007782c4801de014e00778258801de008600778359801de0c8600778019801de00aa0610800ec1624003b000f000ec00ac003b016d000ec263c003b016b000ec0ccc003b0007000ec2564003b02f1000ec218c003b066f000ec243c003b02cb000ec007c003b0481000ec0ae4003b0305000ec20b4003b0575000ec15c4003b05b9000ec15b4003b05a1000ec2684003b057d000ec1604003b0663000ec0cdc003b0591000ec05a4003b0335000ec00a4003b02ab000ec1634003b0129000ec1214003b0625000ec0c94003b001d003bc0c7400ef0053003bc01f400ef0331003bc07f400ef005f003bc21d400ef0285003bc130400ef045f003bc1a0c00ef0855003bc0a2400ef080b003bc00f400ef0079003bc023c00ef05c9003bc11bc13d1005f82c48017e003e005f82408017e0b1a005f80948017e014e005f82428017e0c4a005f80938017e01fa005f829e8017e0236005f808b8017e0c2e005f825f8017e00be00778238801de0da200778342801de00ee009b822e8026e0ba6008c800ec00ac003b016d000ec263c003b000f000ec0c94003b0589000ec05ac003b0333000ec001c003b0959000ec0bc4003b0863000ec19bc003b090f000ec0b2c003b001f000ec1204003b09a1000ec15f4003b0581000ec05a4003b0335000ec20b4003b058b000ec13a4003b0a49000ec00a4003b02ab000ec1634003b0129000ec029c003b02a9000ec0a9c003b001d004dc21d401370285004dc13040137045f004dc01b40137032f004dc22f4013700ef004dc040c013709d1004dc0cb401370217004dc08d401370209004dc234c013707b3004dc1e2401370715004dc0cc40137029d004dc09f4013702a30314401b604f2006d8192801b60b12006d84ac801b605e2006d8431801b60cde006d8487801b60596006d800f801b60902006d8136801b60572006d8182801b6105a006d82ba801b60ae2006d82dc801b60ada006d82d0801b61492006d82c6801b6014e006d82c7801b60442006d8039801b6048a006d80be801b60626006d84e8801b60f1a006d813e801b60c36006d8342801b60c3e006d80a4801b6028e067c800ec0c94003b0863000ec2684003b057d000ec1604003b0663000ec0cdc003b0591000ec20b4003b0a49000ec1634003b0589000ec029c003b0625000ec049c003b006f000ec03f4003b0331000ec14f4003b01fd000ec0a74003b011b000ec045c003b07b3000ec185c003b0297000ec2234003b0237000ec08fc003b0313000ec2744003b05e7000ec11b4003b027d02fe4001e131e000780158001e02da000780078001e0572000783378001e060a000784318001e105a000782ba8001e0ae2000782dc8001e0ada000782d08001e1342000782be8001e0b02000783318001e066e000782c88001e02d20007819a8001e02d6000781998001e0052000781558001e0b1a000780948001e090a000782c78001e0b16000782c48001e05ba000780038007603d2001d84b2800760626001d823f80076003a006d8137801b6010e006d818e801b608d2006d8034801b610ea006d80368026e004e009b81978026e04fa088a8034c163400d304850034c189400d304c10034c118c00d305c503f34009e08d2002782c68009e005a002781378009e0b120027823f8009e014e002783128009e024e00278013801a613360069801f801a600d2009b80498026e013e009b83d58026e011a009b834e8026e008606428043c163c010f058b0043c07a4010f08630043c2314010f01b50043c2324010f08cb0043c2224010f01bf0043c192c010f067f0043c132c0c9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1ed000ec07bc003b083d000ec218c003b098f000ec003c003b0a49000ec15bc003b0573000ec15dc003b057b000ec15fc003b0607000ec19bc003b016b000ec05a4003b058d000ec04a4003b0589000ec029c003b0485000ec1894003b0015000ec2934003b01d5000ec008c003b0307000ec16d4003b0945000ec0d0c003b02bd000ec0bdc003b0327000ec0c7c003b0315000ec1604003b0591000ec066c003b0799000ec014c003b047f000ec0104003b0469000ec15f4003b02e1000ec0b3c003b0579000ec116c003b0575000ec15c4003b05b9000ec15b4003b05a1000ec0074006708a70019c1304006700f10019c175c006705d10019c1d9c006708d103594008e000e002382c78008e09d6002382c58008e09d2002380158008e02da002381558008e0c4e002380f78008e131e002380b48008e02d6002380078008e002a002380ea8008e149a0023841e8008e0cde002382c68008e0252002382c48008e014e002382428008e10c6002383128008e0d7e002384258008e0d720023816a8008e140e002381778008e05f6002381598008e05d2002384ee8008e05da002385028008e05d6002381618008e0ae2002382c88008e1032002380298008e08fe0023822d8008e0aea002382b68008e0af2002382d08008e0afa002382c08008e0cc60023800e8008e10ea002382608008e01e2002382eb8008e0ba2002383b38008e11a206b2800ec1624003b047f000ec1634003b00a7000ec1894003b) (ReplayFast.packedGroup 1 0xec163c003b0007000ec13ac003b058b000ec13a4003b0627000ec00ac003b016d000ec0aac003b))))
def a18 : List (Nat × Nat) := [(3,0xe203e41e40c003f81f40b4020), (10,0x7c83c01820be05e02e0120070030010003c010), (14,0x1c407c83c815c07f03e816804001e), (19,0x2aa07100fe07a02b80f006002d014808003e01d), (47,0x1d58e065540e205f815809e03f81f40ae02f016808003e019), (52,0xe201f40aa038012008003e01d), (54,0xe203e41e40f107083341800ae056827412008103f8100040010), (59,0xeac7032aa07100fe07d03780c005a029013809003e004), (60,0x756381955038809e03f81f40ec06f02f00c005a029012008003e019), (62,0xaa81c407702c015e07a01f00f0052027010007c032004), (67,0x1c407c83c81e20af0568270124090)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf82e28003e0542000f825f8003e0e32000f849b8003e0cca000f80ef8003e1082000f808d8003e141e053c8003c04c4000f04790003c239c000f0181049640016009e000582c58001609d200058312800160b12000582e28001611060005815080016052e06f08000c00ac000301670000c05ac0003016d0000c05a4000302ab0000c263c000308630000c163c0003058b0000c16240003000f0000c29240003056f0000c15cc000305770000c15ec0003057f0000c0004000b05950002c0d34000b03470002c0cec000b088f0002c2114000b06b50002c211c000b080d0002c189c000b04e30002c20f4000b01d50002c0744000b02ff0002c0b9c000b077d0002c0c64000b03230002c0b4c000b047f0002c11a4000b00610002c01a410110001843180006131e00018007800061492000182b7800060ae6000182bb800060af6000182bf800060052000180158000602d6000180b68000602d200018155800060b1a00018094800060b1200018053800060b1e000182c58000609d200018003800060c4e0001827580006107a000180f780006000200058408800160f2e000580dd800160692000581a08001614a20005800a80016062e00058190800160b2200058425800160d72000583588001608fe000582348001605a2000581718001600d200058404800161256000580938001600aa053c8000c163c000300070000c13ac0003058b0000c13a40003002b0000c05b4000302ab0000c189c000301ef0000c20f4000308630000c263c0003000f0000c29240003056f0000c15cc000305770000c15ec0003057f0000c181c000300290000c19bc0003016b0000c05a4000305890000c00740003026f0000c0014000303070000c16d4000303410000c2514000303430000c0af4000303270000c2934000301d50000c1604000305910000c0c7c000303150000c15f40003047f0000c11a4000300410000c15e4000305750000c15c4000305b90000c15b4000305a10000c008c000309e10000c2134000302cf0000c007c0003005f0000c203c000309470000c186c0003000103214008e08d2002382c48008e08fe002380158008e02d6002382c68008e0252002382428008e004e002380348229a000b001d0002c163c000b00070002c13ac000b058b0002c13a4000b002b0002c05b4000b02ab0002c189c000b01ef0002c20f4000b000f0002c00a4000b066f0002c05a4000b098f0002c1634000b05890002c029c000b04850002c218c000b084b0002c1ae4000b00230002c2934000b01d50002c00cc000b004b0002c0014005b03010016c0b5c005b08310016c0c44005b02b50016c00b400cb05b90032c014c00cb05e10032c15b400cb05f10032c027c00cb00a30032c029400cb05a104f440016005200058007800160b16000582748001600560005800380016107a0005800e8001602da00058425800160b1e00058313800160d720005801180016149a00058275800160556000580f78001603aa000584c78001602d2000583378001600660005802580016000a00658032801e605620079841b8168200cb00290032c003c00cb058b0032c13a400cb002b0032c001c00cb083d0032c007400cb016d0032c212c00cb058f0032c189c00cb06b90032c008c00cb0a4d0032c13ac00cb02ab0032c07bc00cb01d50032c263c00cb01690032c19bc00cb00330032c012c00cb04690032c018400cb05890032c007c00cb04810032c218c00cb0a490032c15bc00cb05730032c15dc00cb057b0032c15fc00cb058d0032c029c00cb04850032c189400cb045b0032c01a400cb08750032c202400cb05810032c250c00cb057d0032c002400cb05790032c165c00cb05c30032c085c00cb02350032c178400cb06f10032c0a840ba900058030800160b120005800f8001609020005843180016131e00058007800161492000582b7800160b1a0005805380016000a0065816d8019600a60065802080196101e0065830d801960c8600658342801960002006583a68019600fe07e28002c11a4000b05890002c007c000b04810002c15cc000b05770002c15ec000b057f0002c116c000b00690002c21d4000b08090002c1604000b09430002c15f4000b00010002c001400cb05790032c190c00cb080f02e14018604de00618007801860052006184c7801860b1a00618094801860b120061805380186090a0061824680186024e0061807e801860b220061829e8018600aa0061816b80186023e0310802ac123c00ab0589002ac120400ab026f002ac00ac00ab066f002ac263c00ab058d002ac121400ab0625002ac11a400ab00550030c168400c308370030c116c00c3099b0030c00fc00c305cb0030c04b40f79005582348015601fa005582c480156024e0055813780156131e005582c6801560252005582428015610c6005580138015600f2005584f0801560cc6005582b8801560b02005582ba801560afa05788025c16240097001f0025c12040097026f0025c218c0097098f0025c29240097002b0025c19bc0097058d0025c04a4009700a70025c1214009702d90025c0c3c009705c10025c0adc009703030025c0c6c009708330025c00b4009700410025c15d40097011f0025c16e40097061b0025c15e40097056d0025c15f4009705a10025c1604009706850025c21d4009700f103c8400ce0b1e00338313800ce0b1600338274800ce0d7200338425800ce04de003384cf800ce0b1a003382c4800ce014e00338242800ce00c20033840b800ce055e0033841a800ce059200338163800ce058a00338050800ce0146003382d0800ce00a6003383ee800ce00820033834281d320047026f0011c218c0047098f0011c003c00470a490011c15bc004705730011c15dc0047057b0011c15fc004700290011c00ac0047066f0011c05a4004702bf0011c2944004703090011c0ca4004702d10011c0b8c004706b10011c198c004701210011c1604004705a10011c15f40047056d0011c15e4004705b90011c15d40ae1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6e3000ac091c002b0525000ac1374002b0261000ac214c002b0251000ac0764002b09b5000ac079c002b035b000ac0dbc002b0371000ac09ac002b00ed000ac03dc002b00c7000ac1f0c0e95000f80008003e0516000f80158003e0cde000f82ac8003e02da000f81558003e10c2000f840e8003e0af6000f82bf8003e0c0e000f82c58003e09d2000f82448003e02d2000f82c68003e0252000f82c48003e014e000f82428003e10c6000f83128003e0b1e000f81e28003e12f6000f82098003e03d6000f853c8003e1212000f83588003e072e000f81ba8003e01da000f82408003e11fa000f848e8003e08b6000f801c8003e029e000f813b8003e00a6000f802d8003e0806000f82768003e000e) (ReplayFast.packedGroup 2 0xac083c002b0001000ac0a2c002b002b000ac19bc002b0559000ac0aac002b016d000ac2184002b058b000ac13a4002b058d000ac04a4002b02a9000ac1214002b0863000ac19ec002b058f000ac1624002b04ed000ac28a4002b01d3000ac00bc002b0789000ac092c002b088d000ac08c4002b06d9000ac1b7c002b))))
def a19 : List (Nat × Nat) := [(0,0x3880f203f81f40b4020), (2,0xe204742000f906c00f007003001780a4048014), (3,0x11d05e02b415409103e81e80b803c01c00c804a014), (7,0x7101f20f2078038415c09103f81f404001e), (10,0xe203e41e40f107082b413809103f81f4040018), (25,0x38810007c83841820ae05602a012409003f81f40e0040018007c030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380f48008e0046002d8218800b60786002d80e3800b612ca002d853c800b6030a002d8023800b614c2002d81f8800b6072a002d8200800b60902002d847e800b6123a002d822d800b608d2002d80a7800b604ee002d802b800b60b8a002d8352800b60c9e002d8150800b6097e002d8214800b6053a002d8540800b601ee053c8011c163c0047058b0011c003c004701e90011c00ac0047016d0011c0aac004708610011c20b4004705750011c13a4004700010011c0a2c0047066f0011c05ac004701690011c1634004701290011c0aa4004704850011c0a9c004708630011c19ec004705890011c1564004700230016c09b4005b0a790016c06a4005b003b0016c29c4005b09ed0016c21cc005b03c50016c29d4005b09f90016c1b3c005b08f30016c26c4005b00eb0016c1204005b005d0016c1704005b020f0016c071c005b09650016c27dc005b02a10016c14b4005b07950016c050c005b02510016c043c005b07890016c0eb4005b07670016c0ef4005b01e10016c0a5c005b01350016c0024005b027303b04008e0002002381458008e0056002383378008e0ab2002382c78008e0b16002380078008e03d2002382748008e0556002384318008e0cf6002382c48008e0046002d8107800b6038e002d83c4800b6111a002d8124800b60372002d82f3800b60e16002d8327800b60a42002d80ee800b6030a002d80c1800b610a6002d83c9800b609b201e68011c00040047028b0011c00ac0047066f0011c15640047058f0011c162c0047000f0011c07a4004702ab0011c05b4004708610011c13a40047016b0011c05a40047058d0011c04a4004705890011c029c004704850011c218c004703c50011c25ec004703970011c2424004700c30011c0614004706b10011c03b4004703750011c1094004706630011c1204004708fd0011c24740047045b0011c019c004701310011c09dc004700230016c100c005b00cd0016c005c005b07670016c11e4005b02a10016c1d5c005b07190016c09f4005b01dd03864008e0b1e002382c58008e03d2002382748008e0b1a002382428008e0c4a002382c48008e09da002380de8008e125a002383868008e0542002380ee81c62001f002b0007c05b4001f02ab0007c2184001f081d0007c15ec001f057f0007c181c001f058b0007c13a4001f00010007c1244001f05910007c0a2c001f066f0007c05ac001f01690007c1634001f01290007c1624001f00a70007c0aa4001f04850007c0a9c001f08630007c1894001f058f0007c003c004705b50011c10c4004709450011c0f0c004704110011c160400470a790011c29840047057d0011c0e54004704810011c16f4004700ed0011c23f40047091d0011c116c004709a90011c053c004702770011c016c004704ed0011c074c0047079b0011c24b4004702a10011c12fc00470a810011c21f40047011b0011c1e14004704290011c0804004705e900174003e0056000f80b68003e0556000f84308003e105a000f82ba8003e0b16000f82748003e0002000f81458003e0cde000f80b58003e02d2000f82c68003e0b12000f80538003e0552000f81538003e10c6000f82c78003e0ab2000f80078008e0046002d8240800b6005a004b853c8012e0352004b801d8012e10e6004b853a8012e076a004b84798012e1362004b85398012e09ba004b81288012e0e2a004b814b8012e111a004b811b8012e0b7e004b801c8012e0762004b80408199a007301d3034a400b60b12002d8011800b60902002d8007800b6041e002d8000800b60516002d8015800b60cde002d82ac800b602da002d8155800b610c2002d8416800b60aea002d82b8800b60b16002d8274800b60922002d80b5800b60b1a002d8094800b6014e002d8154800b6054e002d8431800b60b1e002d8016800e602220039801b800e6121a003981c5800e614c6003982be800e603d6003980cf800e6018600398508800e601120039807b800e6023a003982c0800e611aa0039807a800e6104e00398388800e60cc600398415800e6070a003984e8800e6018e00398296800e611c200398004800e601ba00398378800e6054600398446800e604620039829e800e60532003980a9800e602be003982ae800e601b60039805f821f2005b05890016c008c005b04810016c003c005b020f0016c00ac005b02ab0016c05b4005b08610016c0004005b028b0016c19bc005b016b0016c1634005b01290016c029c005b04850016c0a9c005b058f0016c162c005b00ed0016c00c4005b08fd0016c2474005b045b0016c09dc005b00290016c26a4005b05bd0016c15f4005b002d001cc014c007303b5001cc07ac007300c3001cc2a0c00730089001cc209c0073028f001cc20a4007300c703e1400b6041e002d8430800b60516002d82c7800b60b16002d81d8800b603d6002d8061800b61506002d8044800b607fa002d8147800b607fe002d806381f0a0053014f0014c083c0053028b0014c1564005308610014c20740053057b0014c15fc005306070014c162c005304e90014c1244005305910014c1634005301290014c1624005300a70014c1214005308630014c18940053058f0014c13b4005301d30014c00bc0053079b0014c1e240053092d0014c0a740053051f0014c17a40053051b0014c0a84005304bf0014c0a6400530a810014c14f4005307850014c0a3c00530a8301e04008e0056002381558008e02da002384308008e0cde002380b58008e004600298136800a614f209ec8011c003c0047058b0011c13a40047002b0011c19bc004702ab0011c0aa4004702a70011c218c0047058f0011c008c005309090014c044c0255002380158008e02da002383378008e0556002384308008e001e0023800a8008e003a002384168008e0aea002382b88008e0002002380b58008e0b1a002380948008e090a002384318008e12aa002381ad8008e06d6002380618008e01da002380298008e0106036e800ec218c003b058f000ec162c003b03b1000ec242406d1) (ReplayFast.packedGroup 4 0xb098f0002c00ac000b02ab0002c05a4000b016d0002c162c000b04e90002c003c000b00230002c26b4000b00010002c0a2c000b066f0002c1564000b04910002c1644000b04930002c1634000b01290002c1624000b00a70002c1214000b08630002c1894000b058f0002c2684000b03050002c20b4000b02f10002c0c94000b02cb0002c15f4000b05750002c2564000b04810002c1604000b05710002c0b74000b06630002c16e4000b00ed0002c23f4000b091d0002c116c000b056d0002c013c000b02770002c014c000b00590002c016c000b05a10002c0c74000b04ed0002c00140043092d0010c11e4004302a10010c12fc004306f10010c185c004302970010c08d4004302370010c01240043032d0010c0c4c0043000903b040016012200058431800161342000582be800160b0200058331800160b1200058240800160b1a000580538001604fa000580e6800160626000580028008608da00218235800860c2e00218321800860042060c8011c163c004703350011c0be4004706270011c13ac004701a100f64003e0b16000f82748003e0002000f82488003e0b22000f81458003e0056000f83378003e02d6000f80b68003e02d2000f81558003e0b1a000f80948003e0b12000f80538003e0552000f82428003e054e000f83128003e0b1e000f84308003e103a000f82bd8003e0afe000f83038003e001e))
def a20 : List (Nat × Nat) := [(2,0x3880f907903841800ae03f81f404001e), (7,0xe203e41e409103f81f404001e), (14,0x7101f20f2070830015809202000b003c018), (17,0x3881000780384170090038010003c010), (20,0xe204742000f907903c41c20ad055024812207f03e81800b805b02000e003c014), (28,0x1e20eb05d82b4148091)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8208800b6005a004581b98011609020045841f8011612460045800f801160126004580998011613520045802d801160c1a00458514801160c2e0045821180116097e004580868011601d607668016c1634005b04850016c04a4005b00050016c0004005b00f90016c00d4005b002b0016c05b4005b02ab0016c2184005b00150016c05ac005b04110016c008c005b08630016c1224005b066f0016c249c005b058b0016c13a4005b028b0016c1624005b00a70016c163c005b08a50016c2144005b002d0022c068c008b04cd0022c26cc008b06ef0022c1e7c008b016f0299400b60822002d8137800b6072a002d8300800b6004204228011c1634004705890011c029c0047058b0011c00fc0047009d0011c053c004705430011c1d44004705570011c022c00470075029e4008601da002183a5800860fbe002182238008608f600218342800860ea200218099800860f820021806781d9a002b058d000ac0004002b0005000ac00d4002b00f9000ac09bc002b058b000ac13a4002b028b000ac00ac002b066f000ac0aac002b0129000ac1624002b00a7000ac1214002b0863000ac19ec002b058f000ac1564002b00150010c07a4004300210011c083c004701c70011c1e240047088d0011c0924004701b90011c179c0047070b0011c193c0047029b0011c1484004701dd0011c098c004701830011c214c004707510011c1364004702a10011c04cc004701e70011c1d9c004707930011c0a34004701a903674008600560021800080086051600218007800860cde002182ac800860556002180b68008610c2002182c680086000a0021801a8008601f2002180b4800860252002182c78008606ea0021841f80086007e0021847e80086072e002180d4800860076002182128008601d6002183e080086018e002182158008603fe00218476800860df20021810f81a0a002b0001000ac0a2c002b002b000ac19bc002b0559000ac0aac002b016d000ac2184002b058d000ac0014002b0035000ac03e4002b026f000ac162c002b04e9000ac04a4002b02a9000ac1214002b02a7000ac218c002b058f000ac1624002b0021000ac0054004704810011c20fc004709230011c007c0047003f0011c00f4004700510011c024c004701330011c23f4004700230016c06a4005b003b0016c1b3c005b08f30016c26c4005b028d0016c0944005b07c10016c1c54005b08530016c2234005b04dd0016c00e4005b09a90016c16f4005b057d0016c209c005b00c704144008e0056002381558008e02da002384308008e0002002382488008e0b22002381458008e0cde002380b58008e02d2002382c68008e0252002382c48008e014e002381548008e090a002381c58008e006e002385378008e00a6002383068008e0afa002381c48008e0b02002385148008e0cc6002384138008e01d60023847581d9a002b0021000ac00ac002b0001000ac0a2c002b000f000ac19bc002b0559000ac0aac002b016d000ac2184002b058d000ac0014002b0035000ac03e4002b026f000ac04a4002b0589000ac029c002b02a7000ac218c002b058f000ac0dac002b0917000ac15bc002b0573000ac16f4002b057d000ac0054004701a90011c00ec004706cf0011c23cc004708270011c0a34004708290011c17bc004700c703e04005610c6001580158005600020015814580056001e0015848b800560cde001580b68005605560015843080056115e00158416800560aea001582c680056000a0015801a8005601f2001582c480056014e0015824280056002a002381ad8008e0b82002382f08008e013a0023804f8008e0f560023834281d420043002b0010c00040043028b0010c003c0043016d0010c0aac004308610010c20740043057b0010c15fc004306070010c00140043066f0010c05a40043058d0010c04a4004305890010c029c004304850010c218c0043058f0010c25ec004304130010c1ac4004306630010c16040043057d0010c16f4004305730010c15bc004309170010c12040043083f0010c248c0043001f0010c00fc004300930010c04cc0043005b0010c1834004308fd0010c1994004301110010c12fc0043003b0010c1094004300eb0010c04340ecd000f83378003e0ab2000f82c58003e09d2000f81558003e035a000f80078008609be00218267800860e320021812881402001f066f0007c1564001f058b0007c13a4001f02ab0007c1624001f068d0007c282c001f01df0470400160b1600058274800160056000580b58001602da000580b4800160556000584c7800160b1e0005800780016000a002180f4800860042002381998008e0682002382758008e038a01ee8010c163c0043058b0010c0014004301e90010c003c004304e90010c0004004304910010c16440043028b0010c00ac0043066f0010c05b4004301690010c0aac0043098f0010c1634004301290010c1624004300a70010c1214004308630010c1894004305590010c26b4004300230010c2114004309650010c2684004302f10010c0b2c004303130010c15f4004309590010c011c004304810010c1604004302dd0010c0c74004306630010c23f40043091d0010c116c004304690010c013c004300570010c1714004302a10010c12fc004306f10010c185c004302970010c08d4004300450010c1d8400430009019640016001e000582c58001609d200058000800160056000580b58001602da000580b4800160556000584c7800160b1a00058094800160b120005805380016090a000582c780016000a002181998008606820021817b80086064e002183138008609d6002180f680086149a002180cd800860f320021818f8008605c2002181678008600a6091c8002c003c000b058b0002c13a4000b00010002c00ac000b016d0002c05a4000b02ab0002c263c000b058d0002c04a4000b05890002c029c000b04850002c26b4000b00230002c00140043080d0010c2934004308470010c0bb4004302d50010c0bbc004302c30010c014c1239) (ReplayFast.packedGroup 4 0x382ba8000e0ae2000382dc8000e0ada000382d08000e02d20003819a8000e0516000382ac8000e1492000382c48000e014e0003833d8000e0b1e000382c58000e01da000380108000e0e96000383de8000e065e000382238000e08e60003823b8000e113a000383428000e052e0003811a8000e046e000383a88000e065a000381898000e13a2000380288000e013e000383e08000e0ec2000383f98000e0aae0003822b8000e000605f8800ac1634002b0001000ac0014002b0035000ac03e4002b028b000ac00ac002b066f000ac05ac002b016d000ac05a4002b02ab000ac04a4002b0589000ac029c002b0485000ac218c002b0861000ac0054005b04310016c00b4008b01070022c108c008b00eb0022c0124008b0045002ac0e5400ab004b002ac0dcc00ab083f002ac248c00ab07c1002ac09dc00ab00c7002ac1a940851004b82c58012e09d2004b84318012e0b1e004b84528012e0346004b82668012e1366004b83778012e0f3e004b80b7814ca008b004503a5401260b1a0049804e801260f86004982ab80126018e0049813b801260d4a04288022c218c008b02610022c005c008b08c50200400b60056002d80b6800b60556002d8430800b602d6002d800a800b6128a002d82c0800b60afa002d82de800b602d2002d8218800b6103a002d82bd800b60afe002d8303800b60b6a002d8002800b60002002d8248800b60b22002d8337800b60b1a002d8094800b60b12002d8053800b6090a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x380948000e000a000380008000e01f20003801a8000e0056000380b68000e131e0003800a8000e064a000380118000e0926000383378000e060a000384318000e105a) (ReplayFast.packedGroup 0 0x382c68000e090a))))
def a21 : List (Nat × Nat) := [(1,0x3880f907903841800ae03f81f404001d), (2,0x7101f20f203f81f404001e), (7,0xe203e41e40e106d0264122081), (10,0x7101f20f204881fc0fa020), (16,0xaa811c03e81e80bc05b02680f807802f010007c03a01a), (17,0x38811d03f81e80bc03c017808003e01a), (37,0xe203e41e40da04e8264124091)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9823480026008200098308800260bea0009808d81aca000700150001c00140007058b0001c13a4000700010001c00ac0007016d0001c05a4000702ab0001c263c0007058f0001c1634000700030004c189c001304eb0004c07bc0013084b0004c203400130009000bc0714002f02d1000bc0b8c002f083f000bc00fc11f9000980158002602da0009815580026101a00098425800260b1e00098275800260b1600098274800260c4e000980f780026107a00098137800260cde000980b480026131e000982c680026025200098242800260012001785268005e03aa001780ce8005e00660017841f8005e007e08fc8004c1634001300350004c03e40013002b0004c05a40013098f0004c04a4001304850004c0ca4001302d10004c0b8c00130023047e4000e0002000381458000e0056000383378000e0ab20003800a8000e000a000382c58000e09d2000380b68000e02d2000381558000e131e000382c68000e0252000382428000e10c6000382c78000e0b120003819a8000e0006000980f48002612ca000981898002608fe0009800b80026121e0009846b8002605960009818e80026107e0009800f80026007a000980998002600120025819780096021e00258012800b601d607668012c11ec004b02a10012c1e0c004b06f10012c08d40659000982c48002606260009823f8002610c60009833d800260b1e000982c58002611160009844e8002604fa0009814b80026046a00098305800260012032c800bc263c002f0015000bc00ac002f016d000bc05a4002f0335000bc0aac002f058f000bc162c002f0003000bc07a4002f0965000bc0c4c002f058d000bc0004002f0005000bc00d4002f00f9000bc13a4002f028b000bc19bc002f0129000bc1624002f00a7000bc1214002f067b000bc0b74002f0087000bc03b4002f031d000bc002c002f00170012c00fc004b009d0012c053c004b07c30012c150c004b07510012c155c004b027f0012c022c004b02630012c09dc004b053d0012c0a74004b00d90012c1934004b064f0012c0cc4004b01dd0012c07f4004b08e104434005e08d2001782c48005e08fe001782498005e060a001784318005e105a001782ba8005e0ae2001782dc8005e0ada001782d08005e0516001782ac8005e0b1a0017801a8005e0cf6001782c78005e0b16001783a58005e0f560017800b800960c860025819780096004a002d8021800b61116002d844e800b60fda002d813e800b6052e002d802881d7a000708630001c263c0007002b0001c05b4000700150001c26840007057d0001c1604000706630001c05a4000703350001c0014000700010001c1244000705910001c19bc0007058d0001c04a4000705890001c029c000704850001c0c94000700030016c0b74005b090f0016c0b2c005b04810016c20fc005b09230016c007c005b00930016c04cc005b00530016c016c005b060d0016c0c74005b06170016c01b4005b04bf0016c0cbc005b00eb0016c23ac0ecd) (ReplayFast.packedGroup 4 0x158245800560912001582c480056014e001582c58005601da0015847e800560f7a00158010800560dae001581bd8005604ca0015821380056035a001584b4800560d1a00158367800560df20015810e81e52000b002b0002c05b4000b01670002c000c000b01690002c0aac000b08610002c10f4000b020f0002c1654000b088f0002c198c000b05810002c15f4000b05bd0002c0004000b066f0002c1634000b01290002c1624000b00a70002c1214000b02a70002c218c000b058f0002c162c000b01eb0002c29e4000b09770002c067c000b039d0002c1204000b00ed0002c00c4000b08fd0002c2474000b004f0002c09dc000b0005000ac0024002b0407000ac26a4002b01c7000ac2594002b0185000ac0414002b03f7000ac1c04002b070d000ac0a5c002b0469000ac097c002b027303b04002609da07a28002c2074000b057b0002c1654000b088f0002c1224000b04270002c0224000b042f0002c283c000b00c703e14000e0002000382488000e0b22000380158000e02d6000380b68000e02d2000381558000e131e000382c68000e0252000382c48000e014e000382428000e10c6000382c78000e0b16000382748000e000a0003801a8000e002a000385248000e0ade000382b98000e0aee000382bd8000e0afe000383038000e0006000982da800260666000981a0800260c4e0009827580026107a000980f7800261022000985268002603aa0009819380026063e0009818a8002600a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1584308005602ce0015800180056000a001581e58005600020015807c80056006a00158011800560926001583378005607ca00158431800560b2a00158447800560cc6001582c0800560afa001582de800560ae6001582b7800560b6e001582b5800560b3e0015840e800560af6001582bf8005602d20015821e80056041e00158145800560d9a) (ReplayFast.packedGroup 1 0x2f07c1000bc074c002f0179000bc031c002f06fd000bc18c4002f042f000bc13540bc9001582c680056090a00158094800560056001580b6800560556))))
def a22 : List (Nat × Nat) := [(1,0x3880f907901fc0fa020), (2,0xe203c81c209f04881fc0fa020), (4,0x1e20cd05d82b4154091), (10,0x1c4079038412207f03e80bc04001d), (11,0x11f07c03c41a00c005e02b41540a2050027412409103d01e00bc05c02d813408001a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1354 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1354 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1354 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1354 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1354 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1354 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1354 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1354 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1354 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1354 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1354 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1354 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1354 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1354 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1354 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1354 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1354 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1354 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1354 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1354 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1354 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1354 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1354 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1354 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1354 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1354 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1354 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1354 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1354 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1354 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1354 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1354 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1354 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1354 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1354 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1354 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1354 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1354 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1354 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1354 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1354 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1354 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1354 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1354 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1354 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1354 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1354 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1354 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1354 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1354 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1354 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1354 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1354 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1354 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1354 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1354 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1354 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1354 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1354 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1354 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1354 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1354 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1354 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1354 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1354 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1354 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1354 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1354 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1354 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1354 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1354 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1354 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1354 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1354 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1354 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1354 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1354 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1354 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1354 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1354 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1354 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1354 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1354 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1354 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1354 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1354 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1354 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1354 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1354 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1354 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1354 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1354 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1354 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1354 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1354 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1354 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1354 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1354 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1354 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1354 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1354 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1354 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1354 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1354 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1354 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1354 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1354 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1354 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1354 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1354 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1354 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1354 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1354 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1354 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1354 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1354 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1354 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1354 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1354 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1354 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1354 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1354 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1354 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1354 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1354 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1354 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1354 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1354 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1354 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1354 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1354 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 37, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1354 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8421) : outRef i%2≠0 → outRef i/2<1354 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8421 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8421 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8421 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8421 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8421 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8421 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8421 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8421 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8421 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8421 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8421 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8421 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8421 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8421 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8421 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8421 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8421 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8421 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8421 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8421 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8421 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 10, newAt (1344+i.val)<8421 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1354) : newAt i<8421 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
