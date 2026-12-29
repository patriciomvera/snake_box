import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2374eb5245c91a493c7b11ee905283c60dc834a0c682d9119836e0d183160b5426033f3fc433e0cf0fed0cecfec3b381f007bcecf07ba0cf830e0b3830a0b22c7032a2c60b1782c451607081c00c04300142c50314081bd06ec2fc0be83d80f383ca0f2412c0bb02eb0afc2b104901b3 else (if page < 2 then 0x42ad0b450915cb50860ff83da0e183560ca82f0d403550d3f529cc5a3164c585170ac52b50ac42b0c7f61f914161f9d45700060fe83804f913e8520147d3bc4edd42a83f60c90b153b50b181f63471124346512b346d25544820fc837a0b84c9cfd92c28b1f2c8cff583ee0f283760d3 else 0x65b1a4c67ad9f55fe17f767bd9ed67b1960657d95d657195b646192264699165fc57f0620587e567559f58f6124848a11f843a0fa83960d98302123848611e84093354d0e12084060cc82f92874a5a11c846210b841610083de0e2835a0cb82f51d244f915552f54b752e50a742e1468)) else (if page < 4 then 0x4d4134c716934d6d9122d48f922e4a852a34a7daef6bd9dd36955e2f6951e2d67ede306661e31665de2e6655d86649592762e9daa62e5da96a6dac06a09acf6f61a8c6ad9a4f714db7767cdb4e67c99f47155c566605980714997e713d9206dc98a66de98a362898a06dcd89f6445a52 else (if page < 5 then 0x79b9e16784de1d7851e1f7585d6374aa0317351cdc7345ce1734dcdb737dc2f7089ffc70c9fff70c5ffe7fd5b196c55ff76c5e0176929487520da565349fe6695dfd77f5199e667600b666e0097f2dfca63098c16301fe37f8984b6129fcd742dd137421d1b7425d1079f5c3e4bd934e else 0x4ebd6b35a096805999662583d60657fd5f657b55d75589552552553e545546950993e14eb51e345690bb3ffcfce3b68e973560c5d2cb0ad8248c8b9200c5220f803470b1c1fa820a0aa81f20a382b1f4b7d55f4a7d51f5781c206582a1f017c0df088179f027c1df097a6de647981e6a))) else (if page < 9 then (if page < 7 then 0x7805b376d65d936d41f257b31b527635ec7761d8397615b4f6051b48660996165798be629d88d620187c62197e9597d1f65948ffb3b5d5e850c8b285510922549c84e3108c3930f0ac04944ab622e08ae22c88b047c8e2d38a014f229c82c208432d077c1c306d81b406de15d8569fc8 else (if page < 8 then 0x8522144850a13f009835168e1d3f670602961608c633b5ff6443d1112320eab46bda71504e04f823604e82320a778d9e3a8041e3978e200e827a09c825a0927f7dfde82220878226086719606d81adb817fa5b846e0e0597fa20577f7604c8126047731de5972c1f3172e5e537821c01 else 0x5b3a07102303814a512897f101c839c12a542119687b35b514d48afb64658625b34de200819c0420982b47313643f414b2415e14e3855d6e377d82f653e056387001356654fb522d5dd57955c7550550a51455f957e0052504167359f5f2e4c2ded849356a65a6a154854e14c852e14a)) else (if page < 11 then (if page < 10 then 0x6425b2c66bde7273ade74754e03c0969a5b69b9f917e49f937e55e767db1cea6971b865fa98ec63d1da4679995069b190667a1f247c7554a7125f8681e5f6b7e2df6f6e49fef6e458d88049a190ed190864298d96319f1e6965a647e29a1f685da2b61cdff069bda6d80519d667416cf else 0x69d05e4e15c4c65cce3063599ac677d8f37d158f568ed9707d11ab10b741a371758617b5194064f575281154d62768a7e30ec87221592c146841c52225a180a655564dbc4c03704dbf0e953964e6045412dd1ae53751c046c51b313502240d50256216437b08418d57955f137d59f17) else (if page < 12 then 0x66acff81ac46e76099a323b886b00a6dbf64fecee352c5bf2688d5e21d9819055561550a7408e0de15b417bc07b53c9951393430f073413a214565985606041cf949c083dd502b488cc6975d517c6cf4c4125598492510854fdcbf53d94fe818e01802743e866c13482b182624164352 else 0x11403a9136434e35e022d0ab42290e2e01607f02700e3916618d831f088d2b1181486221b9e020569990078923d27b98ee7951e0463e9e0f7354e5113a4b2002084bf13a84f0117c03d0894c0849c04eb2ad45f736301fd114831239ecabd45d421f1945b1c0c7926e7d0daeb0855264)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x7d802717a45231114e08f04648077485f907dcd91f2758cd62ed880838916be75f887146b441951593a708a04456c2083917c4d3b11d5fec28888e0576149810585ee05e92f761412bc64d58fb1890390546013c28fd9306e544ba8145f12025443235b1243100514852c15ba2a00357 else (if page < 15 then 0x6d984d237a113606181f3772038f20e1af45b559d2076198b230a0217d8912648b12f181080466b2d718616d90e5c65eed64419455c59702208171b5ae16d74bfdf884639e12085c44164bc4b95595f6a5b19a2938f59e1276085b6d9605b608d5b110d1ecf34dc18e2185f051189ac2 else 0x5ae488341f1d6f08e091d547434f805517066e5b4229fc2185cfd1e163e025d6ae214f55b179964e407142284ec496038923c44e052244141144a3b1bb44f11390d1108b83f55b0d31a499511c06342f60f9c4f408c8321091918148a579a0ab83220c29b2d27c50b175d98b40c2567b)) else (if page < 18 then (if page < 17 then 0x7241c720071ec6810de9c5c216ff5f6a02d76b1c57798565080b9d2d786e03861c20617a65d2881060840539f047109e2047e615b6275f6e75e07081d684034de1c7f3b95dd765ddca373686006ed1b416bd5deb09e59a510cda8b72f5c91445ceae7cbd79d46090811e811e45b51948 else 0x458593634e848511001fb5ff57861d25c780945f943b74e4c0d55af965e1cc578fd96a6375f11107d74f5f9d11a73f5a630680ad60f8d85a682807f02497551b417ac7cce0ab7c2979e7d999697759f7b5dd16ba6e99f786f3d79b79ae0305ee1cf756cd9c66af9cdd671d9ca6721ab9) else (if page < 19 then 0x6c8d9a16c99d1e668119a685189962608e222d98b865109245fb116b47b928f7bb11b274adca263d9ff207b42ce784093f13760027121fc75ff9c034c31f00738840e7815595718564d5b9575665f147801e948420a827868795b213e0a79489d9547d7082f546d65a17a1cbc72ec3b6 else 0x1aec6d35dd97796fddcfb12f9f7f4c4dbdb0ef43bb5ee5dcd6d144e805f43490b618df5c4971411e4a885e1cce55cf1b90499d450202ce375cc404e3515658009599a5f4cdb1464dad6469916d7de5ad75e80d6866b57d26554d382f31d1d146846b135cd426bc004913548d76011808))) else (if page < 23 then (if page < 21 then 0x6fa1bd36bb99016259eeb7b99a347ba076a1825992767941e188d8eb640c9ec6ba49f034e58f9050601c67b8a2362bd838568da9d1f6a1264c3587777a19c21ba0ae85d51b3e6ec99b5642dcec46a8a0e4899a15026c61106606a6120dc4706905ed08d8dda185c0381850bf8301d75c else (if page < 22 then 0x19507aa41a583673d1bb67b7593a1eb1c3f1011c75738c7394d25a5e729079f4a89d022579cb678240bc03e401a48147c21ef506e780d05b65946a8494c4db0cc5244700147c01096e03b997bd1bc40211dcc4e2359c7a51d3819d1b3d156633118a10dd29d63f0d717835e682fb5d17 else 0x1f0c0a11c2c3d15ec07464bf06ac5aa87414729d1c091464b19246ab6f707a171c508d1cb10b729085e21ee07007a2508b0ef08a42ac581260ddefa6999d0671f5c8070ed947727dc8973619d35c8d76f72c87fb1ff1e7e77b5c9e61d9ca879cd78f72f8ab41cb947a25a508321a872f)) else (if page < 25 then (if page < 24 then 0x3d2080663c5a6b781997951f5f9615d47276ea5bf53360aad5ab134a4d3c307124cda3389c04d72556fe237ca932f38bcb6344a4049e4d7a36488d1188847c0fac3e234d97c57e5cdd8176d69980a9f997e61f9a5239307390d57c5a2d58a59b1580595d654516ccf31f1c7c470e87a2 else 0x592564b59296485918dd5591cdd4591156169f59d96024d1f7e6dd0e72a9c1361e972e474dc8172b5ce56e6c7b34d051d674557075ea1ad06cf1a12348d74a6018438797d7be1f187c55215065025dc096a3dc4a5cc16e15ce09f35cf8b4256857330cd49ed2fc036e178d77a4004f0b) else (if page < 26 then 0x61780330158031482c4c12fd08e56b5500e46203e15dfd77d2b758cd61ece057df17395ce980544397d9471964530b907d412dbe24130c4e6ad16420edcd0071e572d70d93fd30c1bd25df97726f5964176fc24b27e476442a4bc8691ca13692164c6919ae82a49ed280d07ff7445643 else 0x85784131ab450045d03e408583ef13fc4fe45a880273fd17300611c7701cc4b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x5e9d947827d98a19188be5e9a09f827e09f5d2079c827dc2218fc40b827e09f827dd9d827e09f1749b4622ca09f2a88a26827d26811de09f5ffdd212791b6946644201fbd7a5827df3e827c6d52a7da21827c23d6691602827cc176f78bde827e09f827e09f827d60368c80015815604 else (if page < 2 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f67ba09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827d71a827d6f2827e09f827e09f827ca276bbe09f1b0c5fe17ca09f662d71d827dc40611209f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f5c5a09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f0df609f827e09f827e09f)) else (if page < 4 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827d9e9 else (if page < 5 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f))) else (if page < 9 then (if page < 7 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else (if page < 8 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f)) else (if page < 11 then (if page < 10 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f) else (if page < 12 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827c69e827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f297a09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else (if page < 15 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f)) else (if page < 18 then (if page < 17 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f) else (if page < 19 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f))) else (if page < 23 then (if page < 21 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else (if page < 22 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f)) else (if page < 25 then (if page < 24 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f) else (if page < 26 then 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827d6db827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f else 0x827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f827e09f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x26c0b601f00e006e032013005a6c0b603b00f8070037019009adc06e02700bdb80fc06e017b701f80e406fc406202d008f101880bc023c406202f016cbc25b2f08fcbc23b2f08ccbc223c40de031017cb423f2d08ecb42332d088f103680c405bac05e02b005eb01d80bc057d80bc05600bec05a02b005eb01780b4057780b405600bec05e02d015fe037017809f380dc04e007ce02f013801f380dc05e027dc05e027003c7c23b1f08cc7c2231d08cc742236c07601f00df601f00d802ed807c03a01bec03e01d00dc642233c05e01f007cf017803c00f7807c01e0079e02f007802e7807c01e00b9e02f008803e7807c02200fbc03e011007cf008803c00ff008803c00f3c02200f005fc02200f005cd016807401b3405a011006cd00e804401b6807402200db402200d002da011006802fa011006802ec81240320099201900880272011004801648064012007,0xa720a0e09aa097b094c091d08ef08c10893087d08670851083b082507f707e107cb07b5079f07710743071506e806bb068d06600633060605d805aa057c054f05390523050d04f704e104b304860458042b041503e703b9038c035e0330030202d402a70279024d021f01f301c501970169013c010f00e200b60088005a002e0000) else (if page < 2 then (0x3881b40ca02de206d03580b7c81c40d2049f20710348197881a40ce049b084bec212db0847ec211db08466c2111fe05f027807ff81840be01fc205f027807ff81840be04ffa06102e8077e81740b601dc205d02d8077081740b604df20590248067c81840b2019c20590248066c815c092019e2061028804788144092011e206102881278814409a011e206102881378814409e011a784be9e11fa701b80bc050027812808c00ea703380dc05e028013c08c00ecf037813c01f9e05f027803f6817409a045ba04d0258116d813c09a04ba484be92119d2049022802748164092045d204902380267812408e007fe03f017807ff80fc06e02ffc06e02f00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc05f3b097cec23f3b088ff03d80fc0773a05d01e807c03c01d80c80553a05d01e807c03c01d80c80357603b015806eec07e03b00ddd80fc07602b9b84be6e12d9b847e6e11d,0xac20a940a660a380a0a09dc09c609b0099a0984096e0958092a08fc08ce08a008720844081607e807ba078c075e0730070206d406a60678064a061c060605f0058c052804f904ca049c046e0440042a041403e603b8038a035c032e030002d302a50278024a021d020701f101db01ad014900e500b6008700580042002c00160000) else (0x33c13e08f045e7827c12208fa104e824411b9a0ad04e82373413a08d042d6827411a085cd056824411b9a09d0488236b413a091046e6827411a08bad04e82341179a091046822eb412208d045ce824411a08bb10548244113920a904c822724152091044d48264122089c9054822410b520990448216a4132089043d482441120878103c81c40c30207f0388186040fe079038dfc2f37f0b8dfc2c37f09ddfc25b7f08fdfc23b7f088df42f37d0b8df42c37d097ff03d816c077fc0f606b01dde42e379097de423379088ff03b815c06ffc0ee06701bdc42c3710a7dc42777109bdc425f71096dc423f7108edc423371088c081c40de031e206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813f881b409a02dfa07103680b7e81c40da04d,0x92a08fb08cc089d086e083f081007e107b207830754072506f606c706980669063a060b05dc05ad057e054f052004f104c20493047d04670451043b0425040f03f903e303cd03b703a1038b035d032f0319030302ed02d702a9027b0265024f02390223020d01f701e101cb01b5019f01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xfb05d82ac077760ab04d80efec1760ab04ddf82ec13603bf605f02e016e0b2053025af81700b7059029812c036f605f02e016e0b205300dbd81700b7059029812c036f705b825c06fee0b705380dedc14e09701bd882b4152091b105782a4123620af05682a7bc1620af047f782c415e0abb105782ac11fda0b105682aec415a0ab046df82ec15e0abeb05782ac117d60bb05782aeec15e0ab045f582ec15a0abbb05682ac117d20b10548296c41520a5044d882a414e089b7054829c10fce0af054829ebc1520a7043db82bc1520a7e10508264123c20a104e82468413a099048f0828413e091e1050827c1334209f04c82468413e09d048ef827c12e08fbf050827c1374209f04d825f7413a095046ee828413a095a104e825411b4209d04d8236fc17609f04ded82ec13e09bdb04f826c1177609f04d822f6c17609d04ddd827413608bbb04f82741374209904b82268413e09904beb82dc12e087d705b827c12fae09f04b821edc13e097043db826412e087b704f826412f3e09904b821e8412208d044e782bc13e08f,0xc5c0c2d0bfe0bcf0ba00b4a0af40a9e0a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x1fa0ed07582b7e41d20c9054f483941920a9f90748394153d20e706482a7e41d20e7054c041c20d1050c041c20d9050ff837c19e09fff070837c19ffa0dd0668277f41ba0d504eee835419a09dfd070837413bc20dd0668277841ba0d504efe83741b609df906c8354133b20d50648267841b20d5064fc83641ae099f906c835c193c20d906b8267841b20d7064f0834419a0c9e1068833c123a20cf0648247841a20cf064e8833c19a091e1068833c19bdc0de068033c1940c60477703781a00cf065031809ddc0de068033c19408e02777833c18e08fef067832c09fde0cf065831fbc1a20cf047f6837419a0c5ed066832c18bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117b60cf066832fa41920c7062ec832418e0c5d7067831c10fce0c9063821f3c1920c7043f3833c1920c7d7067832418faa0cd0628217941920c5042ea83341920c5ff05f82bc13ffe0bf05b827efc16e0af04fff82fc17609fbf05d82bc13f7e0bb05b827efc1760b7057fd02f81780bb05902a8135f40bc05d82c815409a01d7d82ec13603b,0xc850c560c270bf80bc90b9a0b6b0b3b0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106ab065505ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db0085002f0000) else (0x38a044808207ec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfca065df02fee81776c0b7b2059d502ae68137240938e047bf01fd880c6bc05f5a02dab015d480a69c04f4a0259f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078083fc1fa0e18083fc1fa0f9ff07d83dc1bffe0fb07b83be020ff07e83effc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582effc1fa0fb05dff83f41f60dbf907b83a41b30107f83e41efee0e706b82dffc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dfe41ee0e705bff83e41ee0b7ff077833c15ffa0ed06682b7b41ca0cd056fe83b41ca0ad,0x7b607a0078a07750760074b07360721070c06f706e206cd06b806a3068e06790664064f063a0625061005fb05e605d105bc05a70592057d05680553053e0529051404ff04ea04d504c004ab04960481046c043c040c03dd03ae037e034f032002f102c2029302640235020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xb905b82a7d01780b80590290129ea095f5052d28256f4173ea0b3b304ad98296ec16e0b3e50548296a414a085ad05482975413a0959d04a821674132095ab04d822eac11a08b9b046822f1c14e087c704b821e5c11e08797044821e3c1120878b043c38217e81e40ebcc067dc0e7b40d602bd2067013f7034819fd816c097740b601bf605d02df702b805fb81640afcc027f407a01df405a01df407601df203900cf901c80df901b8067a8056500afa015cc02bd80dc0675808e7011e402a005e806402bb009d40275806c0173805c00f1c01e0078e009003ce009003d801fb51d5fa01cb78a0c4,0x73c071a06d106bc06a70692067d06680653063e061c05fa05d805b6059405720550052e050c04ea04c804a6048404620440042b041603f503e103cd03ac038b036a03490328030702e602c502b1029002700250022f020e01ee01da01c701b401a10181016e015b013c011d010b00f900d900b90098007700570046002e00160000) else (if page < 8 then (0x68632ee342fcdf82e8da62bfd54043021000c0048801c409a02f010004401c00cee05d82c015e0a60477f03f01e00e106f03701a00c00506e02e413a09a0467f03c01de0ea073033b3813c090047822810d1e02780f804001f00d005ac0080030817009e04d010007f8a0cd064dc0100071034013c092030017dc0100071034018409e030017c780bc03e010007c0340169701b807c03001780a804d7004001c40d806802800c2a414009904b0250123c50268127f41ea0d5fd07a8397e41ea0d5f907a8397f41f20f5eb06582afec1d60abfb075832fbc1d60abed07582afb41d60cbfb07683afbc1da0ebf7077839fbc1d20e7ed0728317a41ca0c5f50748397b41d20e5eb072f38397ec1b609bfb06e836f7c1ba0dbd7063825fdc1ae0c7df06b825f641ae097f706c835f641ae0c7df06c835fd41aa0c5f506e83576c1abae0d5fd05e8277f417a0adbd0568277f417a0bbbd05d8276f41760adf905c82a6e4152099,0xb230b0b0af30adb0ac30a840a2009d70967092b08e20899084207de07bb075706f3069c064505ee05a505820560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02e702d202b0028e026c024a0228020601e401c201a0017e015c013a0125011000ee00cc00aa00880066004400220000) else (0x1980ac04802341140848003f41f40ec06e55400f804401e0048e00ec03e01d00c8032f008003c81d00e206701bde0100079038819c0b0037e806c03401920c606247807c037010007c034011003cb009a03c01800b4054024e282dc06f7003881ac0d005002780c005b940bb056827411c08be202cf8a0fa05f02ec154095e282ec0773a05d00f8076039015006b901a80cc06282a4122089d604f026012e086cc04e024011a08a0427003781800be04f827013409804b0082aa002800c004dc05e028013a09a0465c0100071037013c09a030016ee02f014009d04d0217c01d00c005c02b81580a905302900617c04001f40e806c02e00f25807103280f006002d01575638181c40de064027dc410007d03d01c407602f016eec357f803901a80d20660320120050022e706382e01600a90527003401800b004f027012208e04600837019a0bc04e826810bd40da066032c115fc0f807b83981ad2703901a80cc0640114ac0440120050018009c08dda0e00306da35783581a805602a6b0343833809dd00e2a0ea07301a80cdcb0e2e0e603372c38183900c9c08db20da02d6d835783500a9ac0d0e0cc02675639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286ede046dbd60689d5c687d1065f,0xfb10f680f2b0eec0ea20e4b0df40dab0d470cf00ccd0c690c200c0a0bc00b9d0b460af00ab40a6b09ee09bc0973090f08c6084907f2079b074f06eb06d30664061b059e0555051904dd04930449041703cb0399034d031b02e902b702850253022101ef01b0017e013f011a010400ee00d800c2009d007800600048003000180000))) else (if page < 11 then (if page < 10 then (0xe806c03341920c60446e02f014009d04d02537017809d04d0250119fc0c005f82e816c0aefe06002fc1740b604f7803bc1d40e606702ba000e106f03701a00a08003841bc0dc06c034230058010006402c008e006002841380980487803801a20ce0640242020fc07c03c01c00c08083f81f00f00700302020fe07e03c01c00c08083f81f80f80780303f81e00ef075039815d0007e83d01d80dc05e7f030017e0ba057027b801800a104f0260121c00c00508278138098c40520250118088042f402e01520a60520223a01700b00548290111ec0ee074039c18c0a6ec06e034019a0c40466502a813408e046022fc01800b105702b0121d00d00648318188088ec06e034019a0ca0464001f20f607a03a0171f20f607a03a01b00b8be02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0be8003fc1f40f6077037bf41f40f407603701790007f83e81ec0ee05f4001fa0fa07a03b0179f00d906b0350190098f807003641ac0d40647003641ac0d40640262e014009904b0250111f80e006e83681a80ccde05f027c1340960474b00d803001680a8019d00d80680324188088e806c03401920c60446c02e013209604a02234014009104702301110007c83d01d00d805c60028413c09c04c0243801800a104f02701210007f83e81ec0de05f6f02f814009f04b023b7814009f04d025811dbc0be050027c13408ec6053025811c088043fc03c01d20e60720323c01c00d10670330121e00e00688330190090fc07803b41d40e40667602f01600ad0520233b01780ad0550290119980ac04e0234114084,0x1250120711be1175112c10e3109a105010060fbc0f730f2a0ee00e960e4c0e020db90d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309b90970092608dd0894084a080107b7076d072406db06920649060005b7056d052404db0492044903ff03b6036d032302da0291024801ff01b6016d012400db009200490000) else (0x23e046013005801c008003dc00fe07d038814005e02dbf01fc0ec071030813c07df40e106d833c19a09abb05802b4148091045cb00d803c01800b4047700ad0548298122088ec05e02b41520910467283341780ad05502339c1700b005482901110007e83e81f20cd05df3832416e0a90520223b817c0af05502a411d760a004e825012208b8003fc1fa0f406682ef8419a0bc04e82681232a03500e805802b0054980cc036014009c00df80fb07502e81376c09e04c025c10dfc0f7073035816db40ba04e026c1157409e04e026c115a809c04c0254109f80f807a83901a9c4067813e3c05e01f00dc04001f00d0066c0080030817809e0490100066740ba03f816c07c03b019007630069024811407002000c80523004901c008003201600a5e010007903b01c40ca038b802000e206c034013c0611801b8080032014008801e3807b02d80f004001d00a7f833c17c09f04d025811d4803401600a00490230022fc08003f81e80ec06e02f5f010007d03d01d00d803c9701b807c030017809801d6004001840bc0580280082c008003081700b00500104b007803001680a804800cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e0160074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b00523805c01e008003a0140064400a00300100044018008b705782a41480910444001fa0f407582ec15bf20f607283601920b88003f41f40f407602ee000f907b03d01920b8,0x13f2139b134412ed12a4125b121111c8117f113610ed10a3105a10110fc80f7e0f350eeb0ea10e650e290ded0db10d750d390cfd0cda0c760c120bae0b4a0af30a9c0a4509ee0997094108ea0893083c07e5078e073706e00689063205db0584052d04d6047f042803d1037a032302cc0275021e01c70170012700dd0094004a0000)) else (if page < 12 then (0x5e02b41540a904882331a02b815803b015c001f40e206e02680c004001d008d540880140092030016808003e011cd06482b4132085ee05d82c015e0ad04f823b1a033417602e01600a2aa044009e049018008003a011aa80190088028013c407c835c17c0a604ceb032e8714098048c680ec05d80b8058028ed46af03881bc0c804ff906482c01520a404cef02ec16e09f04d026411dda8d5e07d03881b40cd2c0360134078030016809002355009a011006801afc08003f81cc0dc05ee7c6edaa8049008802801355009e0110078012000c205e028013407802000e8050019da8d5e06a03301923005802480e004001900a0047ab1c0caa812e037019007c03001780b401c004d5e0e003001680ac054bb050027412808c045f6a357808e2005002780c005a020008802e2004f02480c0040011003c400a0030010004401c005e046af009f0235781cfb51c0e3c05e02780f804001f00b0046c008003081780ae0490100047811abc0c205f02a013e2004f018008002200c0047f83841b80d80680283811abc0f205a02c80663c05e01f00ec04001f00e805a000e106f03601a00c004f0260121fa0e106f03601a00a0fd07c83a01c20d805c5f8074039c1700b705802b40517e015802cdb60e003063405b00db1a02b805db641c00da030016a000fd07a036c17609de046af02d01580a9c08d5e0d702d0153f81f00f70730366000fd07083781b00cf066d5408f00f806e01f00d00640220048f00f806e01f00d006402200ee105e027413409404676b06f036c19a0ca04d01fc0f603bbc02000f207403881240331802c00dc04001f00c8022e0080038813c09a02f016c40092030010004401c00c,0x134f130612c7125711e411a81152110610a0106110170fd80f8c0f400ef70ea10e550df10db20d680d500d110cd20c550c160bb20b180acc0a830a5e09fa09a3094c0927090208ea0886082207d6077f073606ea0686061505cc0583051d04f804d304ae0489044a040003c10382034602ef027c021801cf015c010500ae00570000) else (0xdc05e01f00c005e026010007c02c00e8003881b80d805001e00c005a0240064001f40e206e02800f807602f016803a480f006002d01500900400110070033f81f40dc06102f01700a003b01b8082800dc06002f00f8064028011004554028013c07603000e8064022009bc05801f008003e01900b00380112c08e00c005a02a010007403400c8003f81c20d806a834019c0cdaa811802c00dc0400190050023c81c40c205e0248080032008bf80c005a02a010007403400cfa07403881b80c204d01e00c22004f02480c003e019008c7009a03b010007403200b88014005a02000880380117803c81d00e206102480e23c06102780f803e016008c600b0037010007c0320148c01600ae0370100064029ec0ee073833c1920b7054e002d015008003a01a002f583341600ad052022e300570248080032007f906b82ec16e09f01b4600b003700f8074033f20c90548298148088ff075833c19a0bb056c001fe0f907282dc153f20e50548298111fa0e506683241530007e839419a09de06023bb04001f40e807103701b00d003e01d80c005e00ebe04b017608003e81c4076030016806eaa04b80dc06701f00ec06002f0070012000e206e036014007c030017809801d0007d03a01c40d603e01d80c005e00e8003f81c40ce05e02800f806002f0075b01780b003e01b809804001f00c803b901a80c8037017809c02400a0024400e2061018008002200e0045800fa07103081600a002000edf80fe07903881b80bc03e01bcb80e206b01f00ec06002f0077d03c81c40dc05002480c00330006102c013407801d00a0047e81d00e206102f013407802088014004001d00880380160088f017807602000f805801d2c01d80c005a024008802e5807103580ec06002d0125e010007d03c815c06e019b802000e206e036012408a030dc05001f00c005e026010004401c00888013c0920300178080032011e203e41231c01d80b404001d00c802efc08003f81c40ce05e01f00dff41e80eb06e0334177d80bb05682a8152091a0038018008003201600a004401c008bf01fc0f406e02b813c07c037,0x180c179017131696161a159e152f14bc144d13dc1378131212b0124c11ea1193113c10e5108e10370fe00f890f330edf0e960e4c0e030db90d700d270cdd0ca10c650c280c100b6c0aee0a6e09f1097408f7087a080b07a7074306df067b061905b6055404f00499044203eb0394033002b40250022d01d60172012900e000640000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x8003f41e80eb06582f22208003c81c409202000c8023880bf057fb02f816e0a604b00db5784781c00d402a013c07c02000f805801dac0cba1c5072f6a357955025c072032013c07c03b01800bc009fc0f907a8300023c405f827f880ff05fff83f01f40f807b03801bc0cf06002fb5813c09804b8226e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808aec13e09b0430213641aa0bc05c02c81490007d03c815c06e02000c8052e008003881b80ca05001844009e04d018008003a0110075c010007103701b00d004f026e3405b02b80fe03fbc03e01c008003e01900b005001c008bc05c01f00ec04001f00e805001dfe0de068033c1940c605782463c05e01f008003e01380030817809203800c8050023c08d5e05f02a013c03f1e030813c07c02000f806801dac0cba1c50660322000c205e028013405a01d00ccd816c07601f00dc04c016d6065d0e2819758197438a071028813f58197438a17008802000e206e02800bc04001d008803bf81e40e204901b8080032014008eb032e871400bf40be05d82a813403ad6065d0e28216f008003e81e40d005801c7703a41ce0b005782b011c08ae805c02c015a0a90444001840bc04d01e00740320118e017004001d00d003358197438a055f007003001680a804001900b004400b1803c815406e02000f8067701b40d0067033418808c0457c03801b20c804c4b807c03b01800bc05a0260076b032e87141ab0007c83d01ce0c705c55402780bc01e0048801c409a02f016808002200ebf82000e206e03081780920450180083e41ce0be05b82c81520368801c4092030010006402200ed5e0fe03881bc0c802fd5e0fe03881bc0c804feac70307303900cc064e046af0b002000c205e0280134040019bc05c01f00f004001f00e806801c00c,0x14a4145a13f613d3138a12fd12cb123111f511d211af113210f610d110ac1087104b10260fea0fa10f3e0ee70e830e1f0de00d640cf50c920c480be50b990b350af60a930a3c0a0a09be090a089b0869082007ee0797073406eb0688063e060c0591053a04d7049b0437040503bb037c0318029a024401e00194014800fc007c0000) else (if page < 15 then (0x7101ec0af054825a5c07f02780f806002f015003bb587101fc0fc01071007e02fba002d0128048014006e204b80dc04f01800bc00f9a0bc05802b41540a98003081780b8050010007403400cb602f00f8070037013008003e013fd06682b4152091e806c034019e0c90548228109760b005782b414808c8c018409202000c805800fc407d02f015e09d045c001e40d006102f014004001900b4001fa0eb06d8337f41f40e506e03341797e04001fc0f205e02780dc05ff20ee073833c16e0b0054829813c09101b75836c17c0bb04580ebec1be0d606a5d004c00dc04401700500134015a0a9050027c1235e09f0478212b412208d0436282a412208a044e7827c11e0848003fc1c80d406782f816f920a904502279419a0c905c02a413a08acf048823c109dc0be05782b415208e04257e2aa804b3c15e08f042450218109dc0de06b834019e0ca055026811c08c0427e836c17c0bb059027c075fe0fa07c83b81bc0beb802000e206b02781340610007c83d01c20c9054d802800e006002000c805002200e0045e02480dc05e02000f806402800ebc05d02c015c0ad05202301152e03880f805e02a013003b5783800d40660320182000fd07c83ac1b80bce806402e01600a404c0240112084de05b828013e09a0474e817407a01f00f0076023fc07803901b80d0066831015808c8e013407602000e80680333c09203e01b808003e01a00c80538a0f605c02dc1640a604b7102000ff07e83781afea0e80548298132085e0607203501980c910028013406002d010004401d0007f03e41e80e807302e016dc401f807eaa011403a011006801a3004901b808003e01900a4001fe0fa077037816f1e02f00dc05e02000f806401dc80d406783301920c505782a413a091,0x142313e613821343132012d4127d123411c41154111810b5106c10150fcb0f5b0f1e0ed50e710de70d9e0d6f0d160ccd0c9e0c6f0c330c040bad0b7e0b280af90aa30a7e0a4f0a2d09a3094d090408ad086307e70778071506be0672062805b8056f051804a8045103e2038b034102f802b9025501f101ce0182012b00e1007d0000) else (0xd006782c014009d0488218109e40e206102d81600a003b0100074029d58e0617007202000e206e027812406002df707382e01600a90526102780f806e03000f8064022008ba009e04c00dc02fc08cba1c502d015a800f806002f01500980400110070033f01e00ef07683901990007f03d01c40dc06c02f014007c030fd06682f013a09a04c82339418a0bc05c02c81296003081780b805002480800334007c030010007c0340160088038011fe0e406782bc15a09f04882138a0cd04f8244063d00b0054829811174023009c04c00e004001600466827c13a091ed4741357e5d0e283800d40660306a033c1760b7050027c109d40e106f03501a00cc065832014009804555408f0178076037010007c01c004eac703358197438a17004001c40dc04f01800b7b51abc10007f03881900bc05001d80c005e00ed6065d0e281fc0fa079037013c076037ba01f00ec06002d015008003a01a0065b01fc0f2071037017807c037019005bab1c0c25c07103200ec06e030017803bfc1dc0e606d83581a00cf066832009db80a003e01d80bc05a02000e804401d1905d81b8076030017808003e0160074001fc0f204f01b80bc04001f00cd540e205840a0030017808003e0118003d81c40d605001f00c005e00ef2067027812407c03701800bc01d0007f03b01c409e04d01780b403f4009e037018007c0320140088023c8140092037018007c0320110076802dc13a0990488238110084bf02000fe07102d813c07c03bbf02000fe07102b813c07c0379b02d80fe06701c00dc06402faa812c03600ec06002d006001a800ec06001d00c804401c00ba00300168074034019008803aaa071025c08503700c005e00ec204f01f00c003e01600880238806e01800bc04001f00c802f8813c07c02f0150080022008b802000e206702781240617c0b705902a413208701b6f033c1760b7050027c10955038811e00f8064022009e2047805e02000f8064017c408f007c032011005ee033415a09d04d02523805c01d807c03a019d5e0fc03881b40cc02dfd07582c015e0ad0527101ec0b8054827c10f1c01d8074032011005f3f07f03e00fc078,0x188c182917ad172016d71668162915ea156e152514a81452140913a5132912c61289124d11e711b81193114710f110670ff40f5a0ec00e400dc30d460cc60c490bcd0b4f0adf0a6c09fc098d091d08ae083f07dc0778071406b0064a05e80586052004be045a03f803a1034b02f5029c024501fb01b20168011c00d30089003f0000))) else (if page < 18 then (if page < 17 then (0x3880e104f8277880cd057828013e09dd5e07203501980c80220050018009740b6059ff83841be0d4ff077839015fdc0e405f02c015e0a90470213b81c80be05782a414e08e0427203781a00cf065031815e084e106f835019fd40e405b82a414fc407f837c1a80b8053026fb41cc0cd056f570397f837c1a80cfff06f835013f0007c83d81d40d8054ff83bc1c80cfe2839819a0af055821be41c20da06cf7839019e0afdf06a033c13fb40d606a7503981c955025806c01d80c005a011002ff83e41e80e806c02df880ff07582f015e09af907503a4153c4019f6839ff101ec0be054825810ffa0fa07a03b01c20bcfd07303901760b005682925c03e01800bc04601f008cb80e204f01f00bc046011aa8110038813406002000c804401dc401ef101fa0f905e02b415209f04ee340e200b8058028e202bc15a0a9dc05e02ec15a09d04a022f880fd07c83981780ad05482778810007f83f41e80de06a0277e01800bc054026010007c034016008f101fa0e405802b415209d04cfc83941780b805902b4129c405682a4123c405802bc1537402300bc050027813409804600e006e0200046002f013c09d04d026012809004644009e04d01800b404001100771013a099048c001fe0fd073033417609dd606682ec15a0a004ef40376871025c07903b81b80c8030017f1025c06e01800bc05a026ff07e83d01d80dc05e02effc1a80cf05b828013e084b802000f2071037013c092030b801e40e206e027813406002d9701b809e03e01800bc054011ff077833c063bc0cf05f02dc13e09a0450213941920b805802b415208a,0x1262123211e811751153112410f51092102f0fcc0f9d0f610f0a0edb0ec30e940e650e1b0dec0da20d730d440d150cf30cd10c6b0c220bd80ba90b930b7b0b310ae80a920a3b09e40971095b08f708b80888083207ce076a06ef068b0635060505d5053b04cb0467043703e00397031702c0026a021401b0014c00e800b900560000) else (0x3c81d00e206e0308124070030ce05c028013c09d04c824011e08ad5e0fe02f815009e01fd5e11e070015009e03e01d808003e01d0074780bc02000f804c01d740aaa007ce04f024011e085d406782f814009f04d0212c008003081780b004f010004758197438a0cf05f028013e09d8c00dc04001f00c80500117403880f907083031a071015809101580a2aa008efc07102200af028008002200e00671015e0a9048ee03341780bb04e82501170007e83e81aa0bc04ec001fa0f407803901b80cc05e02b3b81d60de06b034019e0c8047022fe01c00d406402e014009904a0222000f907a035c18e0b880030817809a03000e804401dc80d4068833c18a0910427203841a80d10678314109c403880c405fc407f83e41ca0bc05782a413fc407c83c01920c005702a4132090ba003b016809403a01b0036af2e815541c007902c80670812407003000c805002200ec504e824411a086e406a034018a0b0050027412208ee806ed2aa04b80dc06401f00ec06002f0070012aa013c03e00f0027101fe0f607403901b60bc057829813a0970424700c205b01d80b403a011e406782ec1600af04f8212000ff07b03841ac0d405f02ef880ff07e83e6000fd07c837c1a80bc05c6a033c17c0bb050027c1090007e83dc1e80df06a02f3e41c80de068033c19a0b005682a411c08bfd07c839015e0ad054ff83f41f20e406a033c17da80cf05f028013e0990426b02e014009f04d826412c08604271013e09d04cff83e41c80e106a033c17dc40708274133a80cf05f02dc14009f0427e83b41cc0ade203fc1f20e6072037819fc80cf05f02bc1540a604272033c17c0af055029813fc0cba055503501980c9ac0cd05d828013a08cd606682ec14009d048f083741ac09ddc06b02ec14009d0466f83701ac0bc0500274119c20d605d828013a08ce2027c13a091,0x152a14c81458140c137f1335131012d4127e121a11b4115d111e10d210ba104710170fc10f770f060e960e260ddc0d790d230ccd0c9d0c390bc80b6f0b160ab40a780a08096e092f0897084007ea0786075606ff06a9065205c8057f052904d30463043303dd03ad0357032802d1027b022501d901900147011800cf007900300000)) else (if page < 19 then (0xc906282bc15a0a90500264129e00d006002b81580a00488238119f20c90548280132094ff07c83b81bc0db05d827f401520a0048823811997438a1700780380190080035018009e030cf06282e014009f04d026412c08ea9050027c132094043f101d00e406803301920c6048821fb5871026c0fe07c00f804c016ba01c4070815402bc4073835c17c0b8053021f880cd06482b415209d0455d00e203d817c0a604f005f880f5066032014808c04402172e87141fc0fc07803800c004f01f00c2740ba03681ac07c03c01d80cae8046013c09c04c016006ffe0fc07d03c01dc0e006f030017c0b7b801e40e206e0360140061c408003fc1c80cf04ff101fe0f905802b415209db805782b41520a60447c03dc1e00e907203231a0710058027003dd02aa046013809801c008002c0110057c83d81e80d806482a6e8071012201c00c6ed0bf04b81fc0fc05d82dc10007c03880f807603701800bc01dc20da06c8327880fd07683ac17c09afd07583701a00cf06683133815c0900478216000f907a0324152099ba055509d02e80f403e01e00ee000fd07c83601ae0b78003f41e80ec0708276aa04400a004f02280c004e02000e804401d0007c83d01ce0b7054eaf2e815541c0060dd06b0314137dac1f80f804081c74016009d04c824411c084e406a033c1940c9063030015e0a104f0270130084e283e81d60be05e02ec13408be4070835019e0cd057821009dda8d5e55409701b80c803e01800bc05a00e0027703901c20d4067833411c04e8c012407002000c804efc044015809c04801400600200047f03dc1c00ce05f028013e0960476af2e815f8aaa06a03301929c06e02f016409e04a024811401d7808c02000f20760248114040019e406a033c19a0cb05f02dc108036cf06502ec15e09a046022e000fd07a03981b80c505e4700b803c0100074027ac0cba1c503901a80cc05a02b75635781cf8802d0098047fc1fa0f4073033417609dff07e839419a0bb04ecb00d803b01800bc05a00c,0x16ec1689161915d0157a153114a4143413eb137a131412d5127e122711ce116a10ea1086102d0fb00f590f0f0eb80e6f0e260de70d670d1e0cdf0c110be20b980b420b060abc0a560a0c09c2093508eb08ac087d083e07e8074406e0067d05e30580053604c3045303fa0389031802a8025201fb01b1014b012600f600a000570000) else (0x3811ac0cba1c50b0038010004f0100074023abcba05550b003f81f80e00278074023fe0fc07d03c01dc0d4067830015e09f04c8213fc1c20d406782bc13e09904267831416e0af05682a41339e0c505b82c015e0a904fcb80e204f01f00c005e0260076b032e87142000ff07e833c17dabccba1c50bf03901c008003f81e40c806002a013c07c03be203f41f20c005682a413e099ed46af09601c80e206a03300f006002d0064b00e206b01d80c005a00cff06782f815e0aa0530213880fd07303241620ad05582a7f41b00d50668324129abc25c0f007001980c806001f00ec06002f0075d02aa8016e815540175501760a004e824410801900a802b681a80c905b8264128088e203fc1dc0d4068033c19208e0427101dc0de06a034019e0cd0470212e8047813c09801f00dc04001a007702376997438a160070020009e02000cf141bc0cf05d82dc15a09f04d0213b51abccba5d00e283e01c009e04c02000a004f01f008003f0007203841a80cf06282741220848003e01c20de06b03501a00cd06402635785f81c008003f81e40c806002f013c07c037d6065d0e2833c1600ad0488220099abccba5d02aa87142c00e006002000400190094b809e03e01800bc047c507083401800b705702b013e09c04c824410955023c05e02780f806e02000f802800997438a0fe02f813c03f740aaa073c6c55409702b813c06e02780f80760300178018009a20cd06282c015e0ad045ff839019e0bb05802bc109974ba01c50b003e01c009e04c02000c20500278082e008003e81c40dc04f02680c3901a80cf06282bc1520a0048eb032e87142e00fc07c02000e206e02780c3819ac0cba1c50bf05c01fc0f804001c409e03e0187f83f41c80e106a033c17dc80d406783141600a90500247fc1a80cf05d828013e084d5e5d008f03801a809e04c015009e03e01b80bc041ac0cba1c506783301600a90488233fc1c80cf05b82c015e084af05682a413a08c045eaf070017c0a804f00feaf08f03800a804f01f00ec05e02000f8076000ff072035019e0bb04fe5d2e807141c006002780bc01f974ba01c508f02700bc03e010007c03200ecba5540e284b81c006e032018007c03001780b401d97438a0e002f813c03f8a0bb05b82b4152091d5e55408f04601fc04f02280ec07002000f8064014004cba5540e284b80dc03e01b80c005e02d0074d816c03e01c00dc046016f8070835019e0c905d82e01640a90500274122085c40548274122085,0x1c3a1bad1b2d1a961a3319dd1987192318bd17fc1798170b16b4165e15fa15b1151714f214cd145a14041393132212af122f11be10fd108c100e0f740f010e670e1d0d850d050cb90c940bed0b970b410a9a0a3609d30946089f084907e6079006e90676062005d7058b04fe04a7044103b4030d02c1027801c4013700e0003c0000)))) else (if page < 23 then (if page < 21 then (0x1ac0cba100070833c13e099d406782ec15e0a004f82673c18a0b705782b4152091ea074039016e0b005482235c1920c6053027c122087e284001fe0ee06f02ec16f0007f83b81bc0d405d82df8810007f83781ae09f0474001fe0ee07203781760b79601c409a03c01680900231c01e00b403a01a00c80479c1c80cf05782b415208be2835c17c0b805b82c814d7003c81c40dc06c03081263805c02680ec03a019008f5032416e0a905302901110007c83d81d00b005482223004901b807c03a019e506482dc1520a6048c7009a03b00f8074033abc1c005f02a013c03fca0c905b82a414c0888c00dc03e01900880178810007f83f419e0cdb705802b4152091046c700c204d01680740335e0ad054826410fb60cd05d827410bdac3880810388187a015a0a904c82471a07100e2031008f16358197438babcba055509d03f81f80ba01f00f0077b00b704c8250110087cf06282ec16e0b005782a75419a0bc04e8268119da8d5e5d00880380092030016808003e011cba1c508f038009e03e017808003e01ad406782f817609f04e8258109c407a03941780a904a7101e80a404e8267880fd076037015a09d04a0233a01ce0d5068033c192088e006f835419c09eed465d0e285c01f80f8078020009e030d6065d0e285f02f011c08c02000fa07901e008003a019ff07d83e41ec0d406782f81700b7054827c13208401b4041fe0f906f03681a80c605f02ec13e09904b023aaa047017609f04d821007802000e8050022004aa8110028013c08a0300100074032011aa8110028013c08a0300100074022006ba05550960470078030016808003a011ed46b032e87141fc0e0040013c07c037010007c03a00ee284001fa0e106d82f81780bb04d6e02800f8070030017808003201400880380100078003c81c40dc04f02480e006002000c8050023c08cba1c508e04600f203c01d80e004001d00c8044011dac3880e103c0083581a1c2380fd070837407602000e8064023740aa80e406782d81600af056827010803e01c00dc06402000c8044014004ed46af0b004702300f007002000760370100074032011d6065d0e285f82c00e004001fc0f204f01f00ec04001dd6065d0e2858010007903881840bc04f0100077fc19e0b704f8268132084,0x19e5198c193618e0188a183417dd1786172f16d81681162a15d4157d152614cf1479142213d8138f134512f912b01266121c11d31189114d111110d21096105710250fa50f5c0f060ebd0e300db00d4d0d030cc60c620c0c0bd00b500a9c09eb094608ac082c07ac072c06780607056404cd041903da034d025801a400f000560000) else (if page < 22 then (0xe046b032e955038a080030814009e0300100064023ac0cba12c072038419e0be05d82dc15e0a904e81c40a204e01e00ec06002d008cb01c80e106783341920be05d82dc15e0a9053027409c03c01d80c005b9a0c9054827410bc407f83e01e00e407003001780af054828413fc407f83f41c80cd06482bc15209d04cff83e01ec0f007703901c00de06002f81760b7e203fc1c80dc06682bc15209d04d02641155502580e4067832417c0bb05b82bc15209f01e00c005a011fd07582f81760b2055026b581974aa81c5088013c06002000c804401dfe0cf06282ec14009f04ef101fe0fd0708277811ac0cba5540e282000f207103701840bc04f01800800230007f83d81c80cf06682f81760b704e8230077c407c83d81dc0e8073839019e0b0054827c130090e203fc1f80f907803901c00cf06002b415209d9701c409e03701800bc0540118003fc1dc0e406c032417c0bb05b82a414809d04c80df880ff07d83e41c80d4054827ee8071013a01e00c7101fa0cd0568277880ff07e03c01c80e006a033c1800a9ed46af2e8047813c09802a013c07c0200088012aa04780bc04f01d80dc04001f00270235785c010007103301900a002f01680880140060027e83b81c80de06a034019e0bb05b827c10803a01b5d02aa071023c11c08c04401c209d01f00e0060011e060e404001fc0e407103201780a004f01f00bc0232c06482dc1520a604401c40d603b01800b75819742000fd07c83841bc0cf05b82a758197438a17004001e40e204f01780b7fc1c80d806a034019e0c604b02381177402c2050027811406002d0100074023c0c2fc08003f81b80c805e01f00ec06f6c079037019c07c03701900c005e00edc04f01f00ec06002f016808003a00bff07c83b81c80de05d82dc1520368003f41f20e406a033416e0a904cff83901c20cf064828013a08e02765d2e807140b401f00c805c014004e4067832416e0b0057826411a084bf01c507f833c15e09f01880b0051c80cf06582e81600af05602a41095f8388179038814005e02000f8046bf071023c02000f806401c0060024001c40d804f01f00c005e026008f140fa06e03580ec06e030017803be81c40c205e027813406002f0104001f40e204f01f00ec05e02d008f3f0e203f81f80c003c0080023c80b405602a00d803c0170035d02aa8710258030016807402397438a0d406782440e206f017eb032e871419e0b004882301110007903b01c40dc06102480c2000e206e02680b40400110077f83dc1c80bb05b82bc11c037ea07083341920b705682a4111e40e206e03081780920300107f83f41f20ee06f035c18a0a9ed60ff07e83e81f20ee06f02b6c0080030813c09a01f00ec001fe0ee072035016e09f,0x1f141e6d1d6b1c851c491bb11b331a9c1a11195018fa186d181717da1719168115dc154414e0142e13ca138b134e12d0123611c3110f106b0fc40f1d0e920e120d920d150c950c150b980b1c0aac0a3b09cb095808e8087508050792071f06af063e05cf055f04f90497043103cb03650302029f023c01d90177011400ae00570000) else (0x5d02aa071025a0e104e80f8070030008df80e2030015203e01800bc05a027010007c0320110025d00e203f019c0c004001f00c203001780b403e011d6068706a82f013a09a016804401bc507e83b81c80d406802ec16e09f0426b032e974038a16007e827c10007f03c81840a004f0100047f41b60be05d82c813a03ad6065d2aa071429c11003701780a004f01800bc04001d008f101fc0e407003001016004001e40c205e0248080023c407f03901c00c004000c3f41ac0d4067833417609fe203f41aa0b804e82680a003001680a80400110045540e201fc0e205001800bc05a02000c8046aa01c40a004f01f00bc05a02a010006402355038817f038818406002d0100074023c407e83e41e80e405782a413e099e203f81c80e006002000c20300160047880cf056828013e09de0617003f81e40e407102800c005b55023e07102680ec06002d0100047b51abc2000fd06682ec13a07203881b405bd00e046af0e205e010007d03c818407c02000f8067811abcba05540e20380100079038818406002d00f8064024011e205e02000fe070030013a08003f01e40e206101800bc023c08d5e16007002000f2061026808003e011fd07703ac19e0cd05d82bfb51abc2e008003c81c80e206e02800c005b0007903881940a003c01800b4019c403c81c40ca02f01680535784bc1c008003f81e409e0370178067880f405e02a4128085f407282f01700b204e8217e41ca0d706482dff41aa0cc05e02e01640ac054828013a090e203fc1f20f0072835019c0c9057027f880ff07c83c01c80d4064830015a0a9052027c13bc407f83e41e00d406783201800a904f8277fc1bc0db067833417609d04d6b032e87141c20cf05e02c015e0ad054822bf41aa0bc05c02c814809de203fc1fa0f807803901c00cf060027c13bc407f83f41c80d40678277b01780af0568290119c407f83d81c00dc06b03501800b105682a413a0980480213880fa07b02f81700af04e8264109ca0e1066832415a09dd6065d072838415a09d0388144023ac0cba0ff07282f81760b705782a40e2051008c001fe0d406782ec16e0afff072833c1920be05d82dc15e0a9e506a82f01700b205202775c1920b70530238110087e203fc1fa0e505682a413b0007f83e81ec0f007282f815dc407e835019e09f04e8213f41e80ec06d82ec13bc0cd606af32e87142f017007002000f2071028013c07003000cf6a32e955038a080038814009e0300168080023dc0de068033c1940ae04f024011404ebf01c507e833c15e02c0140063b5197438a17004001c40c805002780c005bac0cba1c50b80460100071035814009e0380180080032014d6065d2aa071422004f01800b4040011,0x1ec71e471d931cec1c791bfb1b3a1ae41a2319d91975191e18c818231796170916891618159a155014dd146a13dd1336126811a9111c10c610390fc90f720ef20ea80e520e160d8c0d0e0c690bde0b7b0aee0a980a0d09b6096d08ae083d07f4078106e70690062005ca0574051d04b904620419034b02b1023401ce014100800000))) else (if page < 25 then (if page < 24 then (0x38a0e106002c013a0910144041f20e10600047a016e0b00548290111c407e83e41ca0cd05782a4121f20f606a83241700a9ff06782f817609f04b022fc01da0e406f034019e0cc056023809de20c0cbc1c406002740fe079030808003e010d601c407e83941800a904f018407c03001780b4040011e203f01ca0e005f02a414009d04cf2832416e0a90530266e807102000ff077035003ddacd5e5d00e203f81f80f8070020006002f0168067f81f80e006002401030007e835417609d04880ee000fd07603701760a004e80ef7013c07c03b01800bc03a019008802ee8071023c09102f00bc04001f0075800c205e02a814009a0490105b01d809e03e01c00dc06002f013008ebf155016c07602f013c07c037013008003e00a0024001fa0db05d828013bc507c83b81c80d406802ec16e09f0470212d810007f03b01b80bc03e01b809802dac0cba1c50b003f01c00800308178040019e283f81f00e006a0300100078017808003e01dd601c507f03f01c80e006a030010007901f00dc05e02000f80775807141c00d006002c013c09804882234419742300ff07203501a00cf06282d813c098048823811207901b808003e019c680ae04f00fc06fc507f03e01c80e006a030013c09804000f806e020ba01c507f03e01c00c004f026010007e01f0083579740aaa0fe07c033c16c08002f013c07c03801b809804001f00b6b00e283e01c00c004001e007803800e80640237407a03700f807603001780a803400ed6065d0e281f40f203001000740320110076b032e87140b004c01c00c004001900a004401d9781800ba05b00fc03fdc0e406782dc1600af0550213b51554181c407f03f01f00c003c00832f0300120010aaa0fc06001f38a0cec6e0c0cbc63506065c06071409d9781800ba01d7003000c0023e006001cc0c1fc0fc06001f80f9fc0e006001f80c1f80f806001f00f1f00e006001e00c1f80c003e01cfe0180078039f0235787102f808003e81b00ac04de046af0e205f823c08003f815004001fba05540e205fc1c209d01f00e0060011ba05540e204bc1c209d01f00e0060011d506682f015a09d04d7403769740aa81c4070827407c03801800bc05a011,0x190a18b31876182d17c91780172a16ad16981618156414f314aa145113aa1361130a12a6122a11b7115310d6102f0fe50f5a0edd0e500db80cea0c6a0b680b290a8409ea090f087507f8076b06d10685062205fd05a605740542052c051404ef04d704c1048f0460043103f503b9037d0341031202e3027001f0017000f000a70000) else (0x3f81f80e006002040e35541fc0e006002040e35541f80e006002040e35541f00e006002040e3f80f80700300102071ed61c407f03841020710107f03e01c00c004081c7880fe07e03e01800810388083880ff07c039019e0c005682040e3c507f038018005fe283841a80cf064827c138098048f583341760ad0520233880ff07203841a80cf04e824410bc40700300100060017807f588303fc1fa0f907703901a80af04fff83f41f20e406a033c18a0a904eff83f41f20e406a033c180099e706482c0152088043f603301780b0056829013809004265e06002b8120071018f101fe0f907203801800af056027c13bc407f83e41ca0e0067830015e0ac04ef101fe0f9072038019e0c005e02bc15209ee203f41f20e505782a4138099eac7030b882ec10007d038813c07603701800bc0237c04001f40f207103580ef2f07141fc0f907203841800af056827c0e2031ff07c83901c20d406782dc13fdc0e706f034019e0c905e02c015a0a90470213fc1c80cf05802bc15a09f04270834015a0a904f8247d01760b705682a4129fa0e406a034018a0b705802b415209104765e062830015c0ad04f02440e203f018807fe41c80e106a033c18a0b005682a4122084e106b02ec14009d0488216fc04001fe0fc07c83901c20d406783141800ad04f0260108050018008002200e8003f41e80e106682b7b819e0be05782b4152084ba05540e205f41c209d01f00e0060011ba05540e205e41c209d01f00e0060011e203fc1c80e106a033c1980ad04e813b2f04b81800bf04f82400e204f01b00c005b8009e048013c01e004ff07e83e41c80d406002d8133fe0d4067830017609f04c8247fc1fa0de06d833c19a09a8003fc1fa0f907203801a80cf062830015c0ac050027c13009104265831415809c0468213f81c80d406783141800ba05702b014009f04e82441099781800ba05b013c03e01d00cff83901bc0d006782c015e0ac04f824410974038a0e406a02c012201e00e76b07703901a80af04f82040e2061f907703901a80d0067831413a0990488212740ba01f00ec06402d00e802f2f030017404f01b807c03a019cbc1c507f83901c20d406002c015e0a9048807c03bc5088030015c050018008002200cba05540960470230098036015c06002d00e8048023c20d406782f813e09904265e08003fc1c80d4067830017e0b705600af1a039019e0be048821005c028,0x1b721b291add1a911a4519fc19a3195a18f61885184817d7178e171d16c616ae164b15db1578152f14bf147313f5137712ec128811e1118a10f0108d0ff60f930f4a0f010e770dea0d600d0a0c080bbe0b680ae80a6809ea095d091408b1084e07f8071f06d6062505bf053504cf045c03d2036e0308026101f0014900f300660000)) else (if page < 26 then (0x5d82b41540a9048821a3c0c004f02700bc05402780f806e0200070028009fc0e006783000e206c02f014009e04d00f807401e00c002554037014008a03e01800bc0400170088038014004e283e41800be04c80e806dc509703000dc03e01b80c005e02d013803b8a11e06002b413c09804880bc04001df207103380f806e03201800bc054016e406a033c18a0ad0548280123c506a033c19a0c004f026405c02caaa0f807003000e206e02f0124061c5088030010007102480c005e01d009004401dc80e106a033c18a0af05682a4132084e406f03501a00cf06282c015e0ad054826410900071037013c09a030016808003a01adc06c03541a00ce066832415208c04475034019e0c906202dc152088043e001c40430007f83e41c80d406782fb901a80cf06683141520a004e8244109a00cf06682a414009d0488213880e106a03201520a004e824410babc2e00f804001c40d804d02480c005f0007e83e41e80e407003781b60d0067833418a0af0427141f20e006683001580a004f826412208103880c3e01d80e006e036c180081038cb00e204d01d80c005e02d00ee5d0e285c01f008003881b80c805002480c005bc507c030017409004001c409203e01800bc05bf00e106a033c19a0c506002fc17609f04ce5d0e285c01f008003881900a004901800bc05bc507c838019a0c0056028013e09904882000dc05000ef141c20c806002b014009f04e0246aa83901c00d4067831418009d04081c78a0c9060028013a08e045022010e080038813c09a03001780b401900071036014009e03701800bc04c01fe203fc1f00e006a030014009f04ef101fe0d406702f015c0a004f8268120084d505e02dc1640ad054828013a09ae203841800a004e82441020710278122000e204f02680ec05e02d00efc832416c0a9050027c133c80de06a033c1920c505782b41520990426f033c1920b7054828013e0990427141f00e106783241800a004f8267e01c80e006a033c1980ca06483141800a004e024411c081038e002a2fc155415809c048014006002000880238a0ff06002c015e08e00f8074033e40e206e02781340780300168090023abc1c007103681980c002df2061027813407602d010007c03bc407f83901c20af0477100fa079030808003a019e204001fe0e4057823bf81f80f806002040e3c407f83901bc0af0477602f015a0aa05202478812f04001e40d00580100066000fe07c833c1920c706282db8810007f83901c20cffe07e0300102071008f141fa0f906a02ec16e09fe283fc1c80c0057827c102071,0x1d431cfa1c551b971af01a991a0e1990191418b1184017cd173516b8162115a4152714b71495143e13c1135e12ed126d11bb111610b3104f0fb50f1d0e930df90d470cd60c560b7d0b000a8f0a040994091608b3085d07d3076306f2062706120592052104a5044c03dd0393033c02f202a9025f021601b2014e010400bb00640000) else (0x31a07101fe0e0060027c138099038813c07c03000e804401dc409e03e01d80bc05a02000e804401d550388111037013c06002f0100074023c407f838018009f038813c06001d008803f880e106002700e203e0187e83b01d60be05d82c815a0a402800f006002000e805002200ee201b80a003e01800bc04001900a004401c008aa81c406001c409e03e01800740320110077101fe0e1060027c0a004f018008003a011007d540e2014009e030016808003a019008803f880c004e01c409c03e01871019e0c0057827c13208e008f101fe0cf05782a413fc4060027012207101f00c35784600e406102d01600a8037010006402800a00300130013c09c03880c38a0c005d82dc15e099e406a033c18a0c005d02bc15a09e048821009e01d,0x8ee082d07b1073106a6064f058404ec045f03c7033a02e3027f023501de012a00ee00a40000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1682 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8542 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008000000100000001000000009200000000020000000080004001000020024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8543 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8543 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8543 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8543 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8543 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8543 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8543 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8543 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8543 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8543 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8543 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8543 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8543 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8543 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8543 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8543 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8543 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8543 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8543 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8543 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8543 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8543 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8543 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8543 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8543 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8543 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 18, refAt (1664+i.val)<8543 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1682) : refAt i<8543 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8543, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1682) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8543, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1682
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7781998289200770d05001dc318c00770405001dc100400770ba3001dc0ff4007703fb001dc1b8c00770cdd001dc328c007702cd001dc2e84007703ff001dc103c00770411001dc104c00770415001dc038c00770779001dc027400770079001dc01dc00770089001dc022c0077059d001dc20cc00770653001dc238400770bab001dc003c0077003b00c0c10bc030300c700c0c042c030308e300c0c0604092b05d5024ac1034175d018180638060619ba0181868983472021700390085c01740cdd003b8631800ee080a003b8200800ee1946003b8470800ee1756003b8208800ee0382003b8377800ee106e003b820a800ee1746003b81fe800ee07f6003b8371800ee1742003b80c0800ee1a16003b8686800ee081a003b8373800ee175e003b818b800ee14d6003b801d8042e00c2010b82a18042e0fba010b820d8042e0566010b852a82bba01c70c630071c101401c704010071c2e8c01c703fd0071c0fec01c706e30071c337401c70ca30071c0b3401c70d090071c2eac01c70d0f0071c031c01c70d1b0071c125401c7057b0071c1b9c01c700e30085c1674021708330085c003c0217010b02fbc34540bef08e302fbc0174152d010b86318042e080a010b82008042e1746010b81fe8042e07f6010b83718042e1a12010b85d58042e1946010b81668042e1a1e010b868d8042e092a010b82bd8042e0dce010b80718042e1066010b80078042e120e010b82088042e0b3a010b80e08042e1062010b80638042e0a9a010b86828042e0dde010b866e8042e0572010b800c8042e003a010b86888042e0eee010b85d78042e18fa010b86508042e081a010b83bd8042e16d6010b81598042e021605f783218192201c703170071c031c01c708370071c337401c70ca30071c318c01c704050071c100401c70ba30071c0ff401c703fb0071c2e8401c703ff0071c100c01c7010f0071c008c01c70d170071c345401c700050071c2ebc01c709310071c31f401c7041b0071c103401c7077b0071c2dac01c706410071c038c0bef06a70211415ee092a057b868d815ee18c6057b8202815ee0802057b8684815ee1756057b8687815ee018e057b841b815ee0826057b8208815ee1a0a057b85d1815ee07fa057b81fd815ee0dc6057b866e815ee1946057b85d0815ee07fe057b8201815ee0bee057b8007815ee0af6067d8690819f60a26067d82ce819f600ba067d8089819f60382067d849f819f613d2067d8639819f616d6067d8174819f617d2067d8343819f60836067d8405819f60f32067d820b819f6171a09ea82bdc318c0af7040502bdc10040af70ba302bdc0ff40af703fb02bdc1b8c0af70d0902bdc2eac0af70d0502bdc343c0af70d1b02bdc12540af705f702bdc003c0af7090702bdc10440af7018702bdc031c0af706ef02bdc33740af70ca302bdc2e840af703ff02bdc100c0af7044502bdc0ae40af7002302bdc00640af7001d02bdc16740af7077702bdc1dfc0af702f702bdc230c0af705bb02bdc10cc0af7093f02bdc19f40af70baf02bdc2d840af5067d8639819f60a9a067d841b819f61742067d81ff819f60806067d8222819f60bb2067d83c0819f60cfa09ed85a381a1a127f0ca3049fc1bc4127f06e1049fc313c16bd067d841b819f618e6067d8324819f60cfa093f808182e5a11870c630461c1014118704010461c342411870bab0461c2e8c118703fd0461c0fec118706e30461c341411870d0f0461c346c118704950461c17dc118709070461c00641187001d0461c1ddc118700230461c1674118702b90461c003c118700c70461c1534118706ef0461c337411870ca30461c10341187077b0461c042c118706490461c1bc411870c4f05af41926106e0649820a819260826064986518192617e2064986398192609ce064985b5819260cfa064981d681926075e064981e98192605e2064981f6819260a06064980ff8159a0bef00c702fbc33740bef0ca302fbc0b340bef0c6302fbc10140bef040102fbc2e8c0bef03fd02fbc0fec0bef0ba102fbc0ffc0bef040302fbc168c0bef083302fbc043c0bef002302fbc17040bef0baf02fbc24c40bef0c7d02fbc10340bef077b02fbc2d740bef00e302fbc27b40bef08d302fbc33ac0bef042302fbc1904083505c1801181706082a05c181c281706194605c181b381706082205c1863181706080a05c185d08170607fe05c1868f817060daa05c182f8817060b8205f78289817de0a2a05f78211817de083605f7815b817de001205f78159817de0bee06498634819260ad20649820e8192610a2064980e7815ba092b0d1b024ac318c092b0405024ac1004092b0d09024ac2eac092b0d0f024ac031c092b0d05024ac2e8c092b03fd024ac0fec092b06e3024ac3374092b0d1d024ac348c092b06e7024ac13b4092b0d15024ac12540c93000f0324c2a5c0c93005d02894125617420495863181256080a04958207812560652049582008125617560495868e81256062e049585d18125607fa049581fd8125607fe04958201812561a2a049584988125611860495820d81256175e0495852381256018e049582a6812561946049582088125606fe049583778125619ba04958166812560b46049584198125606ce0495841881256021e0495868b812560566049582b481256192a0495820b812560512049583248125617ee0495865a8125603d60495843081256127e0494864ac328c192b0367064ac2e84192b0c63064ac1014192b040f064ac0ca4192b0317064ac1004192b0ba3064ac0ff4192b03fb064ac0ffc192b0403064ac24c4192b08c3064ac106c192b0837064ac119c192b0415064ac2314192b0c95068cc18841a330ba9068cc108c1a330285068cc19041a330d190428432d6082a0cb581c2832d610620cb58208832d606fe0cb58144832d617ee0cb583c2832d60dba0cb48691c318c1a4704050691c10041a470ba30691c0ff41a4703fb0691c1b8c1a470d050691c34241a470bab0691c343c1a470d1b0691c34741a45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b0071c31dc01c700890071c289c01c705bb0071c049413a1008b86518022e03d2008b81c18022e011600e380af8038e04fa06a88045c328c011701e90045c318c01170ba10045c1bd4011703010045c1a5c01170ba70045c1abc011708d10045c10140117041b0045c1b04011703d70045c22a40117074d04e24022618ee0076803cc328c00f301e9003cc0d9c00f30c63003cc2e8400f306f5003cc0c0400f30697003cc2e9c00f306af003cc234400f3076d003cc0e3400f306c1003cc267c00f30c45003cc1d3c00f30851003cc225c00f3021f003cc323400f303cb0121401de082e007785cf801de19ba00778631801de1742007784d5801de08160077808b801de022a00778098801de0276) (ReplayFast.packedGroup 2 0x71c2e9c01c70c630071c2e8401c706f50071c217401c703010071c1a5c01c706af0071c234401c7074b0071c215401c70b9f0071c337401c70ca30071c101401c704010071c2e8c01c703fd0071c0fec01c70bf10071c0ffc01c704030071c111401c707530071c310401c707e30071c06d401c7059d0071c1b9c01c70a950071c01e401c7))))
def a0 : List (Nat × Nat) := [(29,0x1c406002700e2030), (59,0x1dac38a0fc07c030010007103700c003a019), (60,0xe283f41dc0de06002b412208e), (68,0x1dac38a0fc07c038018007103700c003a019), (69,0x7141f20de06002b412208e), (113,0x1c507f830015a09f04881c406001d), (133,0x8880c005a02a010007403400c), (736,0x5540e2030015a099037014009e030017808003a011), (1626,0x7101fe0f9067032415a0a9050027c120084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf86318037e174200df837a8037e060200df834b8037e174e00df83578037e11a200df80da8037e0ea600df84d68037e137e00df865f8037e195a0ca68030c318c00c30ba10030c00ec00c306f50030c0c0400c306970030c2e9c00c306af0030c234400c30d050030c215400c304050030c100400c30ba30030c0ff400c303fb0030c1b8c00c30ca30030c038c00c301810030c061400c30061006fc167401bf01e7060b4018618c600618202801860802006185d18018607fa006181fd801860dce00618071801860b46006185d0801860dea00618180801860d2e006185d3801860d5e0061846880186173e0061835c801860d76006183598018619ba006181ff8018608060061822280186152a006182bd8018600c200df82dd8037e175e00df83218037e086600df83498037e05fa00df82fb8037e19b600df816b8248a00c30c630030c2e8400c306f50030c0c0400c306970030c2e9c00c306af0030c234400c300e30030c101400c304010030c2e8c00c303fd0030c0fec00c306e70030c2a5400c3057b0030c168c00c3085d0030c0ffc00c304030030c1a8c00c304250030c215400c30b9f0030c1ae400c30061006fc0b5c01bf0cdb006fc1cd401bf08a5006fc0bf401bf02fb006fc102c01bf0103006fc146401bf013b006fc111c01bf04c1006fc2e7401bf00df00d7c0384035f097902cd4018618c6006185d0801860dea00618180801860d2e006185d3801860d5e006184688018601c600618202801860802006185d18018607fa006181fd801860dce0061854a801860af60061818b801860b46006181988018610ba0061842a801860d66006185cf8018619ba00618030806be035e02ad817e80ab6132a02ad854080ab6173a02ad82cf80ab6063e02ad802680ab6156e02ad819480ab60a2e02ad803480ab600de02ad804c80ab6199602ad804880ab60bd602ad817d80ab60a8602ad825d80ab60eaa02ad817b80ab606360bd680d7c318c035f0ba100d7c1a5c035f0ba700d7c2a54035f02d300d7c1014035f040100d7c2e8c035f03fd00d7c168c035f06f500d7c2174035f030100d7c1abc035f08d100d7c2154035f0b9f00d7c328c035f03ff00d7c18d4035f040b00d7c2294035f02ad00d7c1254035f0a8700d7c307c035f011d00d7c214c035f01af0329c114c0ca70c210211418d6174e06358631818d6174206358357818d60e96063585cf818d60d720635834b818d60dea06358202818d60802063585d1818d602060635833d818d60c6a0653828c8194e173a0653808e8194e17a20653867a8167a00c30c630030c2e8400c306f50030c0c0400c306970030c2e9c00c306af0030c234400c300e30030c101400c304010030c2e8c00c303fd0030c0fec00c306e70030c2a5400c3057b0030c0b4c00c305a30030c217400c308550030c1acc00c30b9f0030c328c00c303ff0030c264c00c300bb0030c009c00c3002b0030c1a4c00c309b90030c219400c306490030c0bf400c30c7b0030c265400c30cdb0030c307c00c30a870030c2e7400c301af0030c214c00c30c210030c108c00c30ccb0030c0184149906498631819261742064985cf819260d720649835d819260d660649866e8192607fe06498201819260d7e064982f5819260a92064980928192601ea064983e7819260f32064984e082b320af70c6302bdc10140af7040102bdc2e8c0af703fd02bdc168c0af70ba102bdc2e7c0af706b902bdc1aec0af706b302bdc2e9c0af70cdd02bdc0ffc0af7040302bdc11140af7057b0324c16ec0c930baf0324c10cc0c9306930324c17dc0c9309230324c0b5c0c9306430324c0bf40c9309f1063b4190e0b76064385cf8190e07fe064382018190e088a064385828190e024a09d082fbc2e840bef0c6302fbc1a8c0bef0b9f02fbc0ffc0bef040302fbc16ec0bef05b502fbc0c5c0bef0ba702fbc1bd40bef085d02fbc1ae40bef06bb02fbc1a5c0bef0cdd02fbc10140bef040102fbc2e8c0bef006b02fbc01a40bef011d02fbc03d40bef0a4d02fbc2c140bef05eb02fbc0bf40bef00d502fbc1f9c0bef0a8102fbc03740bef059f02fbc195c0b2d057b8631815ee080a057b8200815ee1746057b81fe815ee0b46057b85d3815ee1742057b837a815ee10ba057b834b815ee10aa057b85cf815ee05fe057b866e815ee0112057b820b815ee0666057b82bd817de05ae05f784f8817de05fa05f78153817de158205f7825e817de022a05f7808d817de026205f7817b817de122a05f782f5817de002a05f78082817de199605f78671817de094e05f785ce817de058605f7816781ac20af70c6302bdc10140af7040102bdc2e8c0af703fd02bdc168c0af70ba702bdc2e840af706f502bdc21740af70b9f02bdc1ae40af7069702bdc12540af7011d02bdc2b040af7095902bdc20240af702fd02bdc054c0af700fd02bdc17ac0af70a8102bdc1f5c0af707b702cf4125605a60495863181256080a04958200812561746049581fe812560b46049585d38125617420495834b8125610aa04958357812560dea049585cf8125613e60495828b8125619ea049582fe812560b3e0495856582e7206670c630199c2e8406670b9f0199c1ae4066706b30199c2e9c066704050199c100406670ba30199c0ff4066703fb0199c264c066700bb0199c1a4c066701530199c1afc06670ceb02f54061618c6018585d0806160d2e018585d38061618d6018580dc832fa03030c6300c0c10140303040100c0c2e8c030303fd00c0c0fec030306e300c0c34140303003b00c0c038c030305a300c0c2e84030306f500c0c0c040303069700c0c2e9c030306af00c0c23440303074b00c0c2e7c03030cdd00c0c328c030303ff00c0c0e040303015d00c0c06d403030c2300c0c228c0303080d00c0c26b40303049f00c0c2e74030302d700c0c1674030305fd00c0c0adc03030c1d00c0c1f24030302c300c0c25cc0303018500c0c1cec0303016900c0c1b040303042300c0c32b403030caf00c0c329c1949) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe384688038e1a0a00e3842a8038e0d7200e382028038e080200e385d18038e07fa00e381fd8038e0dc600e386518038e036a00e384518038e135a00e383a98038e05ae00e382ce8038e0b4600e3806f8038e01c60181809d806060d82018186678330202770ca906564038e174200e381ff8038e080600e386318038e0d7600e385cf8038e0d0e00e3835c8038e0d6600e386398038e01c6013b85d7804ee160a013b8349804ee023a09228071c31cc01c70c6d0071c2e9c01c70c630071c2e8401c706970071c215401c706af0071c2e7c01c70cdd0071c101401c704010071c2e8c01c7040d0071c105c01c70ac10071c052c01c701250071c1d7401c70a050071c167c01c7079505ce4037e1946) (ReplayFast.packedGroup 2 0x3030c6300c0c2e84030306f500c0c0c040303069700c0c2e9c030306af00c0c234403030ca300c0c31ac030301b900c0c3104197d00e385d08038e07fe00e382018038e18c600e3801d8038e0d7600e385cf8038e00c200e383438038e0dea00e381808038e0d2e00e385d38038e0d5e))))
def a1 : List (Nat × Nat) := [(48,0x1fe0c004e02440e2030), (111,0x7141c20c004f8270132091), (113,0x18009c04c82440e2030), (157,0xf906f033c1920a9050027c132084), (192,0x7141c20c004f8270130091), (409,0x1c507c038018007903881b806002f016807403200f), (801,0x3b5197438a0e004001c40c805001800b4040019), (804,0x3ab071418008003881b80c205e01f00c005e02d00e8064014006)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782cf8011e1906004784998011e00d2004785ce8011e08560047808b8011e009a004783058011e0a46004780238115a009702d70025c2e8400970c630025c1acc00970b9f0025c1a4c00970a410025c1abc009704050025c10040097004b0027c026c009f05230027c2e74009f004f0028c014400d703890035c107400d7041f0035c067400d7029f0493401a6174200698631801a6007600698359801a600c200698202801a60802006985d1801a607fa006981fd801a60dc600698682801a607fe00698201801a60d76006985cf801a60d0e00698071801a60dce006980c0801a6174e0069834b801a610aa00698357801a60e96006980c2801a60112006982d1801a6004e0069863e801a618fe00698000801a6081a00698349801a619ba0069835c801a618da0069817e801a6172a006982dd801a6002a00698491801a605ae006983ec801a60606006981e6801a614820069837a801a6194600698641801a61266006985ce801a610a200698215801a6009a00698291801a6068600698023801a60a42006981fb801a6020a006981a7801a6084600698401801a60ec20554800ac0f34002b0ca3000ac0e0c002b0c63000ac1014002b0401000ac2e8c002b03fd000ac0fec002b06e7000ac2e84002b03ff000ac100c002b06a3000ac1a5c002b0425000ac01ac002b00f5000ac2934002b05eb000ac108c002b02db000ac1f9c002b00dd000ac1654002b0427000ac12bc002b0761000ac212409390001817e8000605a6000186318000617420001834b80006080a00018200800061746000180a880006000200158050800560da20015864182e7200030b990000c219400030c630000c2e84000306f50000c1aec000303ff0000c100c000304450000c10cc000304290000c1684000306b30000c2e7c000306930000c1014000304010000c2e8c000303fd0000c168c000303310000c263c0003006b0000c01a40003011d0000c01bc000300870000c0264000300b30000c0004002b059f000ac0ca4002b00150048c2e740123031f0048c0134012307a90048c02440153013303eb40056079a0015863180056080a00158200800561746001581fe800560b460015819880056062e001585d0800560dea0015866e8005617e2001581c48005601520015816e80056002a00af846d802be05ca050c8054c318c01530ba10054c2e7c015306b90054c0bfc01530cdd0054c0ffc015305eb0054c108c015305450054c15ac0153046b0054c0a7c0841000181e68000618c6000185d080006173e0001835c800060d7600018351800060d660001834b800060dea0001866e80006194600018202800060802000181ff80006080600018641800061266000185ce800060d0a0001855b8000619960001822b800060bd600018000802a6015200af8327802be01ee00af8218802be0a6e00af8170824e2004f02d30013c31b4004f0ba10013c0ffc004f04030013c318c004f06bb0013c2e7c004f06870013c2e9c004f06970013c2154004f06b90013c1abc004f06f50013c0b1c004f0cdd0013c328c004f04050013c1004004f0ba30013c190c004f040d0013c009c015f02d70057c0294015f00a10057c1b44015f0b9d0057c0db4015f064d0057c1a34015f08530057c2144015f01a10057c1d641005002786318009e1742002785cf8009e0d720027835d8009e0d660027866e8009e080a002782008009e1746002781fe8009e07f6002781ff8009e0806002782228009e004e00af8318802be015e00ef80a5803be023a00ef8092803be0bb600ef8293803be13a200ef8432803be0f7200ef844781732015f0c630057c2e84015f0b9f0057c1ae4015f00270057c18c4015f03310057c0c5c015f06a30057c0bfc015f0cdd0057c0ffc015f04030057c1464015f04530057c146c015f0c9b0057c17ac015f05490057c1a3c015f00d50057c02bc01df00ef00d7c03b4035f00f500d7c176c035f052900d7c149c035f051100d7c13bc035f053100d7c14ec035f032900d7c0c3c035f0339054c400ae1742002b866e800ae18c6002b835d800ae173e002b835c800ae0c86002b8206800ae18da002b85f8800ae12c2002b8205800ae179a002b8092815f2004f0ba10013c318c004f06b30013c2e7c004f04050013c1004004f0ba30013c0ff4004f03fb0013c264c004f00270015c00ac035f069300d7c1924035f09b904324022618c600898202802260802008985d18022607fa008981fd802260dc60089801d802261a0a008985d38022617420089834b8022610aa00898357802260e96008980308022601c600898373802260302008980c2802260b46008986368022607fe00898201802260d76008985cf802260d0e0089835c8022619ba008986518022618e60089832180226081a00898044806be082e01af8199806be158201af80a5806be023a01af8092806be0eba01af8501806be0b3e01af8498806be06fe01af84c7806be05ae01af8050806be173a01af81b6806be0e6e01af8429806be14ce01af80c7806be038e01af836e81162030b0ba100c2c0ffc030b040300c2c318c030b06bb00c2c2e7c030b068700c2c1bd4030b0ba700c2c1014030b040100c2c2e8c030b008b00c2c31cc030b01af00c2c0224030b01850156c01e4055b085702ce406be011601af8651806be06ce01af8631806be174201af85cf806be0d7201af8520806be19ba01af81ff806be080601af8222806be0b7601af83ec806be13a201af8092806be135601af828c806be0eda01af81c6806be00f201af8178806be084601af8646806be0e6601af81e28107a030b0c7300c2c328c030b01e900c2c31b4030b0ba100c2c0ffc030b040300c2c318c030b06bb00c2c2e7c030b068700c2c1bd4030b030100c2c1a5c030b0ba700c2c1abc030b08d100c2c1ae4030b0cdd00c2c1014030b040100c2c2e8c030b044500c2c1034030b008900c2c105c030b0c3d00c2c0cb4030b059f00c2c1d74030b014900c2c052c030b014d00c2c2c3413a1) (ReplayFast.packedGroup 3 0x478070819da004f03290013c318c004f0ba10013c2e7c004f06b90013c3374004f03ff0013c100c004f04450013c189c004f01490013c052c004f014d0013c2c3413a10001863180006080a00018200800061746000181fe8000607f6000183718000600760001868280006174e000185d0800060d2e0001842a800060d5e000183a58000600c200018071800060dce000180c080006030a000182d18000618da000181ff8000608060001835d80006173e00018343800060d7200018520800060d660001866e8000619460001804480006004e0001817e8000618fa0001863f800060d26000181e6800060002004782068011e172a004782dd8011e0fb2004781818011e002a004784918011e0096))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b866e8012e088a004b83218012e081a004b80258013e0296004f80928013e157609d08025c318c00970ba10025c2e7c009706b90025c0bfc00970cdd0025c2fc4009705190025c114c0097051b0025c03f4009705eb0025c0b6c009705450025c25d4009700ed02a44011e081a004786368011e173e004785f88011e1742004784b08011e0816) (ReplayFast.packedGroup 1 0x4b81948012e18da004b85d08012e07fe004b82018012e18c6004b835d8012e173e004b83438012e0d72))))
def a2 : List (Nat × Nat) := [(0,0x18009c04881c406002f), (10,0x1c0838a12f08003f41f20e006002600c205e02800b404001d), (19,0x1c5070030010007f03c81c40dc05e01f00dc060019), (21,0xe283f81f80e006002000e203e01800bc05a019), (35,0xed61c507f03f01c00c0037014007c03b01b80c004001d), (37,0x1c507f038018008003880f807603701800b4032014), (194,0xe283f81c00de06002b412208e03880c003a019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ff0035c328c00d705a30035c0d9c00d7038d0035c01ac0113059f0044c0ca40113053d0044c2b7401130b030044c1514011302cf0044c0c740113041b0044c17ac011304830044c0f94011300110044c02e40113045b0044c298c011306a50044c0ad4011303150044c10d40abd006b8651801ae06ce006b866e801ae00c2006b8089801ae00ce006b809f801ae005e006b801c801ae062e006b85d3801ae18c6006b85d0801ae0d2e006b842a801ae173e006b835c801ae0d5e006b8202801ae0802006b8236801ae06fe006b80358022605ae0089844c80226011200a982dd802a6175e00a98048802a6173a00a984e7802a606da00a9836e802a6035a00a980e3807d201230b9f0048c0ffc012304030048c1114012305d90048c0cbc012300a10048c19cc012307810048c0cb4141d0089818b8022619ba0089803080226027e00898033802260226008986518022606ce00898035802261742008981ff80226080600898631802260d76008985cf802260d0e0089835c802260a320089801c80226174e0089834b8022610aa008983578022605fe008982028022608020089820680226082e0089805080226065a0089850880226173a008982f580226139e008980088022601720089816181a9200d70ca30035c0dfc00d7046d0035c2e8400d703ff0035c100c00d70c630035c1aec00d70b9f0035c1a1c00d706b90035c146c00d702ed0035c146400d700230035c337400d702cd0035c20ec00d708070035c14c400d709a90035c0d1400d702cb0035c0d0c00d705bd0035c135400d705d10035c10dc00d702b30035c105c00d7055d0035c0cb41425005185d38014618c6005185d0801460d5e005183a5801460d2e0051837a80146173e0051866e80146194600518202801460802005185d18014607fa0051842e8014600a2006b82ce801ae0426006b8640801ae134e006b83a0801ae113a006b82d1801ae00d2006b820b801ae00ee006b8205801ae017a0bb68034c318c00d30ba10034c2e7c00d306b90034c337400d30baf058540146174e005186318014617420051837a8014610ba0051818b80146173e0051835c801460d7600518359801460d2e0051866e80146080a00518200801461746005181fe8014607f6005181ff801460806005180878014600460051803080146005e005180338014600a20069817e801a6132a00698540801a6173a006982cf801a60f4a0069804d801a60a7a0069841d801a60a6200698312801a608ae0069836f801a6008a006981fc8246200a30cdd0028c018400a301130028c019c00a3002f0028c2e7c00a300230028c043c00a303170028c318c00a30ba10028c1ae400a306bb0028c1acc00a306970028c1bd400a30ba70028c101400a304010028c2e8c00a303fd0028c0fec00a303ff0028c100c00a3051b0028c014400d309ab0034c2ff400d3089d0034c311c00d309950034c0b5c00d3059f0034c2e7400d3083b0034c14c400d306250034c14f400d30bdd0034c1b7c00d303430034c115c00d303f9048c4014619ba00518030801460226005185d38014618c6005185d0801460dea0051842e801460d2e0051842a80146080a005182008014617460051815780146132a0051854080146173a005182cf80146065200508030c2e7c00c300230030c318c00c30ba10030c183c00c306d502f540146055e005185cf8014600460051808780146062e005185d38014618c6005185d0801460d5e0051837a801460d2e0051818080146119e0051835c8014605fe0051866e80146080a005181ff801460d6e0051828c801460a360051801c80146005e00518178801461416005182a28014608fa005182788014608360051814d82512009f0b9f0027c008c009f010f0027c3374009f0c630027c2e84009f09ab0027c01dc009f01130027c2ebc15d5004b86318012e080a004b82008012e1756004b85d08012e173e004b835c8012e0d76004b83578012e0d2e004b85d38012e0602004b866e8012e1946004b81668012e1746004b81fe8012e07f6004b85f88012e07fe004b82018012e0582004b853f8012e180a004b80db8012e05fa004b85fe8012e194e004b820d8012e0d82004b86628012e173a004b81978012e0096004f83438013e09c6004f8027801460b3a005185838014619920051808b8014602260051808d8014614320b008027c318c009f0ba10027c1a5c009f0ba70027c2154009f06af0027c1bd4009f03010027c233c009f01b70027c29fc009f0bf10027c1014009f04010027c2eac009f0bfd0027c138c009f05a90027c094c009f08530027c3014009f0ca70027c1b04009f0cc50027c106c009f02d70027c0bf4009f0ca30027c0e04009f074b0027c2e8c009f03fd0027c0b4c009f0cc70027c13e4009f05a30027c061c009f07210027c0a14009f038d0027c2284009f03ab0027c2104009f037b04b84012e18c6004b82028012e0802004b85d38012e1742004b853f8012e17fa004b834b8012e0d5e004b86028012e0602004b80db8012e194e004b83608012e198a004b85ce8012e0836004b816b8012e05fa004b85cf8012e0d72004b835d8012e0d66004b866e8012e1746004b81ff8012e0806004b84fc8012e055e004b81088012e0b3a004b82cf8012e021e004b80118012e1356004b80898012e023a004b86048012e19d2004b82e18012e1076004b82988012e0c4a004b80048012e066a004b8022821ea00030d050000c00ec00030ba70000c318c00030ba10000c1abc0003074b0000c1a5c000308550000c1bd4000303010000c1014000304010000c2e8c000303fd0000c0fec000306e30000c328c000302cd0000c2344000300610000c038c000306e70000c0c5c000301810000c0614000305a30000c00040097059d0025c3004009701e70025c22d4009709f50025c0b5c00970b9d0025c2aa40097059f0025c21bc0097004b0027c0bf4009f0c730027c31fc009f0c890027c0e0c009f03cd0027c1b04009f0cd10027c235410a5) (ReplayFast.packedGroup 3 0x22901214013e19ba004f86318013e080a004f82008013e1746004f81fe8013e07f6004f83718013e0076004f80008013e1756004f86828013e0096004f83738013e00c2004f80898013e173e004f80118013e1742004f81ff8013e0806004f835d8013e00a2004f83438013e0d72004f8027801ae1986006b8547817aa009f0c630027c1014009f04010027c2e8c009f03fd0027c0fec009f06e30027c00ec009f00010027c2eac009f0d050027c012c009f06e70027c013c00d70ba10035c0ffc00d704030035c1aec00d70b9f0035c014400d706870035c1ae400d70cdd0035c018400d701130035c146400d702f10035c146c00d700670035c00bc00d700390035c0c5c00d706b30035c1abc00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e70027c0144009f06870027c2e9c009f06af0027c1bd4009f06970027c0c04009f08cf0027c1d2c009f08550027c1ae4009f0cdd0027c328c009f00610027c044c009f051b0027c0bb4009f004f0035c0e0c00d70bfd0035c1bc400d706e10035c169c00d70ac30035c1c3400d704c50035c1cc400d708590035c1a5400d703bb0035c1b0400d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3ff0027c100c009f0c630027c00ec009f06bb0027c2e7c009f04050027c1004009f0ba30027c0ff4009f03fb0027c1b8c009f0d050027c0004009f0bab0027c012c009f) (ReplayFast.packedGroup 0 0x27c2e84009f))))))
def a3 : List (Nat × Nat) := [(0,0xc004e02440e2030), (37,0x1c5070830013e09904801c406001d), (39,0x38418009c04001c406002f), (40,0x38a0ff070830013e0710180074032011), (48,0x1c5088030006002f0100074032011), (52,0x3b5071418008003880c005a011), (72,0x70232e955038a11c08c03f81f005001f80ec06002f0100074032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d0028c049400a306250028c14c400a309ff0028c223c1269004f85cf8013e0046004f80878013e1946004f81c08013e18c6004f85d08013e0d72004f866e8013e080a004f835b8013e0a36004f84058013e00ce004f81768013e0836004f82988013e02c2004f8165813520097038d0025c2e9c0097085d0025c2154009703010025c11b4009702110025c280400970a810025c0a9c009704bd0025c0a4c009702910025c214c0097092f0025c225c0097019f0025c12e40097073b0025c0dcc0f2d000985cf800260046000980878002605a6000985d38002618c6000985d0800260dea0009842e800260d720009835d800260d2e0009866e80026080a00098200800261746000981fe8002607f6000985f88002609d2000984d580026132a000985408002602260009808e80026024a000985ce800260b3e00098604800260a2a0009836a8002613fe000980048012e0bd6004b83e28012e0bae004b84dc8219200330c63000cc101400330401000cc000400330bab000cc34140033003b000cc2e9c00330ba1000cc1a5c00330855000cc2e7c003306b9000cc2e8c003303fd000cc0fec003306e3000cc337400330ca3000cc012c003306e7000cc0c5c00330051000cc0064009f02fd0027c3214009f004f003bc1bc400ef0ac3003bc1cc400ef059f003bc106c00ef06c1003bc0ca400ef0005003bc30cc00ef0591003bc247400ef02e1003bc00bc0b9d004f86318013e080a004f82008013e1746004f81fe8013e07f6004f83738013e00a2004f86428013e05fa004f818b8013e174e004f85d08013e0d5e004f837a8013e0d2e004f81808013e119e004f842a8013e173e004f835c8013e0d46004f83598013e05fe004f866e8013e07fe004f82018013e003a004f82dd8013e175e004f82df8013e009e007782ea801de143a007782ce801de007200778017801de00ba0077802c801de0b4600778198801de001e007783d1801de0a1a00778172801de067a00778278801de0b2a007783f9801de096600778603801de05b600778082817aa00b30c63002cc2e8400b306f5002cc2e9c00b30ca3002cc0d9c00b301e5002cc1e1c00b3038d002cc2cc400b30a6904284013e175e004f85d08013e07fe004f82018013e0fb2004f82dd8013e18c6004f835d8013e173e004f80288013e0d0e004f818b8013e0d46004f834b8013e084a004f835c8013e0d66004f83578013e19ba004f82028013e0802004f85d18013e07fa004f80118013e00c2004f801c8013e005e004f80338013e009e005985ce8016600b2007781c4801de0b4600778198801de001e00778491801de0f460077850f801de0a1a0077816b801de067a0077850a8109a00b30cdd002cc018400b30067002cc00bc00b30039002cc2ebc00b30ba1002cc0ffc00b30403002cc1f6400b30317002cc318c00b30a41002cc1acc00b306af002cc1a5c00b30b9f002cc0bfc00b30ca3002cc101400b30401002cc2e8c00b3006b002cc167c00b3053d002cc2b7400b30457002cc1c2400b30311002cc016400ef06a5003bc107c00ef02e5003bc0a7c00ef027f023e401ae174e006b842a801ae08da006b81bf801ae0faa006b84e7801ae06da006b8104801ae0dba006b80d6801ae038e01f48027c2e7c009f00230027c0ffc009f04030027c1114009f0091045e40076081a001d80a78105a00330c63000cc101400330401000cc2e8c003303fd000cc0fec003306e3000cc34140033003b000cc000400330bab000cc012c003306e7000cc014400330317000cc2e9c00330ba1000cc1a5c00330855000cc2e7c003306b9000cc1acc003306f5000cc337400330ca3000cc013c0033059d000cc0064003b0bfd000ec1bc4003b06e1000ec229c003b0ac3000ec1cc4003b059f000ec106c003b06c1000ec0ca4003b03d7000ec0014003b0591000ec3284003b02e1000ec175417690019863180066080a0019820080066174600198027800660b3a001985d08006607fe001982018006600760019835d80066173e001981fe8006607f600198371800661a0a0019800080066175600198025800660dce00198028800660d0e0019818b80066174e00198357800660dea0019834b800660602001984678006619ba00198035800660b3e0019803b800660b46001981988006600d20019820680066082e0019835a800660bd60019854780066193a00198671800660032001d800e80226062a0776803bc318c00ef0405003bc100400ef0ba3003bc0ff400ef03fb003bc1b8c00ef0d05003bc00ec00ef0001003bc2eac00ef0ba7003bc2e8400ef06af003bc1bd400ef0697003bc0c0400ef08cf003bc012c00ef06e7003bc0ffc00ef0403003bc1aec00ef0b9f003bc014400ef0687003bc013c00ef059d003bc01ac00ef059f003bc215c00ef0317003bc1d2c00ef06b9003bc1a8c00ef02ff003bc337400ef0ca3003bc0d9c00ef01e5003bc30c400ef05f5003bc0b5c00ef0b9d003bc0cbc00ef00770044c045c0113014b0044c044c011301210044c287401130baf0044c26e40113093b0044c28fc0113040d0044c21940113053b0044c04cc011307870044c1eac011304210044c10a40b2d00778631801de080a00778200801de174600778027801de0b3a00778651801de03ca007781b3801de1742007781ff801de08060077801d801de0d76007785cf801de07fa007781fd801de0dc600778682801de0002007785d5801de009600778373801de00a200778343801de0d7200778357801de174e0077828c801de135600778178801de071a00778594801de18b200778598801de06ba07728035c2e9c00d70c630035c2e8400d706f50035c215c00d703170035c1abc00d7074b0035c1a5c00d70b9f0035c337400d70ca30035c101400d704010035c2e8c00d703fd0035c0fec00d7020f0035c1d0400d705a30035c0cc400d700690035c105c00d700770035c0cb400d70a110035c2ddc00d705eb0035c2e7400d70a8f0035c327400d70ce30035c0074118d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb9f0025c337400970ca30025c1014009704010025c2e8c009703ff0025c100c009703670025c012c00a3059f0028c01dc00a30b9d0028c026c00a300510044c105c01130b8d0044c16ec01130baf0044c1bcc011300f504ff401de0702007785d3801de0e960077842a801de134600778106801de0326007785fa801de0a720077839d801de0342007780ab801de10a60077814e801de174e0077842e801de097a007781ce801de051e00778250801de10a2007780e88119200a30c630028c101400a304010028c2e8c00a3059f0028c2e7c00a300230028c043c00a30ba10028c1ae400a306bb0028c0bfc00a30cdd0028c0ff400a303fb0028c026c00a3031f0028c2ae400a3004f0028c044c00a3) (ReplayFast.packedGroup 2 0x98631800261742000985cf800260d720009866e80026080a00098200800261746000981fe8002605a6000980048012e0b46004b80078012e00d2004b86048012e082e004b808982b02001300090025c2e8400970c630025c1aec009706b30025c1abc009706970025c1bd40097))))
def a4 : List (Nat × Nat) := [(4,0x1c507f83e01c00c004f826410007101800bc03a011), (12,0xe106002700e2030), (14,0x76b07f03e0102071), (39,0x1c50b8030014809904001e40e203e01800bc03a011), (44,0x38a0fd070830015e0ad), (53,0xe283501760b705682a413e084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9383a08024e10e2009384488024e0326009382d18024e059e009380e98024e09520093855e8024e001e0093839d8024e0586009385018024e0562009380858024e12620a1a803bc2e9c00ef0b9f003bc337400ef0ca3003bc0b3400ef0c63003bc101400ef0401003bc2e8c00ef03fd003bc2e8400ef05bb003bc01a400ef09ff003bc2c1c00ef012504d54011e065e004786318011e080a004782008011e1746004780278011e0b3a004781608011e18da004785d08011e07fe004782018011e0d76004785cf8011e0d0e0047835c8011e174e0047866e8011e1946004781668011e07fa004781fd8011e081a0047820b8011e00ee004782cf8011e013a004783138011e008e009380a08024e027e009380a28024e160e0093850c82c0200ef0463003bc2e9c00ef0c63003bc2e8400ef06af003bc1d2c00ef0697003bc215400ef06f5003bc0c0400ef0ca3003bc101400ef0401003bc2e8c00ef03fd003bc11b400ef020f003bc27dc00ef0187003bc070400ef0891003bc12a400ef05a3003bc1be400ef02cf003bc0b0c00ef000f003bc0bdc00ef0667003bc1f2400ef0093029a4013e18da004f85d08013e07fe004f82018013e18c6004f835d8013e173e004f83438013e174e004f834b8013e10aa004f835c8013e0d5e004f837a8013e19ba004f86518013e080a004f82008013e1746004f81fe8013e07f6004f81698013e00ee004f8027802ce173a00b38054802ce015e00b384ff802ce0b7600b38206802ce082e00b38368802ce16ea00b385cc82b1a015f0b9f0057c008c015f0c630057c2e84015f06b90057c3374015f00eb0057c04940d6d00a985d3802a60e9600a98236802a606da00a98104802a60bc600a983cb81b72009f0b9f0027c008c009f0ba10027c0ffc009f04030027c318c009f06bb0027c1a1c009f06b90027c3374009f0ca30027c1014009f04010027c2e8c009f03fd0027c02a4009f040d0027c013c015f00a10057c0d9c015f07c102d1402a6173e00a98011802a618da00a985d0802a607fe00a98201802a618c600a9835d802a60d0e00a9835c802a619ba00a98222802a60bb200a982dd802a6175e00a983e6802a6086600a9857281e02009f0b9f0027c3374009f0c630027c2e84009f040d0027c105c009f00a10027c013c0153014b0054c0494140900778636801de1742007781ff801de080600778631801de0d76007785cf801de0d0e0077835c801de19ba00778202801de0802007785d1801de07fa007781fd801de135600778089801de024600778092801de13fa0b708004c006400130c630004c1014001304010004c000400130bab0004c34140013003b0004c2e9c00130ba10004c1abc0013074b0004c1a5c001308550004c1bd400130ba30004c0ff4001303fb0004c1b8c00130ca30004c217400130009003bc02a400ef06e7003bc13b400ef080d003bc268c00ef059f003bc2e7400ef00770057c1674015f02130057c3184015f07350057c21c4015f08910057c1244015f03c902ad401de174e00778631801de17420077837a801de10ba007785cf801de0d720077834b801de06020077866e801de194600778202801de0802007785d1801de07fa007785f8801de07fe00778201801de021e00778011801de00c20077803b802be013600af801c802be005e00af8075802be150e00af83e0802be140e00af8429802be0b4600af814d82a1201530ba70054c318c01530ba10054c1bd40153085d0054c1abc0153074b0054c1a5c01530ca30054c1014015304010054c2e8c01530bf10054c3174015300510054c167c015300890054c2e74015300770054c1674015302130054c27ec015308a30054c21c4015308910054c0f24015301930054c156c0a710089842e802260e960089842a8022613460089810680226132a008984bc802260326008984298022614420089829c80226044606dc803bc2e8400ef0c63003bc1aec00ef06b3003bc2e7c00ef0cdd003bc0ffc00ef0403003bc026c00ef00770044c102c01130b8f0044c2ea4011305bb0044c1bcc011300f504ff401de065e007785cf801de004600778087801de18c6007785d0801de0d720077817f801de19ba007785f8801de0bf600778550801de0bd60077816d801de00ee008980758022602260089828d8022612ea00898056818a200ef0c63003bc2e8400ef0cdd003bc2e7c00ef010f003bc17ec00ef05eb003bc008c00ef06b9003bc101400ef0401003bc2e8c00ef03fd003bc0fec00ef03ff003bc100c00ef05f1003bc1adc00ef0ce9003bc24c400ef0117003bc03841219005186318014617420051834b80146174e0051837a8014618ba005186518014607060051842e8014610aa005183578014617e20051823680146042200518144801461446095a8004c006400130c630004c1014001304010004c000400130bab0004c2e840013003b0004c2e7c001306b90004c1a8c001306b30004c1abc001306970004c2e9c001302ff0004c341400130ba30004c0ff4001303fb0004c1b8c00130cdd0004c0ffc001304030004c002400a306e70028c13b400a303170028c203400a309a30028c167c00a30b9d0028c0ca400a3032f0028c2eec00a3004b0028c287400a309b90028c277400a308f50028c24c400a308c50028c1ff400a306210028c341c00a305eb0028c2ed400a300ed0028c02ec16d9004b86318012e1742004b85cf8012e0d72004b866e8012e07fe004b82018012e088a004b80758012e0226004b80958012e161a09d08004c2e9c00130c630004c2e84001306f50004c2174001306af0004c1d2c00130b9f0004c1ae4001306970004c0bfc00130cdd0004c328c001304050004c100400130ba30004c0ff4001303fb0004c0ffc001304030004c00240097059d0025c084c009707410025c228c009708710025c2244009705a30025c064c009702cf0025c2af40097000f0025c01a4009705390025c105c009702c30025c042c00970b010025c144c009709310025c02ec1405) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9308027c318c009f04050027c1004009f0ba30027c0ff4009f03fb0027c011c009f06e70027c2e84009f03ff0027c100c009f06bb0027c2e7c009f06870027c1abc009f06970027c2e9c009f0cdd0027c1114009f02d30027c0184009f00af0027c04fc009f01130027c2744009f09a90027c16ec009f02d70027c1034009f089903684011e18da004785d08011e07fe004782018011e18c60047835d8011e173e004783438011e174e004783578011e0e960047834b8011e10aa0047835c8011e0dea0047817f8011e19ba004786518011e080a004782008011e1746004781fe8011e07f6004781608011e009e004782ce8011e10ae0047803b8011e082e004780238024e173a009381058024e14fa) (ReplayFast.packedGroup 2 0x3bc2e7c00ef0c63003bc2e8400ef0417003bc2e4400ef05bb003bc2ebc15fd0061818b8018618c6006185d080186173e0061835c8018605fe0061866e80186080a00618200801861746006181fe8018607f6006181ff8018608060061819680186142200618025801860bd60061850e801860d4e))))
def a5 : List (Nat × Nat) := [(4,0x1fe0c004e02000e2030), (35,0xe283f81f00e0060027c13208003880c003a011), (37,0x38a111070030010007903880e0060019), (39,0x1c507f03e01c00c0050027c10007101800bc03a011), (40,0xe283fc1f20e006002dc13e099), (48,0x1c5070030010007903881b80bc03c0180074032011), (59,0x7141f00e006002000f00500180080032011), (68,0xff07c83901a80cf05d827c132084), (84,0xe283781760b7054827c132084), (87,0x1c50b0830010007103700bc03a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd050000c00ec00030b9f0000c2e9c000306f50000c1a5c000306af0000c1acc000306b90000c21540003074b0000c000400130bab0004c0064001300090007c011c001f0c730007c31f4001f0c850007c1754001f00610007c00bc001f00670007c010c001f059d0007c229c001f05a30007c003c009f06e70027c13b4009f07a30027c0b0c009f08f10027c124c009f0c290027c082c009f02bf0027c0ca4009f0b9d0027c1e941299000f86318003e080a000f82008003e1746000f81fe8003e18e6000f85d08003e0dea000f86428003e1946000f84538003e0b46000f85d38003e10ae000f866e8003e0d66000f85cf8003e18fa000f82ea8003e00c2000f804a8003e00ba000f809f8003e0072000f83788003e07fe000f82018003e0d76000f83438003e05fa000f83578003e0e96000f834b8003e10aa000f85208003e0d46000f849e8003e0d82000f85598003e0b3e000f80078013e173a004f81058013e14fa004f82b58013e10e2004f84488013e0326004f80fd812a2001f000f0027c2e9c009f08570027c0bf4009f04250027c2154009f0b9f0027c118c009f031f0027c27a4009f00930027c1034009f009d0027c303c009f041d0027c08ac009d009382228024e0b76009383ec8024e08660093820f8024e116e009383b08109a009f031f0027c1094009f040d0027c304c009f05470027c166c009f05cb0027c067c009f058903004010e19ba004386318010e080a004382008010e1746004381fe8010e07f6004383718010e0076004380008010e1756004385d08010e0d66004385cf8010e0032004380048010e008e0043863e8010e0baa004380308010e00ce004380178010e18e6004383788010e1946004381c18010e190a004381ff8010e08060043835d8010e0d0e0043817e8010e1a0a004385d38010e0d5e004383a58010e0d2e0043842a8010e009e004383738010e09da0043818b8010e0086009385ce8024e1906009384568024e0b3e0093816b8024e03460093829e8024e130e009382988024e0926009381fb8024e0b46009381658024e06a6009381b38024e0a0e009384248135200870cdd0021c2e8400870c630021c1acc00870b9f0021c1754008700610021c019c0087002f0021c00e400870ba70021c1abc0087074b0021c1a5c008708550021c1ae4008706bb0021c0bfc008704050021c100400870ba30021c2fc4008703ff0021c100c008700430049c1e940127059f0049c115c012707210049c2264012702c30049c0b5c0127071b0049c18dc01270cf90049c17ac0127076704f04013e1946004f81c18013e18c6004f85d08013e0d2e004f837a8013e174e004f82028013e0802004f85d18013e127a004f83608013e1566004f82cf8013e0086004f85ce8013e16d2004f82b58013e04ae004f814f8013e1092049c8023c0024008f02fd0023c0064008f0c630023c1014008f04010023c0004008f0bab0023c2e84008f003b0023c2e7c008f06b90023c1abc008f06970023c1bd4008f0ba70023c3414008f0ba30023c0ff4008f03fb0023c1b8c008f0cdd0023c328c008f085d0023c3204008f09950023c2a04008f059d0023c2e74008f059f0023c21e4008f010f0023c008c008f032f0023c026c008f07c10023c168c008f03670023c011c009f004f0049c0e0c012700430049c31ec01270c250049c0f340127038d0049c154406f90043804d8010e173e004380118010e021e004385d08010e18c6004383598010e19ba004380308010e00ce0043856e8010e0a620043802a8010e008604568030c2e7c00c30c630030c2e8400c305f10030c1b540bd5004f85cf8013e021e004f86318013e1742004f835c8013e0d76004f83518013e0d66004f866e8013e07fe004f82018013e18f2004f820b8013e1722004f85c68013e0b76004f83798013e0b6a004f80338013e018a0b708023c318c008f04050023c1004008f0b9d0023c2e8c008f059f0023c026c008f031f0023c2e7c008f010f0023c2e84008f06b90023c1aec008f0bf10023c0ffc008f04030023c054c008f0ab90023c1f5c008f09e10023c0474008f00990023c257c12b10009800c8002618c60009820280026080200098000800261756000985d0800260076000985cf800260d720009835d800260d5e0009834b800260dea000985d3800261a0a000985d18002607fa000981fd800260dc60009866e800261946000981ff800260806000980048011e0d0e004786368011e008e004f83708013e0126004f82d18013e114e004f82ce8013e0046004f80578013e00c2004f84ff8013e09da004f82dd8013e081a004f802780286158e00a1816b80286113206d08049c31b401270ba10049c0ffc012704030049c318c012706bb0049c2e7c012706870049c1ae4012702ff0049c3374012704050049c100401270ba30049c0ff4012703fb0049c0cc401270abd0049c01a4012709ff0049c1034012700930050c176c014308650050c1f3c014301170050c044c0143011b0050c28641601009381988024e173e009386318024e080a009382008024e1746009381fe8024e07f6009385d08024e02820093809f8024e028a0093850c82c0200c30c6d0030c2e8400c303ff0030c100c00c30c630030c1aec00c30b9f0030c1a1c00c306b90030c1bd400c30cdd0030c008c00c300af0030c27fc00c305bb0030c103400c3004f0030c2b1c00c302d70030c028400c300a5067b4013e05fe004f866e8013e18c6004f85d08013e1732004f82ed8013e11a6004f8347817aa008f003b0023c0064008f00090023c31b4008f0ba10023c0ffc008f04030023c318c008f06bb0023c2e7c008f06870023c1014008f04010023c0004008f0bab0023c3414008f0ba70023c1abc008f074b0023c1ae4008f06f50023c2e8c008f03fd0023c0fec008f06e30023c3374008f0ca30023c011c009f06e70027c13b4009f004f0030c167400c308570030c01dc00c300610049c0cc40127032f0049c168c01270b9d0049c07940be9) (ReplayFast.packedGroup 3 0x19839d8006614ba0019820d8006618b60019810f8006610a2001981218006603a2001981e081812001f0ca30007c0d9c001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f03010007c2e84001f06970007c2e9c001f06f50007c2694001f01bf0007c1b9c001f01b90007c1b94001f06af0007c1d0c001f086d0007c233c001f0b9f0007c0ffc001f04630007c2964001f0c190007c108c001f09c50007c0dfc001f074d0007c08ac001f06510007c090c001f044104284002605aa000986518002618c600098202800260802000985d180026119a000984108167200030c630000c1014000304010000c2e8c000303fd0000c0fec000306e30000c337400030ca30000c2e840003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1985d0800660d2e001985d3800660dea0019816a800661946001984d280066037e0019837380066037200198372800660d5e001983a18006610da00198467800660dc60019866e80066100a00198605800660b3a00198038800660b46001981b38006619e60019802080066007e0019800780066173a001984c5800660aee001982cf800660e9a) (ReplayFast.packedGroup 1 0x6618c600198202800660802001985d18006607fa001981fd80066000200198004800660602))))
def a6 : List (Nat × Nat) := [(0,0x6002700e2030), (4,0xe203000e2031), (7,0x38a11c07703841800b0056824407601d), (12,0x1fe0e10600270122071), (48,0x5540e28440180030010007402200e), (73,0xed471736c9abc23810007e838019a06a01d80b403a011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7802d8001e0b3a000786008001e10ae0007816b8001e000e0033817e800ce004a00338103800ce07e6003380ec800ce0b3e003380e2800ce038600338428800ce0e7600338118800ce10de00338644800ce083600338360800ce11b20033838c800ce02d20033816181ce2004b0ba70012c318c004b0ba10012c1bd4004b08570012c328c004b03010012c1a5c004b06af0012c30e4004b04050012c1004004b0ba30012c0ff4004b03fb0012c2694004b01bf0012c1b9c004b01b90012c1b94004b086d0012c233c004b0b9f0012c1b8c004b0c190012c3034004b0aa90012c0704004b0bb10012c21bc004b075b0012c2144004b01d70012c0f24004b05530012c1d34004b073b0012c2a4c004b02230012c1204004b057904294001e05ae000780008001e0012000785d38001e18c6000785d08001e0dea0007842b8001e07fe000782018001e0d76000785cf8001e0d0e000782028001e0802000785d18001e07fa000781fd8001e0dca000784dd8001e0dc6000783738001e062e000783578001e0e860007835c8001e0d660007816a8001e19ba000786518001e059a000780128001e173a000781038001e07e6000782cf8001e0596000780e28001e0386000783fa8001e0652000783b78001e10a20007839d8001e05de0007815a8001e000e003385d7800ce13720033839f800ce081a003381fc800ce179e00338093800ce02520033836f800ce1216003384c2800ce0066004180418152a000f03290003c2394000f08bb0003c26f4000f062f0003c1b3c000f00830003c0464000f00070020c01fc008306bd0020c147c008303490020c0d040885000f80008003e0012000f86318003e080a000f82008003e1746000f81fe8003e07f6000f81808003e1742000f834b8003e174e000f837a8003e05aa000f86518003e134a000f80dc8003e0dca000f85cf8003e0032000f84dd8003e037e000f83738003e0d5e000f83a18003e119e000f83518003e0d66000f83718003e19ba000f81668003e07fe000f82018003e001e0041864880106003a0041817e801060b76004185d780106080e0041845d801060076004182d18010600e2004182ce8010618020041842b8010605ae004184c88010600820047801f8011e0106004780218011e173a004781038011e07e6004782cf8011e0596004780e28011e0386004783fa8011e12ba0047852e8011e0d7a004784288011e0e760047820d8011e066e004781188011e12520047810d810c200870c630021c1014008704010021c2e8c008703fd0021c0fec008706e70021c0c5c00870ba70021c2e84008706970021c21b4008706af0021c1bd4008703010021c233c00870ca30021c0ffc008704630021c1b3400870a590021c2aa4008702e50021c17ac008704230021c21bc008704f10021c0b6c0087039b04e4400ee174e003b8631800ee1742003b8357800ee0e86003b834b800ee0dea003b85cf800ee0602003b8651800ee080a003b8200800ee06ce003b83b6800ee187a003b8360800ee08be003b84cf800ee1832003b83a7800ee18b6083e8007c2e84001f03ff0007c100c001f0c630007c0004001f00090007c1aec001f0b9f0007c0064001f06870007c1014001f04010007c2e8c001f03fd0007c0fec001f03010007c1a5c001f0ba70007c1bd4001f02d50007c328c001f09a50007c06e4001f06e50007c26ec001f06e30007c06fc001f06e70007c0c5c001f06af0007c1d0c001f06b90007c1acc001f0cdd0007c0b34001f000f001dc167400770c01001dc215c007702d7001dc009400770b9d001dc081c007703f3001dc07640077059f001dc0b2c007701c5001dc070c007707f5001dc0ca400770bbd001dc21440077073b001dc33fc007703f7001dc2394007708bb001dc0bbc007702b5001dc168c007706df001dc26440077062f001dc1b3c0077005b001dc0fe4007700c3001dc046400770007001dc0c2c00770bd5001dc03040077051f001dc17ac00770347001dc0cdc007700b5001dc0d04121500258000800960012002585d38009618c6002585d0800960dea0025842b8009607fe00258201800960d76002585cf800960d0e00258202800960802002585d18009607fa002581fd800960dca002584dd800960d6600258357800960d2e002581808009605aa002583718009619ba0025823180096065e0025860c800961a02002585d8800960b46002581678009600b60025801d80096132200258364800960b5a002580128010e1176004385578010e175e0043839f8010e081a004381fc8010e0f5a0043809a8010e0dbe004380a381c7a00770c63001dc101400770401001dc2e8c007703fd001dc0fec007706e3001dc00c400770001001dc002400770463001dc0c5c00770ba1001dc2e7c007706b9001dc0bfc00770cdd001dc01040077003f001dc025c00770119001dc296400770461001dc147c0077054502f54003e1742000f81ff8003e0806000f86318003e0002000f80048003e0d76000f85cf8003e0032000f83438003e080a000f82008003e1746000f81fe8003e07f6000f81808003e0d2e000f85d38003e0dea000f816a8003e1946000f84d28003e037e000f83738003e0372000f83728003e0d5e000f84678003e0dc6000f866e8003e00e2000f82d18003e06ce000f86798003e0082000f801f8003e0232000f8007800ee173a003b84c5800ee0aee003b82cf800ee0e9a003b839d800ee12ba003b852e800ee138a003b8170800ee0836003b83b5800ee18b6003b8176800ee10a2003b8369800ee03a2003b817881812001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f03010007c2e84001f06970007c2e9c001f06f50007c328c001f09a50007c06fc001f06e70007c06e4001f06e50007c1abc001f08cf0007c2e7c001f02cd0007c0ffc001f04630007c11e4001f0a590007c1e2c001f000f001dc3064007702b7001dc108c007702e5001dc08ec0077037f001dc131c00770867001dc0ee40b49) (ReplayFast.packedGroup 3 0x6f50007c215c001f08730007c0b5c001f0bab0007c1a5c001f086d0007c0c04001f08cf0007c1acc001f0b9f0007c2fc4001f06e50007c309c001f049b0007c327c001f03f10007c26ec001f06e10007c0b94001f09910007c138c001f06cd0007c00fc001f05ab0007c2e74001f02e10007c081c001f064b02cf4001e0002000780048001e174e000786318001e17420007834b8001e10da000783578001e0dea000781808001e119e000785cf8001e05aa000782028001e0802000785d18001e07fa000781fd8001e0dc60007866e8001e1946000781668001e134a000783a18001e0372000780df8001e0dca000783738001e062e0007800c8001e001e0007817c8001e1872000782d18001e00e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1984398006605ae0019835980066173e00198371800660baa0019850480066060e0019815a800660f06001981fb8006616620019801c800660386001981ba800660c3a001981598254a001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f06e30007c1b9c001f03170007c2e84001f06af0007c2e9c001f073d0007c328c001f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1982cf80066063e001981fe8006607f6001986518006617420019834b80066174e00198180800660dea001983578006619ce001983738006606520019839e8006610ae) (ReplayFast.packedGroup 0 0x19863180066080a00198200800661746))))))
def a7 : List (Nat × Nat) := [(3,0xe10600270122071), (7,0x7141f80e106002c015e09e04e0260120020), (12,0x5540e283841800b605802bc15a09c02800ec040011), (18,0x1c507c83841800ba05802bc138091), (29,0x38a0fd06803001600ad048807c03a019), (33,0x1c508e04001f00e106002c015e0ac04c017807c03b010007c03a00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59f001cc0714007301c3001cc21440073073b001cc0bbc007302b5001cc05a4007306c1001cc108c00730cfb001cc33f4007300f1001cc050c00730033001cc0bf400730c73001cc31fc007303cd049e400ce174200338631800ce000200338004800ce0d4600338003800ce07fe00338201800ce173e0033852b800ce080a00338200800ce1746003381fe800ce07f600338371800ce19ba0033850b800ce150600338206800ce0c1207d68018c006400630ca30018c0004006300090018c0c0400630c630018c2e84006306970018c2e9c006306f50018c0b54006309a50018c001c006304d90018c0e0400630cdd0018c1abc006307430018c23440063043f0018c060c006304050018c100400630ba30018c0ff4006303fb0018c1b94006306e30018c0d9c00630a450018c05cc0063074f0018c293c0063056d0018c1b0400630a4b0018c167c0063083f0018c09f40063059d0018c30ec00630c7f0018c2f2417950019865180066000200198004800660602001986318006617420019834b80066174e0019837a8006605aa001984d280066000e0019826c8006607020019866e800660d5e001983a18006611a20019821f80066056e001983518006607fe0019820180066173e00198202800660802001985d18006607fa001981fd800660dca0019852b800660d720019837180066001e001985ce8006600620019801c8006618ba0019800c800ce18f6003e800cc318c00330ba1000cc000400330009000cc1a5c00330ba7000cc0c04003306f5000cc0b5400330ca3000cc269400330007000cc136400330039000cc317400330405000cc100400330ba3000cc00640067059d0019c218c006706af0019c234400670cdd0019c1d0c0067043f0019c0ff4006703fb0019c1b8c006703810019c003c00670b9f0019c340400670c1d0019c1b2c006702d90019c26740067059f0019c168c006702cd0019c3004006702d70019c1b9400670b9d0019c00c40067032f0019c0adc006706a30019c0ffc006704030019c295c006706b90019c1aec006706b30019c0bfc006708bb0019c00cc008306810020c041c008301090020c179c008307d70020c03840815003f8631800fe080a003f8200800fe1746003f81fe800fe07f6003f85d0800fe07fe003f8201800fe1262003f85d4800fe01c20770801cc318c00730405001cc100400730ba3001cc00640073059d001cc000400730009001cc2e9c00730ba1001cc1a5c00730863001cc1bd400730301001cc1abc007308d1001cc337400730007001cc1d0c007302d5001cc10fc007303fd001cc0fec007306e3001cc328c007309a5001cc136400730381001cc003c00730b9f001cc340400730c1d001cc1b2c007302d9001cc26740073059f001cc168c007302cd001cc3004007302d7001cc1a8c007303ff001cc100c007306e5001cc295c007306b9001cc1acc007302ff001cc00e4007f0111001fc31e4006500398631800e6174200398000800e600120039837a800e6194600398166800e6080a00398200800e61746003985d3800e60d5e0039800c800e618020039816b800e619ba00398003800e60e8600398180800e60d2e00398468800e605aa0039821f800e6134a0039826c800e6070200398007800e6173a00398351800e607fe00398201800e6173e003981fe800e607f600398372800e614ae0039835d800e60dc60039801c800fe020e003f8084800fe017a003f82f3800fe0fae003f847c800fe082e003f80788280a00730c63001cc101400730401001cc2e8c00730019001cc167400730001001cc002400730ba7001cc2e8400730697001cc218c007306f5001cc0c04007306af001cc234400730cdd001cc001c00730743001cc0b540073043f001cc0ff4007303fb001cc1b8c00730ca3001cc2694007304d9001cc0e040073000f001cc2e7c00730d01001cc3074007306cb001cc0b64007305a3001cc016c0073099d001cc167c007302cd001cc3004007302d7001cc2e74007306a3001cc0ffc00730403001cc1b9400730a57001cc1ae4007306b3001cc0bfc00730033001cc2ebc00730931001cc105c00730c99001cc280c007305eb001cc049414c900338631800ce080a00338200800ce173a0033818f800ce006200338197800ce056e003385d0800ce07fe0033845d800ce159e00338340800ce012e00338061800ce181e00338060800ce083a0033805b800ce02d20422800cc318c00330405000cc100400330ba3000cc0ff4003303fb000cc1b94003306e3000cc000400330cdd000cc001c00330009000cc2e9c00330ba1000cc1abc00330743000cc1bd400330301000cc1a5c003308d1000cc0b540033043f000cc328c003309a5000cc136400330381000cc003c00330b9d000cc00c40033032f000cc218c00330805000cc060c003302b7000cc1a8c003303ff000cc100c00330b9f000cc295c003306b9000cc0bfc00330071000cc01940033002d000cc027c00330a35000cc168c00330681000cc04640033008b000cc291400330079000cc2714003300b9000cc31dc003302ed028f4003e18c6000f85d08003e0012000f834b8003e174e000f84318003e100a000f81808003e0dea000f816a8003e1946000f84d28003e0306000f83578003e0e86000f84688003e080a000f82008003e1746000f81fe8003e1366000f82ce8003e00e2000f82d18003e06ce000f83a78003e0ae6000f82b68003e06b2000f84288003e0486000f80e88003e078206048003c318c000f0ba10003c0004000f00090003c2e7c000f06b90003c1aec000f06af0003c1a5c000f06f50003c2e9c000f03010003c0b54000f0cdd0003c328c000f04050003c1004000f0ba30003c0ff4000f03ff0003c100c000f00070007c2eac001f0c570007c01d4001f073d0007c215c001f05a30007c339c001f00590007c003c003305f5000cc310c003309f5000cc312400330b9d000cc1a1c0033059f000cc006400670baf0019c2ea4006704170019c1f2c0819) (ReplayFast.packedGroup 3 0x3381b3800ce02e600338527800ce138a00338680800ce0ada00338360800ce0b3e003385d9800ce0b3a00338428800ce0bca003384cb800ce005a00338177800ce18e600338078800ce028600328018c006400630cdd0018c001c006300010018c002400630ba70018c318c00630ba10018c1abc006307430018c1bd4006303010018c1a5c006308d10018c0b540063043f0018c0adc006306a30018c0ffc006304030018c2e7c006304050018c100400630ba30018c0ff4006303fb0018c1b9400630a570018c328c006309a50018c1364006306b90018c1acc006306e30018c0b3400630031001cc168c00730071001cc016c0073059d001cc300400730857001cc340c007303f3001cc0b5c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338200800ce0062003385ce800ce003200338651800ce000200338004800ce0602003385d0800ce0d2e003385d3800ce0dea0033816a800ce134a00338003800ce09b2003381c0800ce19ba00338357800ce0e8600338468800ce087e003380c1800ce1746003381fe800ce07f600338372800ce0d46003385cf800ce0dc6003381ff800ce0806) (ReplayFast.packedGroup 0 0x338631800ce080a))))
def a8 : List (Nat × Nat) := [(3,0x708300138071), (7,0x7f83001760b804882340e2031), (12,0x1fe0c004f0270122071), (24,0x1800bb04f0270122071), (25,0x1800ad04f0270122071)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f816a800fe1742003f8357800fe174e003f837a800fe1756003f803a800fe0b46003f8003800fe00e6003f800c800fe0066003f8018800fe116a003f85ce800fe065e003f8639800fe0d2e003f842a800fe0072003f8373800fe1946003f8180800fe13ea003f82cf800fe0652003f85dd800fe062e003f8636800fe19ba003f835a800fe0d8e0b94801cc318c00730ba1001cc1abc00730697001cc1bd400730ba7001cc0c0400730ca3001cc32ac00730a4b001cc3394007306c1001cc26d40e7500338651800ce114e06e08018c0004006300090018c2e7c00630ba10018c318c006306b30018c003c00630c270018c1014006304010018c2e8c006303fd0018c0fec006306e50018c1b8c006302d50018c001c00630c570018c2eac006300750018c01cc006300190018c1abc00630ba70018c1cf400630ca30018c1bd4006308570018c21cc006302d70018c168c006306b90018c1a8c006303010018c3374006303ff0018c100c00630c730018c00c400670b9d0019c13dc006708f90019c27dc006700f10019c050c00670bbf0019c273400670a05020b400c6093200318631800c6080a00318200800c61746003181fe800c607f600318371800c6003200318651800c60b46003181b3800c6174200318357800c6174e0031839e800c60dea0031842b800c610e60031816b800c60d2e00318180800c6059a003185f8800c608c6003183b4800c6070a0031851d800c607e6003182f4800c60be6003180ec800c60b3e003180e2800c6112e00318243800c60d820031822d800c61782003181df800c612fe003181ad800c606e20202800cc318c00330405000cc100400330ba3000cc0ff4003305a3000cc2e84003306af000cc2e9c0033073d000cc328c003306f5000cc215c00330873000cc1a5c00330301000cc0fec00330bf1000cc218c00330213000cc1b9400330c9f000cc1b9c00330ce5000cc32ac00330ced02444003e18c6000f85d08003e0002000f80048003e0d5e000f834b8003e0dea000f85d38003e0602000f816a8003e1946000f82028003e0802000f85d18003e07fa000f84688003e0032000f842a8003e0fc2000f83608003e08be000f84cf8003e001e00318018800ce0b460033860e800ce00e2003382ce800ce13ea00338437800ce044e00338112800ce04360033810e800ce0aae00338019800e60706003984a5800e606f204d28019c318c006704050019c100400670ba30019c0004006700090019c2e9c00670ca30019c0b54006700190019c0c04006703fd0019c00c4006705a30019c01c40067059d0019c27d40067059f0019c2e84006706af0019c1bd4006708b50019c2e740067031f0019c0b3400670c010019c0b5c006707e10019c267c006704810019c0ad4006700070019c003c00670c6d0019c0ffc006704030019c1aec00670b9f0019c1a1c006703fb0019c1a5c006709a50019c06d4006706e70019c108c006706b90019c1acc006706e30019c31cc006706bf0019c2e6c00670b950019c2e440067075503e3400c6000200318004800c6000e00318007800c618da00318631800c6080a00318200800c61746003181fe800c607f600318371800c60602003185d0800c60d2e003185d3800c60dea0031816a800c61946003184d2800c60032003180da800c60dce0031818b800c60fc2003184cf800c6056e0031822f800c607fe00318211800c60d820031842a800c60d5e003183a1800c611a2003185cf800c60d7200318359800c619ba00318201800c602ce003183a7800c6149e00318045800c6043e0031862d800c60b3e00318639800c610a200318177800c60062003385ce800ce065e003382e9800ce1262003383eb800ce172a0033820e800ce013a00338304800ce028206608018c214400630ca30018c0d9c00630bf10018c20fc006301d10018c1814006303c10018c1fbc0485000f86318003e1742000f80008003e0012000f834b8003e174e000f800c8003e10aa000f837a8003e0602000f83578003e11a2000f816a8003e080a000f82008003e1746000f8007800c605a200318038800c6182e059c8007c318c001f04050007c1004001f0ba30007c0ff4001f03fb0007c1b8c001f000f0018c2e740063032f0018c0004006300090018c2e9c006308050018c0c0400630ba10018c1a5c006306f50018c0b5400630ca30018c2694006300190018c06d4006306e70018c0c5c006307e10018c267c006302b70018c117c006303ff0018c108c006306c10018c2154006306af0018c1d0c006308d10018c001c00630b9f0018c0bfc00630cdd0018c0b3400630bf10018c168c00630aab0018c0d9c0063074f0018c293c0063008b0018c01e40063059d0018c087c00630c5b0018c167c006304e90018c31dc006300650018c090c006308510018c0ca40063031f0018c026c0063022d0018c0f04006303cb0018c0f1c006308530018c3234006304bb0018c29dc006303750018c0bdc006302cb0018c1aa40063007d0018c0bb4006300810018c047c0063050d0018c02e40da5000f80008003e0012000f85d38003e100a000f816a8003e18c6000f86518003e1742000f800c8003e0fc2000f84cf8003e0d2e000f842a8003e0d5e000f83a18003e000e000f837a8003e080a000f82008003e1746000f81fe8003e17e2000f845a8003e132a000f8007800c60b3a003181c1800c600e200318274800c600f205a2800cc000400330009000cc2e9c00330c63000cc2e84003306af000cc1d0c00330301000cc1a5c003306f5000cc0b5400330ca3000cc2694003308d1000cc001c00330cdd000cc0b3400330405000cc100400330ba3000cc0ff400330bf1000cc10fc003304d9000cc060c00330381000cc0064006300310019c00cc007305a3001cc01c40073059d001cc300400730857001cc13dc007301c1001cc2ec400730509001cc2ab4007307df001cc0d740073036f001cc0ddc007306ab001cc1cec0073048d001cc062400730a3d001cc0a640e2d) (ReplayFast.packedGroup 3 0xba10000c0ffc000304030000c1b8c000300010003c0b54000f00090003c0c04000f0b9f0003c2e9c000f06f50003c1a5c000f06af0003c1acc000f06bb0003c1ae4000f00070007c003c00230bab0008c315c002300750008c01cc0023073d0008c215c002308730008c168c002302d70008c006400230c6d0008c00cc00230c730008c00c4002308550008c22d4002309f50008c2e740023059f0008c0cbc0023031f0008c00e4002306e70008c0c5c002303290008c2eec0023003f0008c17ac002300110020c174c008309310020c2e54008309c70020c28240083014103c1400fe0002003f8004800fe18c6003f8202800fe0802003f85d1800fe07fa003f81fd800fe0dc6003f8007800fe18ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x781c58001e03d2000780b78001e0602000785d38001e0dea0007834b8001e0d5e000782ff8001e0ae2000784cf8001e1526000784688001e10ba000784318001e0e86000784338001e046a000781198001e0e9a000781218001e06be000781f78110200030cdd0000c328c00030c630000c1014000304010000c2e8c000303fd0000c0fec0003) (ReplayFast.packedGroup 0 0x1e1946000786318001e1742000781b38001e1046))))
def a9 : List (Nat × Nat) := [(0,0x300138071), (3,0xff06002b413a091), (12,0x38a0ff07003001600af04800b805801d), (25,0x3f81f20e406002bc15a011), (28,0x7141bc0c005802bc15a099)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8072800fe1332003f834f82e420053000f0014c0004005304150014c0e1c00530ca30014c10440053037f0014c1834005304670014c00a4007f036b001fc2c64007f0863001fc01fc007f003f0040c0bf401030c770040c0f4c1055007f820a801fe070e007f8208801fe06fe007f8233801fe06c6007f83f482602007f0c63001fc1014007f0401001fc2e8c007f0ca3001fc2384007f059d001fc3194007f0411001fc0dfc007f0467001fc0004007f0415001fc0e1c007f036b001fc2c64007f0863001fc1bb4007f060d001fc0024007f0413001fc103c007f0007001fc2fc4007f0ba1001fc0ffc007f0743001fc00fc00ff0423003fc091c00ff0171003fc240c00ff0cd7003fc01f400ff044f003fc071c00ff01ed003fc1cec00ff06eb003fc08ac00ff0199003fc07fc0999007d820a801f6070e007d81d9801f6076a007d81d8801f61462007d80d48133a00eb00cd003ac2a2400eb052f003ac013c00eb0419003ac03cc00eb0139031c400fe0e86003f8651800fe0822003f81bf800fe08ce003f8000800fe082a003f81c3800fe06d6003f858c800fe18c6003f8202800fe0802003f85d1800fe11c2003f82ce800fe0e16003f8003800fe059a003f8473800fe0c1a003f81fe800fe07f6003f8162800fe1292003f8004800fe106e003f8207800fe0b46003f866e800fe1742003f81ff800fe0806003f8064800fe020a003f8020800fe0836003f8125800fe02be003f852a800fe13ae003f8165800fe05e6003f828c800fe023a03dc8014c003c0053060d0014c1054005304130014c0004005300650014c00a4007f02fd001fc2f8418ed00298651800a6000200298007800a600ca00298039800a606ca0029820a800a6070e00298014800fe04ce003f8123800fe11be003f801f801d602aa073a8014c328c005300010014c003c005300650014c01cc005307430014c318c005304050014c100400530ba30014c23840053059d0014c001c005302cd0014c239c0053060d0014c0ff4005303fb0014c0b14005309490014c0024005308370014c103c005305a30014c337400530ba10014c0ffc005304030014c108c00530029003ac010400eb024b020d401ce06ca0073820a801ce070e007384c0801ce072e0b408032c328c00cb0bf10032c2cac15a5003f8631800fe080a003f8200800fe1746003f8651800fe11c2003f82ce800fe001e003f8632800fe0002003f81b2800fe0e86003f842e800fe082a003f81c3800fe0e16003f8376800fe000e003f8166800fe11ce003f8306800fe07fa003f81fd800fe058a003f84a4800fe0012003f841b800fe0826003f8208800fe081e003f82d1800fe17e2003f85d0800fe007e006580bd8019600ca0073820d801ce005200738133801ce042a0073846f801ce0e3a007384a0801ce19be073a8014c31940053054d0014c0024005304150014c104400530c630014c1014005304010014c2e8c005303fd0014c168c005300010014c3374005303fb0014c2e84005303ff0014c100c005304230014c0324005300730014c0b9c00530029003ac14bc00eb0683003ac035c00eb041702dd400a60e160029841b800a6082600298078800a601e6002983c8800a60c3600298364800a608de0029801481dda00e7085d0039c0e1c00e70bf10039c29bc00e70bf30039c13a400e702690039c0f54101d0065800080196070e0065866e8019618c6006585f8801961742006581ff801960806006580668019601aa006580208019608460065851c8019605860065810080196009e006581738019612b6006581ea8011a009f03df0027c03c40a5d004785f88011e15e6004784ad8011e052209048020c041400830cd30020c04540083011b0020c1c1c008303250237400fe0002003f81b2800fe0722003f83a1800fe18c6003f8202800fe0802003f85d1800fe1946003f8470800fe0b3a003f8306800fe0012003f820a800fe0826003f85d0800fe07fe003f8201800fe12ee003f8445800fe0aca003f815b800fe0846003f839d800fe0192003f8082800fe1202003f808d800fe19a6003f81ed800fe0836003f8176800fe043e096e8007c318c001f04050007c1004001f0ba30007c328c001f08e10007c1674001f00010007c1054001f03870007c1c2c001f00070007c0b34001f08e70007c0ff4001f03fb0007c0b14001f09490007c0024001f08370007c104c001f040f0007c168c001f0cdd0007c2e84001f03ff0007c06f4001f000f001fc10bc007f010f001fc00b4007f07bf001fc145c007f006d001fc0474007f006f001fc0fa4007f02c3001fc1584007f0423001fc114c007f046f001fc32c4007f032503834003e0002000f80de8003e082a000f81c38003e1946000f82088003e06fe000f82338003e000e000f81268003e001e003f81b5800fe1632003f8018800fe0022003f80b1800fe02aa07fe8018c06f4006304110018c0dfc0063060d0018c119c006304150018c260c19a9001186518004606d60011863180046080a0011820080046174600118470800460b3a0011800080046082a001181c3800460822001181bf8004607fa001181fd80046058a001184a48004600120011820980046081e001182d18004619ba001185f8800461742001181ff800460e860011866b80046093e0011821180046056e001180b280046020a0011839d800461202001180e38004600be0011852d80046089e0011820d8004607660011838380046057a0a308007c0934001f00010007c06f4001f0ca30007c0044001f000f0018c058c0063015503ff40046037a0011820a80046186e001181c88319a001f0c870007c0bf4001f024d0007c1534001f00010007c06f4001f0c630007c1014001f04010007c2e8c001f0ca30007c2384001f059d0007c1834001f00090007c104c001f03fd0007c001c001f05a30007c2e84001f03ff0007c100c001f07430007c335c001f0ab10007c127c001f04230007c106c001f02b70007c0414001f09010007c046c19a5) (ReplayFast.packedGroup 3 0x6f50014c1a5c005303010014c234400530b9f0014c000400530ca30014c0b34005304050014c100400530ba30014c0ffc00530bff0014c06f4005309cb0014c0b54005301e70014c058c005309770014c335c005302fd0014c1674005302b70014c0594005308c10014c1b0400530cbb02114003e18c6000f82028003e0802000f85d18003e07fa000f81fd8003e0dca000f80008003e000e000f81628003e19ba000f86518003e059a000f85d08003e07fe000f82018003e081e000f82098003e082a000f80048003e1032000f84a48003e11c2000f83068003e11ce000f83858003e0fea000f82ce8003e001e00298014800fe085e003f8087800fe005a003f828b800fe0f7e003f8036800fe17b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f837a800fe0d2e003f8180800fe11a2003f85cf800fe0002003f8651800fe080a003f8200800fe1746003f81ff800fe06c2003f80dd800fe0702003f80ae800fe1256003f846b800fe135a003f84bb800fe19ae003f816a800fe0b3a003f815b800fe02ca003f8460800fe197604228014c2e9c00530c630014c2e84005306af0014c1d0c0053) (ReplayFast.packedGroup 0 0x3f8014800fe174e003f8631800fe1742003f8357800fe0e86))))
def a10 : List (Nat × Nat) := [(7,0x3880ff0600278122071), (8,0xe203941a00cf06002b014009104402100e201f), (20,0x38a0e106002440e202d), (24,0xe203841a80cf0548274122085), (31,0xe283e018009904882000e202d), (32,0x1abc1f0080038813409203c01b80c005e02d015008003e019), (35,0x1fe0fa07c03d01dc0e4070037819a0c005f02ec16e09d), (39,0x10006102f01600a003e010007c034016), (50,0xe203fc1c80e006a033c18009d), (57,0x3880d50548274122085), (58,0xed20fc07c02ec10007103701840bc05802480f8076030016808003e016), (62,0x1c407483941a00cd054828413a08c), (63,0x3880e50548274122085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cb0047c0cfc011f003700474012617420049863180126001e0049835980126080a00498200801261746004981fe8012607f60049837280126173e00498000801260602004985d3801260dea00498003801260b4600498014801260d2e0049804180126197a0049845d80126131a00498357801260e86004984318012610ba004984688012619ba0049865180126059a0049804f801260b3a0049860080126135a004980f38012613660049816b801260376004985e380126173a00498554801260dce004983fa801260566004980af8012602aa004983e880126048600498194801260d9e00498338801260836004981fb8012600c60049816c80126064a0049806a801260afe0049830b80126009207d6804fc2e84013f0c63004fc1acc013f0405004fc1004013f0ba3004fc0ff4013f03fb004fc1b94013f0b9f004fc22ec013f0029004fc1a8c013f0697004fc2e9c013f0001004fc3374013f0ca3004fc0ffc013f0403004fc2a54013f00a3004fc261c013f006d004fc2684013f06f7004fc0d84013f01bb004fc0e04013f015d004fc0afc0959008386318020e1742008380078020e0d5e0083837a8020e174e008382028020e0802008385d18020e07fa008380008020e000e008382d18020e1946008380418027e0b3e009f80528027e0b3a009f80388027e18c6009f82028027e0802009f85d18027e07fa009f81fd8027e0dca009f80078027e173e009f86518027e174e009f85d08027e0dea009f83578027e0106009f82cf8027e014a009f82ce8027e005a009f834b8027e152a009f80008027e0602009f84688027e0e86009f804e8027e0dce009f80038027e0b46009f80148027e10c6009f842e8027e0d72009f835d8027e19ba009f83218027e0142009f862f8027e156a009f82058027e173a009f804f819ea014b01e704ce40286174200a1866e8028618c600a1800780286173e00a1835c802860d7600a1820280286080200a185d18028607fa00a181fd80286194600a18000802860d5e00a1837a802860d2e00a185d380286060200a18468802860e8600a18041802860b3e00a1804e802860dce00a18003802860b4600a18014802860c8600a1820b802860dca00a184c68028610c600a1842e8028617e200a181ff80286080600a1854a80286005a00a1856080286023200a1808e80286024a00a1847b80286136200a184e180286131e00a1816b80286013e00a183a480286173a00a182748028606da00a185798028616e600a181498214a013b015d03d74020e0002008386518020e18c6008382028020e0802008385d18020e07fa008381fd8020e0106009d815f802760fea009d81b080276037603d88041c318c010704050041c100401070ba30041c0ff4010703fb0041c1b940107000f0041c2e8401070b9f0041c0004010700070041c168c010700290041c263401070ba70041c1bd40107085d0041c1a5c010706af0041c0c04010708d10041c1ae4010706bb0041c1acc010702ff0041c337401070ca30041c0b3401070083004ec3044013b0c5f004ec1b9c013b0095004ec0b74013b05eb004ec026c013b02d5004ec01c4013b005b004ec2f1c013b0c01004ec0acc013b074d004ec0b5c013b02b5004ec0274014305490050c0354014300ed02c24027619ba009d863180276080a009d8200802761746009d81fe8027607f6009d85d08027607fe009d820180276088a009d8498802760866009d85cc802761176009d84de8027610ca009d8338802760232009d822480276015a051e804dc318c01370ba1004dc101401370401004dc2e8c013703fd004dc0fec013706e5004dc1b9c01370095004dc0b74013705eb004dc2e7c01370029004dc2634013706f5004dc1a5c01370ba7004dc1abc01370301004dc2344013706b9004dc1aec013706b3004dc337401370ca3004dc0b3401370643004dc102c01370103004dc02640137059d004dc3004013701e7004dc0b5c01370bc7004dc0acc0137074d004dc0ad40137009b004ec1524013b00d5004ec03b40b09009b866e8026e18c6009b82028026e0802009b85d18026e07fa009b81fd8026e1742009b81ff8026e0806009b82228026e1262009b82198026e1732009b84de8026e10ca009b808c8026e089207fa804cc2e9c01330b9f004cc2a540133002d004cc1c0c01330119028c402561742009585cf802560052009584c68025618c60095834b802560dea009585d3802560602009580008025619ba0095865180256080a00958200802561746009581ff802560d8200958211802560e02009582ce80256005a009582c180256023207028041c003c0107046d0041c318c010704050041c100401070ba30041c0ff4010700010041c001c010705a30041c00a401070ba70041c2e84010706af0041c1d0c010706f50041c1a5c010703010041c234401070b9f0041c1ae4010703fb0041c1b9401070cdd0041c328c010702cd0041c0ffc010704030041c00fc010706e70041c0204010702d50041c01c401070bc70041c3004010702b30041c057c010701550041c1d34010702d70041c106c0107069b0041c156401070abf0041c2734010702d90041c105c01070bc50041c03ec010700d90041c02c40a6d0081863180206080a00818200802061746008181fe8020607f60081801f802060dce00818372802061742008185cf802060052008184c6802060d720081835d802060dea0081866e8020607fe0081820180206088a0081832180206082e008180408020e05ba008382f58020e01f60083806c8020e0ec6008382198020e1732008384328020e0892008383fd8020e022a008380988020e0cb2008381938161a01030c630040c2e8401030b9f0040c1ae4010306970040c1bd401030ba70040c0c04010304050040c100401030ba30040c0ff4010303fb0040c1b94010300010040c328c010303ff0040c1b04010304230040c1c04010301050040c167401030bc30040c32e401030a950040c00b401030ac10040c047419e9) (ReplayFast.packedGroup 3 0x35801a800de006e008f855781bda00930ba10024c318c0093000f0024c1acc009304050024c100400930ba30024c0ff4009303fb0024c1b9400930b9f0024c0004009303010024c2e9c009306f50024c001c009305a30024c00a4009306970024c020c00930cbd0024c22ec0093098d0024c1abc009307430024c2344009306a30024c0bfc00930cdd0024c328c009302cd0024c0ffc009304030024c0124011f02d50047c01c4011f01110047c24ac011f0bc70047c1674011f0c010047c1b9c011f07f50047c0acc011f015f0047c26cc011f02d70047c0ca4011f05250047c1b3c011f06710047c106c011f0b9d0047c025c011f00c30047c0c8c011f03210047c0354011f00d30047c245c011f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35837a800d60d2e00358357800d60d6600358351800d611a20035842e800d610c6003583a1800d6005200358041800d605fa0035865e800d6117600358024800d60b3e0035804e800d6014a0035853a800d60e9200358382800d60dce003582ce800d6173a0035816b800d618060035817d800d600e20035854a800d60a2e003585dc800d600da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf85d18003e07fa000f80008003e000e000f82d18003e19ba000f86518003e07f6000f85d08003e07fe000f82018003e0dca000f8007800d60602003585cf800d6174e) (ReplayFast.packedGroup 0 0x3e18c6000f82028003e0802))))))
def a11 : List (Nat × Nat) := [(7,0xff0600278122071), (64,0x7141f00c004f024410007101b80c005a016), (74,0x38a0cc060024410007101b80b403e019), (76,0x197438a0d404882000e206c02f014006e030017808003e019), (77,0x7141f80c004f026012208003880dc06002d), (78,0x6802dc15209d04c824411c084), (79,0xaa81c5060027812207101b80c005e02d), (82,0x7f839019e0b705782a4122084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8185d88020605ae0081820d80206173a0081842d802060eb6008184e680206177e0081820b8020601f600818334802060a3e008180a5827ba00570c630015c1014005704010015c2e8c005703fd0015c00040057000f0015c0fec005706e50015c00d4005700370015c00fc005705a30015c328c00570ba10015c1abc005706970015c0c04005708d10015c1d0c0057059f0015c0274005706e70015c00a4005703ff0015c100c00570b9f0015c1aec005706870015c26ec005706b90015c1acc005702ff0015c3374005706430015c00ac0103059d0040c26b4010308570040c079c010301c10040c28ec0103017b0040c2f1c01030bb10040c2e740103099f0040c057c010301550040c1d340103085b0040c106c010302b50040c1d6c010304170040c332401030ceb0040c0cb4010301150040c04641311002b8007800ae1742002b866e800ae18c6002b8202800ae0802002b85d1800ae07fa002b81fd800ae0dca002b801a800ae173e002b835c800ae0d76002b8651800ae0002002b8357800ae0d2e002b8180800ae11a2002b83a1800ae006e002b82cf800ae013a002b8373800ae007e002b82d1800ae0052002b8321800ae081a002b81ff800ae0806002b8343800ae1376002b817f800ae05a6002b8016800ae014e002b8015802060092008182f58020608460081816d8020602e200818135802060102008380418023e173a008f826e8023e0bfa008f84898023e0efa008f82638023e023a008f81788184a010703cd0041c0dfc0107036d0041c181c010708510041c21ac010708490041c0a2c010701f10041c130c0107039f02574020618c6008185d080206173e0081835c802060d760081866e80206082e008186648020619d60081854480206023a098e8024c029c00930b9f0024c00b4009306310024c0ffc009304030024c1114009301050024c160c009307b50024c1fb4009301250024c0d1c009307b90024c1c4413a1003f8651800fe18c6003f8202800fe0802003f85d1800fe0b3e003f81bf800fe0602003f85d0800fe06ce003f81c5800fe03d2003f80b7800fe0bfe003f82b8800fe14f6003f84c5800fe133e003f81e1800fe046a003f8433800fe0e56003f826e800fe10d6003f83fc800fe06be003f80f9800fe06e2078c801bc318c006f0405001bc1004006f0ba3001bc0ff4006f03fb001bc1b94006f0035001bc00a4006f0ba1001bc1abc006f0743001bc1a5c006f0301001bc2344006f000f001bc0004006f0ca3001bc0b34006f046d001bc00dc007f02d5001fc22fc007f092b001fc2f1c007f017b001fc1b9c007f015f001fc117c007f074d001fc106c007f022b001fc00fc009305a30024c01c40093059d0024c3004009304f70024c06641221003f8007800fe1742003f85cf800fe1376003f8180800fe0002003f866e800fe1946003f8631800fe080a003f8200800fe1746003f81c5800fe0bfe003f82b8800fe1336003f81af800fe046a003f82ce800fe0f1a003f8016800fe057a072c801bc318c006f0405001bc1004006f0ba3001bc0ff4006f03fb001bc1b94006f0035001bc11b4006f0029001bc2e84006f03ff001bc100c006f000f001bc2e7c006f06bb001bc1a1c006f06af001bc1d0c006f0697001bc0c04006f08d1001bc26ec006f0001001bc3374006f0ca3001bc0b34006f0037001fc168c007f003f0024c1b9c009307f50024c026c009300950024c09ac009300490040c0204010703cd0041c167401070c010041c215c010701e70041c13dc010703f30041c181c010701c504284012618c600498202801260802004985d18012607fa004981fd801260fea004985d0801260d460049834b80126173e004983728012607fe0049820180126005a004980518012613420049833f8012600da0cf4801fc318c007f0ba1001fc1abc007f0697001fc0c04007f0001001fc328c007f0361001fc06ec007f003f0024c25ec00930cd90360400de005200378631800de080a00378200800de1746003781fe800de07f600378372800de001e003785d0800de173e003784dd800de0d7200378357800de0d2e00378180800de00020037866e800de1946003781b3800de0716003780f4800de02de00378242800de1256003785e3800de05e200378373800de0e9a0037804c800de1336059c8014c000400530ca30014c0b3400530c630014c1014005304010014c2e8c005303fd0014c2ffc00530029001bc07a40b4500358007800d600020035866e800d608260035820a800d60c1a0035801a800de05fa00378638800de18e600378132800de17c2003780de800de049a00378436813ca006b0009001ac003c006b0001001ac328c006b0b6b001ac00d4006300730018400d6001200358007800d616d600358126800d60002003580de800d618c600358202800d60802003585d1800d607fa00358651800d61046003582d1800d611c2003582ce800d6059a00358473800d60c1a003581fd800d6058a003584a4800d6106e0035820a800d6082600358207800d619ba003585d0800d607fe00358201800d6088a003582ec800d60e860035866b800d612ee00358211800d6056e003580b2800d6020a00358020800d612020035839d800d6083600358031800d602360035810f800d60f22003584b7800d605da0035828e800d6021a00358344800d6081a003583c0800d6168a003585d78276a001f00010007c0b14001f0ca30007c318c001f04050007c1004001f0ba30007c0ff4001f03fb0007c2e84001f03ff0007c001c001f05a30007c003c006b02c7001ac2204006b07db001ac06cc006b0301001ac2e7c006b0ba7001ac1bd4006b0697001ac1abc006b06b3001ac3054006b0029001ac1b04006b0423001ac117c006b08ed001ac26b4006b0ae9001ac2344006b017d001ac2034006b02d5001ac0414006b02d7001ac1674006b0b9d001ac25dc006b059f001ac2a54006b02b7001ac0594006b08c1001ac2404006b0cbb001ac01bc006b0cbd001ac1a4c130d) (ReplayFast.packedGroup 3 0x405001bc1004006f0ba3001bc1674006f0c01001bc26b4006f01e7001bc13dc006f01d9001bc06ec006f017b001bc2f1c006f099f001bc1d34006f022b001bc06640999002b8631800ae080a002b8200800ae1746002b81fe800ae07f6002b8372800ae006a002b8014800ae1742002b81ff800ae0806002b8007800ae173e002b835d800ae0d0e002b8357800ae0e86002b834b800ae0602002b8468800ae1376002b835c800ae0d46002b8000800ae19ba002b8651800ae059a002b801b800ae0b3e002b804e800ae0dce002b801f800ae0b46002b80158016e05aa005b80388016e00b6008185e3802060b3a00818600802060566008180af8020602aa0081822f8020610ae008180e0802061476))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37801a800de005200378007800de005600378639800de174200378357800de0e8600378651800de07060037817e800de0d2e0037863f800de0002003781c7800de115e00378045800de0b460037863e800de08da0037801b800fe00e2009e801bc318c006f0ba1001bc1abc006f0743001bc1a5c006f0301001bc2344006f0ca3001bc0b34006f) (ReplayFast.packedGroup 0 0xde18c600378202800de0802003785d1800de07fa003781fd800de0dca))))
def a12 : List (Nat × Nat) := [(7,0x7f8300122071), (20,0x1c50708300122071), (21,0x39019e0c004f0244100071), (24,0x7101c20cf0548274122085), (26,0x7101c80cf06002440e201f), (27,0x39019e0c004f02440e2037), (36,0x65d0e2838010007f03881b80c805e028013406002f016808003e019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8202800ae0802002b8004800ae1756002b8632800ae01a2002b85d1800ae1486002b841b800ae19ba002b85d0800ae07fe002b8201800ae0c3e002b85c9800ae0816002b85d4800ae0b76002b83dd82d32001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f06e50007c0004001f04150007c0e1c001f040f0007c328c001f0bf10007c2e84001f03ff0007c226c001f08e90007c2b9c001f07f50007c003c005702d10015c0044005704230015c0914005702630015c00a40057059d0015c325c0057073d0015c0d8c00570b410015c05dc0057054f0015c0e5c0e3900298207800a618c600298202800a60802002985d1800a607fa002981fd800a600020029844d800a60dce00298194800a60e1600298004800a6175600298521800a6106e0029820a800a608260029866e800a619460029800f800a6009a00298350800a616fa00298394800a6105200298037800a6026e002985c2800a60c720ba88008c318c002304050008c100400230ba30008c0ff4002303fb0008c00040023089b0008c1b9c0023070b0008c002400230bab0008c290c002304150008c104c0023040f0008c3374002300cb0008c004c002301050008c00440053059d0014c325c005302b90014c238c0053003d0014c01740053058d0014c0234094d0011863180046080a00118200800460012001185d58004600260011806580046081e00118194800460e16001185d18004614860011841b8004608260011866e800461946001181fe80046003e00118026800460fe20011835082df2001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f00010007c226c001f06e70007c09b4001f085d0007c1bb4001f06e50007c1054001f03870007c0024001f0bab0007c290c001f04130007c1044001f040f0007c328c001f02cd0007c2e84001f05a30007c20cc001f03670007c003c002301790008c31a4002308510008c0a44002306550008c12f40023041b0008c0804002300cf0008c00140023081d0008c0af40ce9000f86318003e080a000f82008003e0012000f85d58003e1746000f81fe8003e07f6000f83728003e1946000f81668003e1066000f800f8003e0b46000f84188003e06ce000f82078003e0002000f844d8003e0fea000f83738003e190e000f842e8003e0a9a000f83858003e082a000f81c38003e0822000f81bf8003e1486000f82338003e19ba000f85d08003e07fe000f82118003e1856000f80658003e0726000f81b28003e04c2000f836d8003e105e000f8007800460492001181398004608360011865980046000a0011816181f92001f026d0007c1bb4001f054d0007c1054001f03870007c119c001f05b10007c2c24001f043b0007c0a8c001f01d10007c0f04001f02050007c069409050009800080026058a000986518002618c600098202800260802000985d18002607fa000981fd8002617e2000985d08002607fe0009800780026001200118163800461102001183ed8004603660011818080046173e001185d3800460dea0011834b800460d5e0011860a80046005200118360800460846001184d68004619de0011860d8004611a20011822f8004602fa0011842a8004605aa001182ce800460b46001180cb8004612fa0011824980046056e001180b28004611820011865d80046031a0011817e8004618fe001185e98214a0013000f0004c318c00130ba10004c00b40013002b0004c1bd40013060d0004c004400130c730004c318c00130ba10004c00b40013002b0004c1bd40013060d0004c003c00130bf10004c0044001304e70004c1014001304010004c2e8c001303fd0004c328c001308230004c168c001308e10004c1674001303fb0004c103c001300010004c2064001307f50004c1b940013070b0004c0b34001308e70004c0b14001309490004c0024006b0847001ac104c006b03af001ac0eb4006b02bb001ac3374006b03ff001ac100c006b0445001ac1024006b0c65001ac00d4006f0423001bc18fc006f0be5001bc2eb4006f05bb001bc1f64006f0bef001bc33c4006f042d001bc2e5c006f0c4b001bc04f416a500358631800d6080a00358200800d6174600358651800d6174200358016800d600560035837a800d611c2003582ce800d607fa003581fd800d60dca00358008800d618ca00358007800d607fe00358201800d605d200358344800d61046003582d1800d6059a00358473800d60c1a00358000800d6058a003584a4800d600120035841b800d6082200358207800d619ba00358064800d6020a00358020800d60a320035820d800d6023a003580af800d614aa003581658204200230ca30008c00b40023002b0008c0dac00230c630008c2e84002306f50008c119c002300010008c1054002303870008c10440023037f0008c2c6400230bf10008c003c002303af0008c0eb4002308e10008c13840023007f0008c1d0c0023054d0008c208c002308190008c1014002304010008c2e8c002303fd0008c0fec002306e50008c06f40023024d0008c21b400230011001ac335c006b0977001ac08fc006b015f001ac05940fa5002d8631800b6080a002d8200800b61746002d81fe800b607f6002d8372800b6001e002d8000800b6058a002d866e800b61946002d8166800b61742002d81ff800b60806002d8222800b60bb2002d85d3800b6085e002d8207800b60826002d820a800b60012002d840c800b61292002d8470800b61046002d8306800b611ce002d8385800b60fea002d82ce800b6021e002d8016800d60f7e0035828b800d600da00358381800d601d20035847d800d60d3e07808015c318c005704050015c100400570ba30015c0ff4005703fb0015c1b940057000f0015c000400570ca30015c2e84005700350015c0c04005706970015c00a40057002b001bc0bf4006f0c73001bc31fc006f0383001bc0f34006f038f001bc00dc007f059f001fc24cc007f090f001fc09ac007f025f001fc1b04007f0853001fc0a340a01) (ReplayFast.packedGroup 3 0x3f001bc1cec006f0157001bc28f4006f025d001b400fe06ca003f81b4800fe02b2003f80bb800fe043204d6801bc1044006f0ca3001bc2fc4006f0157001bc071c006f0189001bc28f4006f07df001bc210c006f025b04a8400d6002600358082800d60d220035802e82402005b00010016c0194005b03650016c2174005b06ed0016c1054005b03870016c328c005b04110016c0dfc005b04670016c104c005b02cd0016c318c005b04050016c1004005b0ba30016c0ff4005b0bf10016c2e84005b03ff0016c168c005b08330016c0d9c005b0c3f0016c2cbc005b02f50016c0f44005b04e90016c29bc005b02e70016c00ac005b04230016c05e4005b0ae30016c191c005b02910428400ae18c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4180008010619ba004186518010617e2004185d08010607fe0041816980106003e004180268010618ca004182658010601a20041801a8010608460041813380106006e004183738010609b6004183fa80106065200418443801060d420041815b8010616fa07f0801bc1054006f0267001bc0d94006f0387001bc237c006f0411001bc328c006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4181c88010618c600418202801060802004185d18010607fa004181fd801060dca00418385801060012004185d58010614860041841b80106082a0041820980106081e) (ReplayFast.packedGroup 0 0x10605a2))))))
def a13 : List (Nat × Nat) := [(4,0x300122071), (7,0x1c407f83901c20cf0600278100071), (8,0x3880ff072038418007102680b403e016), (20,0x3880fc070830010007101780b403e016), (21,0xe203f01f00e006002000e807102f013405e01f), (22,0x3880ff072038019e0c004001c405801f), (26,0x7102680ec06002f016808002200e), (27,0x1c4072035419a0c005f02c013a099), (31,0x1aa0cd0548274132085), (32,0x7101c80e006a830017c09e04001c405e02d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa430016c1044005b0cdd0016c328c005b02cd0016c2e84005b03ff0016c168c005b08330016c007c005b002d0020c321400830c750020c099400830ad50020c2ebc008304230020c20e4008300cb0020c00bc0083003d0020c016c00830a530020c1e3c0083082f0020c01bc0839002d8631800b6080a002d8200800b60012002d85d5800b61746002d81fe800b607f6002d8372800b61946002d8166800b61066002d800f800b60b46002d81b3800b6081e002d8000800b61136002d8373800b60652002d8474800b6001e002d8385800b61486002d820a800b60826002d8208800b619ba002d85f8800b61742002d81ff800b60806002d8222800b60bb2002d80168010610da0041801b80106048a004180bc8010604c60041856a8010618d2004183bd801061536004182718010610a2004185d78010609e20041817580106170e004185c280106185a00418170801060c4a004184a3801060d5a0041807c81742006f0c63001bc1014006f0401001bc2e8c006f03fd001bc0fec006f06e5001bc1c2c006f05a3001bc328c006f02cd001bc20cc006f0009001bc2eac006f001f001bc00b4006f0367001bc103c006f0001001bc226c006f07f5001bc1b9c006f0415001bc0e1c006f0a43001bc104c006f0411001bc3374006f0ba1001bc0ffc006f0423001bc032c006f00370020c09940083005b0020c20bc0083006f0020c1cec008300410038c0ac400e301f90038c207400e302b70038c0fd400e3002f0038c00f400e300670038c294c00e30aa50038c20f400e306df01fc401be0822006f820a801be187e006f8132801be06ce006f8385801be070e006f80ba801be0b16006f8516801be0586006f813f801be0fca006f8435801be0566006f85308258a00b70ca3002dc0d9c00b70c63002dc101400b70ba1002dc0af400b7037b002dc19d400b702b3002dc001400b7041b002dc15a400b70851002dc225c00b7029f025c401060002004181328010618c600418202801060802004180048010617560041865180106059a004185d18010610660041800f8010607fa004182d18010607f60041844d801060dce0041838580106082a004181c3801060822004181bf801061486004182078010619ba00418417801060e760041815880106038e004180208016e056e005b81fa8016e005e005b801e8016e00ce005b85298016e154a005b841e8016e0dbe03f88020c0994008304150020c0e1c0083058b0020c28b40083019b0020c225c008309690429400de081e00378631800de080a00378200800de1746003781fe800de07f600378000800de113600378373800de065200378474800de082a003781c3800de194600378208800de06fe00378004800de175600378521800de08ce00378209800de19ba003785d0800de07fe00378201800de088a003782ec800de0ef60037854d800de0a9e003782dd800de175e003781be800de170e00378617800de170a0037815e800de128e0037836c800de02020b8a8016c328c005b03670016c103c005b0c630016c1014005b04010016c2e8c005b03fd0016c0fec005b00010016c226c005b06e70016c0ca4005b04150016c0e1c005b04110016c0dfc005b00090016c2eac005b0a430016c20dc005b04670016c104c005b0cdd0016c2e84005b03ff0016c100c005b04450016c1764005b02df0016c0d94005b0b2f0016c30fc005b077b0016c2a6c005b02f50016c16ec005b0baf0016c2e1c005b0c2f0016c2e14005b0c2d0016c251c005b04770016c1784005b06150016c1134005b05330016c0cec0b2d000f80008003e082a000f81c38003e0822000f86518003e18c6000f82028003e0802000f85d18003e0dda000f8007800b605fa002d8643800b60e92002d8016800de0b3a00378628800de18ee0037814e82372005b0c630016c1014005b04010016c2e8c005b03fd0016c003c005b002d001bc168c006f0001001bc1044006f06ed001bc0bf4006f0749001bc0d94006f0c87001bc2174006f03fb001bc1b94006f0415001bc0e1c006f0009001bc2eac006f0a43001bc104c006f0cdd001bc2fc4006f0ba1001bc0ffc006f02d3001bc007c006f04cb001bc00d4006f0423001bc099c006f00370020c2944008304db0020c31dc008304fd0020c0a2400830201025b400b60822002d8376800b605fa002d83a4800b6190e002d8000800b6082a002d81c3800b61946002d81bf800b608ce002d85f8800b606ce002d8637800b6165e0ade8007c1bb4001f0c630007c1014001f04010007c2e8c001f03fd0007c0fec001f06e50007c0004001f04150007c0e1c001f04130007c1044001f00090007c328c001f000f0016c0194005b03910016c0d94005b002d0020c010400b7059d002dc070400b7006f002dc099c00b7005b0038c136c00e3088d0038c13f400e301770038c07f41125005b82088016e0382005b81bf8016e007e005a8037c328c00df000f0037c000400df04150037c0e1c00df0c630037c101400df04010037c2e8c00df06ed0037c019400df03fd0037c0fec00df06e50037c00b400df00410037c167400df0c510037c0b4400df085d0037c1c2c00df04110037c0dfc00df00090037c2eac00df0a430037c119c00df040f0037c337400df0bf10037c2e8400df03ff0037c108c00df00cb0037c004c00df01050037c01bc00e304db0038c1fd400e30b3b0038c13a400e30c930038c29bc00e302b90038c0b9c00e3070f0038c00f40a49006f8208801be1946006f80e0801be0002006f8032801be10ba006f8376801be082a006f81c3801be06fe006f8631801be080a006f8200801be0012006f85d5801be1746006f8521801be08ce006f8207801be19ba006f85f8801be1742006f802d801be06d2006f80ac801be165e006f836d801be09aa006f8274801be15b6006f8176801be1926006f820d801be07b6006f815c801be02260580802dc1bb400b70415002dc104c00b70411002dc103c00b7073d002dc224c00b70a8d002dc07fc1649) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x837002dc119c00b70413002dc337400b702b9002dc005c00b7001b002dc159c00b70777002dc074c00b701fd002dc29b400b7081d002dc2dfc00b7047f002dc2ebc00b70369002dc2cbc0ef5004182078010618c600418202801060802004185d18010607fa004181fd8010600020041844d801060dce004181948010611d200418385801060012004185d58010614860041841b8010608260041866e8010619460041800f80106009a004183508010616fa0041839480106010e004185c28010612da0bae8016c318c005b04050016c1004005b0ba30016c0ff4005b03fb0016c103c005b00010016c226c005b07f50016c1b9c005b000f0016c1b94005b04150016c0e1c005b00090016c2eac005b) (ReplayFast.packedGroup 2 0x2dc318c00b70ba1002dc0ffc00b70423002dc000400b70365002dc101400b70401002dc2e8c00b703fd002dc0fec00b706e5002dc103c00b7089b002dc1fd400b70041002dc167400b706fb002dc002400b70bab002dc241c00b702d1002dc1b9c00b70329002dc1c2c00b70415002dc0e1c00b70ca3002dc104400b7037f002dc290c00b7))))
def a14 : List (Nat × Nat) := [(7,0x7101fe0e4067830013c071), (22,0xe203901c20cf06002780e202c), (27,0x3880fe07203841980c004f02000e202c), (32,0x1c407f038418007101780b403e016), (45,0x7101fc0ee07083541980c004f01c405a00f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41b0038c0adc00e3024f0038c096419c1002d8631800b6080a002d8200800b61746002d81fe800b607f6002d8207800b60002002d844d800b60fea002d8373800b611d2002d8004800b61756002d8372800b61742002d81ff800b6001e002d8217800b60042002d8063800b6082a002d81c3800b61486002d8209800b60822002d866e800b61946002d8166800b60b46002d8419800b606ce002d8087800b60f7e002d8529800b600de002d85d7800b61752002d8506800b6125a002d8311800b6005a0071820d801c60846007184b3801c602f200718131801c611be00718634801c6057a00718545801c6056607b28037c318c00df04050037c100400df00090037c2eac00df040f0037c2e8c00df03fd0037c0fec00df00010037c226c00df06e70037c1b9400df0a430037c328c00df02cd0037c20cc00df04150037c008400df04130037c337400df07f50037c043c00df07bf0037c294c00df05a30037c20c400df03290037c1c2c00df0ba50037c2e1400df077504db400b619ba002d8631800b6080a002d8200800b60012002d85d5800b61746002d8521800b607fa002d81fd800b60002002d844d800b60dce002d8087800b60f3a002d8474800b60042002d8063800b60e16002d820a800b60822002d8207800b61946002d8016801be0a9e006f861f801be057a006f83d9801be0bde006f85d7801be1752006f800b801be06960a0c8016c043c005b040f0016c318c005b04050016c1004005b0ba30016c0ff4005b03fb0016c0004005b089b0016c1b9c005b03290016c1054005b03870016c0024005b0bab0016c290c005b04110016c328c005b03650016c0984005b0c3f0016c20bc005b02f50016c005c005b0b850016c1e840839001780878005e18c6001782028005e0802001780048005e1756001785d18005e14860017820a8005e0826001782078005e19ba001781fe8005e07f6001785d08005e07fe001782018005e175e001784dc8005e1752001785068005e10ca001780808005e135e001783198005e0c760017807c8005e189a001785518005e0b7e062c8007c0004001f04150007c0e1c001f0ca30007c1044001f037f0007c318c001f04050007c1004001f00090007c2eac001f0bf10007c1534001f000f000bc005c005b0b6f0016c0bf4005b0c730016c2f8c005b06f10016c24cc005b05990016c2144005b07250016c1bfc005b029f0016c09a4005b026b0016c12d4005b08af0016c214c005b03bd0016c24e4005b08d50016c0954005b048901204005e001e001786318005e080a001782008005e1746001781fe8005e07f6001783728005e0e16001780048005e1756001785218005e082a001782098005e081e001780008005e19ba001785d08005e07fe0017844d8005e0dce001781948005e005a0017800b801be0846006f8009801be020a006f802d801be18ea006f85d7801be16fe006f85ab801be109e006f8253801be011a058e800bc005c00df0c630037c101400df04010037c2e8c00df03fd0037c0fec00df06e50037c003c00df040f0037c000400df089b0037c1fd400df002d0037c010400df059d0037c215c00df06e70037c153400df070b0037c105400df03870037c002400df0bab0037c290c00df0cdd0037c328c00df0ba10037c098c00df09210037c249400df02b90037c10f400df0af90037c0b0c00df041b0037c274c00df003d03454016e18c6005b82028016e0802005b80048016e1756005b84838016e0e16005b85d18016e1486005b841b8016e082a005b82098016e081e005b866e8016e07fa005b81fd8016e0196005b80098016e020a005b800d8016e14da005b82ba8016e094e005b836f8016e00a6005b80468016e07f2005b83bb8016e0e7e005b85ab811c20037040f000dc318c00370405000dc100400370ba3000dc0ff4003703fb000dc00040037089b000dc1b9c00370329000dc1c2c00370009000dc2eac00370a43000dc337400370ba1000dc0ffc00370403000dc017c00370063000dc05140037011b000dc2dfc00370baf000dc26e400370a0d000dc103400370b59000dc1a7c1711001782088005e1946001786318005e080a001782008005e1746001781fe8005e07f6001783728005e001e001782078005e00020017844d8005e0fea001780168005e0082001782ce8005e03820017842b8005e10420017837d8005e0dce001784748005e082a001781c38005e06fe001780048005e1756001785218005e106e001782338005e08260017866e8005e1742001781ff8005e00b6001781228005e002e001b800d801be1696006f8597801be10a2006f8164801be06d2006f80e5801be039a006f8449801be1456006f8167801be03fa006f820d801be16f20678800dc104400370ca3000dc0704003706fb000dc103c00370c63000dc101400370401000dc2e8c003703fd000dc0fec00370001000dc226c003706e7000dc0ca40037054d000dc1c2c00370009000dc2eac00370a43000dc20dc00370415000dc104c00370cdd000dc2e84003703ff000dc100c00370445000dc17640037077b000dc2a6c00370baf000dc2dfc00370afd000dc2bec003707b1020d4005e0df6001786318005e080a001782008005e0012001785d58005e120e001782078005e0652001783858005e00020017820a8005e070e001785d18005e14860017841b8005e08260017866e8005e1946001781fe8005e07f6001785d08005e07fe0017815c8005e002e001b800d801be0ace006f83bb801be059e006f80fe801be0d42006f85bc801be08f6006f8295801be175e006f839f801be010a006f84b6801be07f2006f818d81b7a00b70c63002dc101400b70401002dc2e8c00b703fd002dc0fec00b70001002dc226c00b706e7002dc1b9400b7070b002dc002400b70bab002dc290c00b70415002dc104c00b7040f002dc337400b70ba1002dc0ffc00b70423002dc032c00b70013002dc041400b7005b0037c1c3c00df003d0037c017400df058d0037c0234094d) (ReplayFast.packedGroup 3 0x2bd0041c1ecc010705ef0041c1e4c0107003d02e240206070e0081846f8020606fa008181f580206059200818158802060c320081822b802060bde0081818c8180a00e30c970038c000400e30c630038c2e8400e303ff0038c101400e304010038c2e8c00e303fd0038c0fec00e306e50038c103c00e3089b0038c1fd400e30ae70038c00b400e300110038c108c00e302630038c1b9c00e300090038c2eac00e3000f0038c10bc00e300210038c031c00e3070b0038c105400e303870038c290c00e304110038c337400e30ca30038c0d9400e308df0038c0fac00e303550038c0d4400e3077f0038c0a4400e308510038c212c00e302c30038c0fa400e307e50038c00f400e300050038c238c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f866e8017e1742005f81ff8017e0806005f85d78017e1752005f839f8017e141a005f80818017e07f2005f836f8017e0c7a005f82ba8017e00be006380318020e0d3e00838362816e2010302630040c103c0103089b0040c1b9c010303290040c1fd4010306e50040c00840103070b0040c119c010304150040c104c01030b7f0040c02040107) (ReplayFast.packedGroup 1 0x5f86318017e080a005f82008017e0012005f85d58017e120e005f85d18017e07fa005f81fd8017e0002005f844d8017e0dce005f83858017e1486005f841b8017e081e))))
def a15 : List (Nat × Nat) := [(7,0x3880e4067830013c071), (11,0x15543880fc0708300100074038813c09a03e0178038014004), (13,0x38812d07f0384180080038814005a01f), (22,0xe203f01c80e106002780e202c), (45,0x1c407f0384180080038813405a01f), (47,0xaaa1c407e038418007102780b403e016), (55,0x2aa07101c20c004f01c409e02c), (56,0x1c407f83901c20d506002bc13c071), (64,0xba05540e203d01c20ce06682e013c09d048023c0a004f01800b4040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85852f802160bf20085813e8106a00db0cdd0036c318c00db04050036c100400db00090036c2eac00db0ba30036c290c00db0ba10036c0ffc00db042f0036c031c00db03fd0036c0fec00db06e50036c008400db040f0036c104c00db004d0036c2b7400db00670036c144c00db02b70036c01b4010b04150042c20dc010b070b0042c241c010b00530042c108c010b00010042c0e1c010b0c650042c2a74010b065b0042c1b0c010b0b7b0042c1fd4010b02c303f54014e0042005380098014e1036005380828014e007a0053802e8014e0bbe005382538014e00a6008580468021608e207768015c0044005706ed0015c2e84005703ff0015c318c0057000f0015c10bc005704050015c100400570ba30015c0ff4005703fb0015c1b9400570ca30015c10440057037f0015c119c005704150015c0004005702cd0015c168c005708330015c0d9c0057002b0042c05e4010b0ad50042c31a4010b08510042c21ac010b02910042c07dc010b09650042c0214012b02fd004ac31dc012b085f004ac2124012b039f004ac1354012b0815004ac06540dd100858385802161946008582088021606fe0085863180216080a00858200802160012008585d5802161746008585218021618ca008583cf802160cb6008581598021602320085826a8021605da03e08015c2e84005703ff0015c318c0057000f0015c10bc00570ca30015c0b34005704050015c100400570ba30015c20cc0057010f0015c0044005700090015c2eac005703fd0015c0fec005706e50015c0084005704110015c0dfc00570a430015c10540057040f0015c000400570cdd0015c108c0057002b0042c0214012b0095004bc0bf4012f009b004bc136c012f07f5004bc2f4c012f009704294026e012a009b817e8026e082a009b80428026e053a009b84588026e18c6009b82028026e0802009b85d18026e07fa009b81fd8026e0dca009b85d08026e07fe009b80078026e085e009b80088026e0846009b80158026e1946009b81668026e1066009b80878026e0b46009b83768026e0012009b85d58026e0042009b82088026e06fe009b85218026e0002009b866e8026e06c2009b84138026e0136009d8429802760526009d838a802760742009d804b8027612ca009d81cc80276039204a0804dc000401370415004dc0e1c01370467004dc097c0137019b004dc3334013701dd01024025e0dda009783858025e08ce009782088025e05260097838a8025e0742009781738025e03ee00978165819fa012b0085004ac22c4012b0c63004ac2e84012b03ff004ac108c012b000f004ac10bc012b0ca3004ac0b34012b0405004ac1004012b0ba3004ac20cc012b010f004ac0044012b06ed004ac0024012b0bab004ac0ff4012b03fb004ac1b94012b0021004ac031c012b070b004ac290c012b0413004ac103c012b0cdd004ac100c012b0c65004ac0394012b0095004bc1b9c012f07f5004bc1c0c012f067f004bc023c012f006d004bc03c4012f0119004bc0114012f0625004bc1a0c012f06d70447402561946009581668025618c600958202802560802009585d1802561066009586328025601ca0095801580256021e009581fe802560b46009581b3802560822009581bf802560012009585d58025614860095823380256082a009580008025619ba009585d08025606c20095841380256012a009786758025e0836009780b08025e13b2009782b48025e0336009784288025e13ca0aec804ac0394012b010f004ac0084012b00c7004ac1c2c012b0411004ac103c012b07bb004ac23bc012b02e1004ac023c012b02bf004ac01ec012b04a1004ac0acc0c21008f80728023e021e008f80108023e0f3e008f832d8023e0cfe008f81848023e007a008f82ee80fd2010b0c630042c2e84010b03ff0042c108c010b000f0042c10bc010b0ca30042c0b34010b04050042c1004010b0ba30042c20cc010b010f0042c0044010b00090042c2eac010b03fd0042c0fec010b06e50042c0084010b00c70042c1c2c010b0a430042c1054010b04130042c103c010b0cdd0042c100c010b00850047c1b9c011f07f50047c1e74011f07bf0047c294c011f00870047c24c4011f05ef0047c115c011f094f03084021e19ba008786318021e080a008782008021e0012008785d58021e1746008785218021e021e008783ce8021e0e16008782078021e0fee008780728021e153e008785d4817ba010b0c630042c2e84010b03ff0042c108c010b002b0042c328c010b04050042c1004010b0ba30042c0ff4010b05a30042c20c4010b03670042c0b34010b08330042c1bb4010b00010042c1054010b03870042c1044010b00090042c2fc4010b03610042c28bc010b054f0042c0a24010b08c90042c106c010b00710042c0bf4010b00810042c20bc010b00830042c1cec010b01590042c05d412c5008382088020e031208428040c12ac010303a70040c0ea4092d00718631801c6080a00718200801c60012007185d5801c6018e007185d1801c614860071866e801c61742007181ff801c6080600718632801c601ca0071854f801c60816007185d4801c60b76007183dd801c607ce007182db801c617b20071806d8165a00570ca30015c318c005704050015c100400570ba30015c0ff4005705a30015c0d9c005702cd0015c20cc005700010015c1054005703870015c10440057037f0015c119c00570ba10015c0ffc005704030015c0b7c005703650015c2cbc005709990015c30fc005702f50015c0f4400570c7700154004618c60011820280046080200118004800461756001185d08004607fe0011800780046085e00118063800461746001181fe8004607f600118372800460e1600118651800460822001181bf8004614860011820980046081e001180008004619ba0011844d8004611d200118573800460dce001183fa80046005a00118008801c608460071802f801c600c60071864b801c600e2008182a78020200c702d10031c031c00c7059d0031c17f416c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8585148021610d200858102802160eae00858155802160742077e8036c318c00db0ba10036c0ffc00db04050036c100400db0ba30036c0ff400db03fb0036c337400db00090036c2eac00db040f0036c104c00db04150036c20dc00db0a430036c1b9400db070b0036c10bc00db09070036c014c00db04230036c0b4400db00c70036c328c00db04110036c0dfc00db00010036c2fc400db02d30036c013400db04cb0036c1e6c00db0add0036c0acc00db00670036c01b4010b02fd0042c0214011b05630046c205c011b037902b64021605fa0085863180216080a00858200802160012008585d5802161746008585218021608220085866e802161946008585d08021618ee0085863d802160512) (ReplayFast.packedGroup 2 0x8d8208802360382008d83768023606fe008d820a802360bda008d804180236007e008d8429802361492008d815282c92007f0361001fc0e1c007f0267001fc00fc011b08df039d402160822008580e08021610ea00858410802160dda008581bf8021608ce0085820a802161926008585378021603be))))
def a16 : List (Nat × Nat) := [(8,0x7101fe0e4070830013c071), (21,0x7101fe0e406002780e202c), (31,0x35419a0bb0548274132086), (41,0x1740176071027813407c03c01d80dc06002d010007c024011), (49,0x18d0aa80ae038813c07c03b0168080032011), (54,0x1c407f838019c0c004f01c405e02d), (56,0x7101f80e006002000e204f026812405e01f), (64,0x10007f83f01ec0e006e83501980be), (65,0x3880f605f02a4132087), (66,0x38810007f83901c00ce05e02bc15209e), (67,0x3880fc06001c40c204f02680bc03e019), (70,0x1c407f83e41ec0cd05782a413a099), (71,0x2aa01c40c204f02680f806002f010007c02c011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x205004dc077c091d001b80008006e18c6001b85d08006e07fe001b82028006e0802001b85d18006e07fa001b81fd8006e19ba001b80048006e1756001b82078006e0826001b820a8006e106e001b85218006e0dca001b83858006e001e001b82178006e0056001b84838006e00a6001b82118006e1946001b801e8006e0836001b857c8006e018e001b81318006e1136001b83738006e0022001b83fa8006e0082001b82ce8006e008e001b804a8006e0e76001b82088006e0efe001b80c88006a012b0411004ac0704012b0415004ac0e1c012b040f004ac1d94012b08df004ac0a7c012b0377004ac0af4012b0a61004ac0acc0f65003d8631800f6080a003d8200800f61746003d81fe800f607f6003d8000800f61136003d8373800f60012003d85d5800f60dca003d8010800f6018e003d8385800f61486003d8207800f619ba003d85d0800f607fe003d8201800f6000a003d8331800f60f62003d83d9800f6007a009585068025612d60095818c82b4200370c63000dc101400370401000dc2e8c003703fd000dc0fec003706e5000dc00440037002b000dc103c00370001000dc226c003707f5000dc01040037059d000dc328c0037077f000dc002400370bab000dc2e84003703ff000dc003c0037042f000dc031c0037001b004ac290c012b070b004ac3374012b0413004ac1054012b0837004ac241c012b0053004ac108c012b06e7004ac011c012b005f004ac1044012b01c1004ac2084012b06fb004ac0e1c012b0467004ac100c012b0853004ac1174012b02a1004ac066c012b0357004ac0814012b02cf004ac0754012b01e1004ac112c012b0851004ac1a1c012b04d1004ac0bb4012b0277004ac146c012b041b004ac044c0cc5005f86318017e080a005f82008017e0012005f85d58017e0002005f866e8017e1742005f81ff8017e0806005f816f8017e06ca005f847d8017e0b72005f801e8017e0cc6005f820d8017e04b209e28023c1044008f0ca30023c318c008f04050023c1004008f0ba30023c0ff4008f03fb0023c1b94008f00110023c00ac008f040f0023c0004008f089b0023c1fd4008f00410023c1674008f01c10023c1b9c008f03290023c23a4008f0ba10023c0ffc008f0cdd0023c0024008f0bab0023c104c008f04150023c20dc008f0a430023c1c2c008f000f0023c10bc008f09070023c014c008f04230023c0084008f00c70023c2fc4008f04030023c1114008f05d90023c1dec008f0a9b0023c31c4008f04e30023c017c008f03050023c1ec4008f001b0023c30b4008f09090023c106c008f024f0023c00b4008f00370023c1dfc008f02f70023c1504008f06870023c2d24008f01170023c0454008f01190023c044c159100378000800de081e00378631800de080a00378200800de1746003781fe800de07f60037844d800de0dce00378194800de0dca00378385800de0012003785d5800de148600378616800de006e004781d08011e04a205aa801bc2e84006f03ff001bc100c006f0305001bc2424006f05bb001bc318c006f0405001bc1004006f0ba3001bc0ff4006f03fb001bc1b9c006f0009001bc2eac006f0a43001bc20dc006f0413001bc1044006f040f001bc328c006f045d001bc1ba4006f0853001bc0ac4006f0ac5001bc0b8c006f05af001bc11d4006f0789001bc27ac006f084f001bc002c08ad002d8127800b604b2066c8015c0044005700010015c1054005703870015c104400570c630015c1014005704010015c002400570bab0015c328c00570ba30015c0ff4005705a30015c00ac005b0b6f0016c0bf4005b0c730016c2f8c005b06f10016c24cc1059002b8631800ae080a002b8200800ae1746002b81fe800ae0b46002b8008800ae1742002b81ff800ae001e002b8217800ae0002002b866e800ae00de002b8016800ae175e002b856a800ae18ea00368008c2e84002303ff0008c318c0023000f0008c10bc002304050008c100400230ba30008c0ff4002303fb0008c1b940023070b0008c0004002304150008c0e1c002300090008c2eac00230a430008c20dc002304670008c104c002304110008c103c00230cdd0008c328c00230bf10008c1bb4002300110015c00ac008f09070023c014c008f04230023c01b4008f059d0023c2084008f08750023c0214008f00950023c13a4008f026b0023c026c008f04db0023c1fd4008f0047004ec0274013f0293004fc0a44013f0a8d004fc214c013f0851004fc077c013f019b05764027610ea009d83768027618c6009d8202802760802009d8004802761756009d801080276018e009d8385802760002009d820a80276070e009d85d1802761486009d82088027619ba009d86518027617e2009d83bf8027615e6009d8173802760742009d8442802760b72009d815b80276007a05128023c1054008f029d0023c1bb4008f04110023c28a4008f03d500234026e0002009b820a8026e070e009b86318026e080a009b82008026e1746009b80078026e0022009b80158026e00da009b82ce8026e17e2009b86518026e010a009b85d08026e07fe009b81fe8026e07f6009b866e8026e0012009b85d58026e081e009b82098026e106e009b85218026e0dca009b83858026e085e009b84838026e00a6009b82118026e012a009b82748026e053a009b83b28026e04d6009b843a8026e0dda009b82088026e06fe009b81b08026e15ea009b85788026e09d6009b80cd8026e03fa009b82b38026e11e6009b81f58026e11fa009b85928026e02ae009b851e8026e034a009b81498026e0522009b834e8026e0962009b81cb82412012b0415004ac0e1c012b0085004ac1044012b01c1004ac21d4012b06ed004ac0a5c012b077f004ac0234012b0095004dc025c013703a1004dc0e9401370735004dc0a8c01370851004dc212409a1009783bf8025e0822009780e08025e082a009781c38025e08ba009784298025e069a009780cd8025e11720097842582122012b0391004ac28a4012b045d004ac0d54191d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3fd000dc0fec00370cdd000dc002400370bab000dc103c00370413000dc105400370837000dc290c003706e5000dc1c2c0037000f000dc10bc0037002b000dc241c00370053000dc108c00370011000dc031c00370001000dc328c00370403000dc226c00370263000dc1b9c003707f5000dc0ca400370041000dc167400370047000dc00f40037041b000dc2be400370095000dc1cec003702b1000dc006c00bf02fd002fc31d400bf0305002fc2ebc00bf0909002fc2dfc00bf0b55002fc1e9c00bf084f002fc002c0839001b80008006e18c6001b85d08006e07fe001b82028006e0802001b85d18006e07fa001b81fd8006e19ba001b80048006e1756001b82078006e0826001b820a8006e106e001b85218006e0dca001b83858006e001e001b82178006e0056001b84838006e00a6001b82118006e1946001b801e8006e0836001b857c8006e018e001b81318006e1136001b83738006e0022001b83fa8006e0082001b82ce8006e008e001b804a8006e0e76001b83a38006e00be001b82088006e0382001b84108006e0df6001b84748006e0042001b82338006e0806001b800d8026e0136009d81d180276052a009d81ce80276162e009d84288027609fe009d80ef8027605da009d8576802760586009d84e9802760232009d828d802760a7e009d807f81a1a0137040f004dc1044013701ef004dc1bec01370415004dc0e1c01370467004dc214c01370439004dc0a840137019b004dc08840137) (ReplayFast.packedGroup 0 0x370c63000dc2e84003703ff000dc101400370401000dc2e8c0037))))
def a17 : List (Nat × Nat) := [(8,0x3880ff072030013c071), (13,0x3880e4070830013c071), (21,0x3880e406002780e202c), (22,0x4001fc0e106a833819a0c9), (27,0xed45540e204b02000fc07083501a00c9060029813c09704001e40e202d), (30,0x7101c20c004f01c409e049), (75,0xe203fc1f20f607203581a80af054827813a098)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81fe8006e07f6001b80008006e1136001b83738006e1946001b82088006e06fe001b82338006e001e001b820a8006e070e001b81b58006e1632001b83728006e0012001b85d58006e1486001b82078006e19ba001b81668006e1742001b81ff8006e0b46001b84198006e1642001b800f8006e003600298506800a618ea00298206800a60ef6002983d8800a607a600298140800a6083600298587800a610a6002983de800a60056042e800dc318c00370405000dc100400370009000dc2eac0037040f000dc2e8c003703fd000dc0fec00370001000dc226c003706e7000dc1b9400370a43000dc10540037001f000dc104c00370cdd000dc1fd400370011000dc2e84003703ff000dc100c0037000f000dc0ba400370689000dc1efc00370a53000dc0ca40037070b000dc1114003707d9000dc2ebc00370b85045e4004618c600118202800460802001185d18004607fa001181fd80046081e00118000800461136001183fa800460dce00118007800460dca0011838580046082a001181c3800461946001182088004606fe001180048004617560011852180046106e001182098004619ba001185d08004607fe001183768004615ce001180088006e120e001b80148006e0b3a001b80e08006e163e001b800d8011e007a004780298011e0836004782118011e0e8a0047852a8011e04c60047846f8011e05660047815e81eca0053040f0014c318c005304050014c100400530ba30014c0ff4005303fb0014c00040053089b0014c1b9c005303290014c23a40053070b0014c002400530bab0014c290c00530ba10014c0ffc005304030014c1114005300290023c24b4008f07d90023c2ebc1701001b85d08006e07fe001b86318006e085e001b86518006e0822001b81bf8006e08ce001b80008006e082a001b81c38006e06d6001b858c8006e10ee001b83768006e081e001b82028006e0802001b85d18006e07fa001b81fd8006e1136001b83738006e0652001b81d68006e0012001b85d58006e1486001b841b8006e19ba001b81438006e0382001b858d8006e163e001b820d8006e002e001b82118006e048a001b81318006e00360047825e8011e0526004783e18214a003706ed000dc105400370387000dc104c003701ff000dc08040037043d04f34005e000a001780098005e0a16001780178005e00ba001782a18005e064a0a6c8008c000400230ae70008c328c002304110008c0dfc002304670008c003c002304150008c0e1c0023036b0008c2c64002308770008c0ebc002303ad0008c318c002304050008c100400230ba30008c0ff4002303fb0008c1b940023070b0008c002400230bab0008c3374002302cd0008c2fc400230ba10008c0ffc002305a30008c20cc002308310008c007c00230011000bc10bc002f04f5000bc00f4002f006f000bc29cc002f041b000bc2ebc002f09df000bc2774002f0ba9000bc0bf4002f0b23000bc2834002f034b000bc005c08450011800080046001e001185d08004618c60011820280046080200118004800461756001185d18004607fa001182d18004616420011865180046059a001184198004607f60011844d800460dce0011837280046082a001181c3800460822001181bf8004614860011823380046081e001181ff800460036001180088011e0846004781418011e048a004780bc8011e04c6004785918011e099e0047820d8011e0fd2004780028011e057a0674800dc318c00370405000dc100400370009000dc2eac00370ba3000dc0ff4003703fb000dc1b9400370ca3000dc0b3400370833000dc007c00370001000dc003c00370ba1000dc168c00370b21000dc10440037037f000dc119c00370415000dc0e1c0037036b000dc2c6400370877000dc103c0037089b000dc1b9c00370329000dc1fd4003708e9000dc0ba40037070b000dc290c00370413000dc337400370a73000dc0bcc0037079d000dc1efc00370a53000dc006c008f041b0023c0014008f068b0023c1ec4008f091f0023c1844008f00670023c2e34008f062503164006e1946001b82088006e06fe001b82338006e0002001b80078006e082a001b81c38006e06d6001b858c8006e10ee001b83768006e18c6001b82028006e0802001b85d18006e07fa001b81fd8006e1136001b83738006e0dca001b82078006e0012001b866e8006e0492001b80158006e0b56001b84598006e05c2001b80f68006e0b0a001b815982952002300010008c003c00230ba10008c318c002304050008c1004002300090008c2eac00230ba30008c0ff4002305a30008c2c8400230ca30008c0b34002308330008c2b9c002304110008c0dfc002304670008c1054002303870008c0dac00230b190008c21dc002303fb0008c226c002306e70008c23a4002306e50008c290c0023040f0008c3374002303ff0008c100c002302fd0008c00440037041b000dc00ac00370889000dc214c0037001b0023c066c008f02a50023c07b4008f04bf0023c2954008f022f03a3400ae04f6002b8124800ae06d6002b81c3800ae0436002b8128800ae0946002b8239800ae0e8e002b81db800ae02d6002b80e78120a0037027b000dc092400370411000dc0dfc00370467000dc105400370387000dc0dac00370b19000dc21dc003706ed000dc222400370853000dc066c003702a5000dc12fc00370205000dc12f40037022f000dc08e400370747000dc2004003704a3000dc076c00370271044140046003e00118222800460bb200118422800460d16001183d88004602260011820c8004602020cd28007c318c001f04050007c1004001f0ba30007c0ff4001f03fb0007c1b94001f070b0007c0024001f0bab0007c290c001f08370007c1054001f04130007c1044001f040f0007c0004001f0cdd0007c328c001f0ba10007c0ffc001f000f0008c10bc00230011000dc00ac00370907000dc014c00370423000dc006c008f0b6f0023c0bf4008f0c730023c2f8c008f06f10023c09ac008f09330023c181c10a1) (ReplayFast.packedGroup 3 0x2b8529800ae0d3e0ad08014c000400530c630014c2e84005303ff0014c1014005304010014c2e8c005303fd0014c0fec005306e50014c00440053001b0014c3374005308e90014c31c40053005b0014c108c005302630014c002400530bab0014c290c0053040f0014c226c005306e70014c0ca40053070b0014c1dec00530baf0014c2dfc00530bf10014c138c005304030014c1114005305d90014c2a6c005304110014c328c005307f50014c01040053059d0014c07040053037f0014c119c0053000f0014c1054005303870014c0dac00530b190014c0eb40053086d0014c0914005304f10014c164c0053077f0014c00dc0053039f04e44006e0022001b86318006e080a001b82008006e1746))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2981fe800a607f600298000800a6113600298373800a611d200298007800a605d200298372800a60e1600298004800a6175600298521800a6081e0029866e800a61742002981ff800a6080600298222800a60bb2002983bd800a6153600298638800a6060a00298484800a60052002b8217800ae018e002b8343800ae1692002b808a800ae0232) (ReplayFast.packedGroup 0 0x29800d800a6002200298631800a6080a00298200800a61746))))
def a18 : List (Nat × Nat) := [(7,0x1c4072030013c071), (8,0x3880ff070830013c071), (11,0x38814009a04901e00e006002d010006402c011), (13,0x3880e106002780e202c), (20,0x3880fc070830013c071)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67051b400f606d6003d820a800f6070e003d8208800f606fe003d8233800f6079e003d813c800f6167e003d8517800f60e460bfa8015c318c005704050015c1004005700090015c2eac0057001b0015c241c005702d10015c004400570ca30015c10440057037f0015c119c005700010015c003c005704150015c0e1c0057036b0015c2c6400570ba30015c0ff4005703fb0015c1b940057070b0015c290c005708370015c104c0057040f0015c337400570bf10015c2e84005703ff0015c014c0057042f0015c00a40057059d0015c314c005704e9058e400a6003e0034800dc00440037000f000dc318c00370405000dc100400370ba3000dc0ff4003703fb000dc1b940037070b000dc000400370415000dc0e1c00370ca3000dc10440037037f000dc002400370bab000dc290c0037040f000dc3374003702cd000dc2e84003703ff000dc168c00370833000dc2c540037001f000dc00dc00370c65000dc03440037001b0014c05e40053056f0014c00ac005302cf0014c073c0053042f0014c1e6c00530add0014c1d140053010f0014c03940053011d0014c03140053041b0014c0f8c005300ab005f4006e0022001b86318006e080a001b82008006e1746001b81fe8006e07f6001b83728006e1946001b81668006e1066001b82088006e001e001b80008006e0b46001b858a8006e006e001b86328006e06fe001b82338006e082a001b81c38006e06d6001b858c8006e1742001b81ff8006e0846001b800d800a610c600298217800a600e200298043800a608360029801481b9a006f0ca3001bc0bf4006f0645063b400ae1946002b8208800ae06fe002b8233800ae0002002b8007800ae082a002b81c3800ae06d6002b858c800ae10c6002b8631800ae080a002b8200800ae0012002b85d5800ae1746002b81fe800ae07f6002b8372800ae059a002b8419800ae003e002b82d1800ae162a002b8376800ae0022002b8385800ae1486002b8209800ae19ba002b85f8800ae1742002b80bc800ae0ade002b8167800ae039e002b80ff800ae03fa002b83a2800ae12b6002b8599800ae0836002b8179800ae10a6002b828b800ae0526002b8033800ae0dd6002b8345800ae104a002b81b081b9a00370011000dc318c00370405000dc100400370ba3000dc0ff4003703fb000dc1b9400370ca3000dc0b3400370833000dc319400370009000dc2eac0037001f000dc00040037000f000dc168c00370b15000dc10440037037f000dc119c00370415000dc0e1c0037036b000dc2c6400370a43000dc104c0037040f000dc337400370bf1000dc2e84003703ff000dc108c0037001b0015c106c0057027b0015c00a4005706e70015c136c005707f50015c0ca40057002b001bc13a4006f0a73001bc0bcc006f07bf001bc00dc007b01ed001ec0a4c007b04d5001ec214c007b02b3001ec1d1c007b019b001ec05ac103d00378651800de162a00378418800de0dda00378208800de06fe00378233800de082a003781c3800de06d60037858c800de075e00378209800de17e200378589800de010200378100800de08aa00378228800de02d6003783a3800de0e76003780e3829820057040f0015c318c005704050015c100400570ba30015c0ff4005703fb0015c00a4005706e70015c0ca4005707f50015c002400570bab0015c0344005700110015c328c005704110015c0dfc005704670015c00040057000f0015c1054005703870015c0dac00570b190015c3374005708250015c2cf4005702890015c2554005705050015c0af4005703630015c2c9c005702e10015c0b940057050f0015c03b40a5900298651800a6000200298007800a6162a00298418800a60dda00298008800a60822002981bf800a608ce0029820a800a6070e002981b5800a6163200298207800a60012002985f8800a606c2002985f4800a61192002980b0800a613b2002980f6800a609d20029815282c4a00370c63000dc101400370401000dc002400370bab000dc2e8c003703fd000dc0fec003706e5000dc328c003702cd000dc20cc0037001f000dc168c00370a43000dc103c00370cdd000dc006c005306e70014c00140053068b0014c03540053002f02c24006e1946001b80008006e001e001b858a8006e0022001b82088006e06fe001b82338006e082a001b81c38006e06d6001b858c8006e18c6001b82028006e0802001b80048006e1756001b85d18006e1486001b841b8006e081e001b85f88006e06c2001b85178006e104a001b817a8006e09d2001b85398006e05e6001b83328006e1726001b8195823fa0023000f0008c318c002304050008c100400230ba30008c0ff4002303fb0008c1b9400230ca30008c2e84002303ff0008c00440037001b0014c00a4005700370015c016c0057002b001ec108c007b042f001ec1904007b003d020d400de194600378000800de082a003781c3800de001e00378014800de07a600378518800de057a0037800d800de002200378207800de18c600378202800de0802003785d1800de07fa003781fd800de113600378373800de0652003783fa800de0dca00378385800de0012003785d5800de148600378209800de19ba003785d0800de07fe0037817e800de18ea0037831f800de126e003785d7800de084600378178800de16fe003785ab800de019600378427800de0f260037823d8180a005700010015c328c005704110015c0dfc005704670015c003c005704150015c0e1c005700290015c0f4c00570b3f0015c318c005704050015c100400570ba30015c0ff4005703fb0015c1b94005700110015c103c0057089b0015c1fd40057001b0015c01040057059d0015c1cf40057036b0015c2c640057086d0015c28c4005702bd0015c1b9c005703290015c002400570bab0015c290c00570cdd0015c2e84005703ff0015c016c005704230015c1904005702450015c106c005709d50015c033c005705430015c0bcc0057002f0015c0454005705f90015c146c00570baf0015c03ec1419) (ReplayFast.packedGroup 3 0x418004801061756004185218010608260041866e8010617e20041816980106003e00418632801060996004180208011e04f6004782278011e17f6004781658011e05660047834c8011e00ce062a8020c318c008304050020c1004008300090020c2eac008300110020c2e8c008303fd0020c0fec008306e50020c10440083000f0020c00dc00830c650020c034400830bf10020c006c008302d10020c0b4c008304cb0020c104c0083004d0020c007c00830ca30020c0dfc008304670020c0004008304150020c0e1c0083036b0020c2c640083070b0020c290c00830cdd0020c2e84008303ff0020c100c0083041b0020c00f4008304e90020c29cc008302f30020c19ec008305170020c102c0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0020c1054008303870020c0dac00830b190020c318c008304050020c100400830ba30020c2fc4008308630020c0104008f059d0023c314c008f04e9058e401060822004180078010600220041801b80106003600418168801061946004181b58010618c600418202801060802004185d18010607fa004181fd801060dca004183858010606fe) (ReplayFast.packedGroup 1 0x83001b0020c0b44008300110020c328c008304110020c0dfc008304670020c00040083))))
def a19 : List (Nat × Nat) := [(8,0x1c4070830013c071), (13,0x3880ff06002780e202c), (20,0x7102680ec06002f016808003e011), (21,0x7101fe0fc06002780e204d), (27,0x7f83f01ca0e006002dc102071), (30,0xe203e41ca0c805802a413a090), (32,0x7101fe0fc067830013c071)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54f000fc2f9c003f0c3f000fc1fbc003f02bd000fc069c003f0d17000fc120c003f02b3000fc0744003f056904284006e06ce001b81c38006e06fe001b81b28006e0db6001b861f8006e072a001b81cb8006e09f6001b84178006e056e001b83a38006e07ea001b82528006e0226001b81768146a002f0ca3000bc0d9c002f0411000bc0dfc002f0bf1000bc0a24002f0bf7059b400461946001181668004618c600118202800460802001185d1800461066001183bc800460002001181fe8004607f60011800780046058e0011856b800460012001185d5800461486001182098004619ba001185d08004607fe0011806780046000a001180088005e12ae001782178005e021e001783cd8005e0046001783088005e063a0017802a8005e1a2e001784a78005e0dbe001781898005e0632001781fc8005e0e7e04568008c318c002304050008c1004002300090008c2eac002300010008c2e8c002303fd0008c0fec0023000f0008c0b1c00230ad70008c0014002300cf0008c328c002302cd0008c20cc002307790008c168c0023087f0008c290c002304130008c10440023040f0008c337400230bf10008c2e84002303ff0008c100c002302fd0008c13a400230adf0008c10bc0023010f0008c1e6c002300230008c183c002306110008c015c0023002f0008c044c0023007b0008c0114002304ef0008c1b5c002300d503934003e0002000f820a8003e070e000f86318003e080a000f82008003e0012000f85d58003e1746000f85218003e106e000f82088003e081e000f866e8003e1946000f81fe8003e07f6000f85d08003e07fe000f83728003e001e001181b58004600220017800d8005e0042001781e98005e1462001785178005e057a001783738005e09b6001783fa8005e0652001780158005e0b460017800f8005e0b3a001780e08005e0082001782118005e0196001780098005e002e0047820d8011e14aa004781598011e11d6004780178142a00830c630020c1014008304010020c2e8c0083001f0020c1674008300210020c006c008300110020c003c008300090020c000400830ca30020c2fc40083063f0020c2fe409cd001f86318007e080a001f82008007e1746001f81fe8007e0002001f80078007e0022001f800d8007e0042001f80048007e1946001f81b58007e07a6001f85178007e09b6001f80158007e0b46001f82078007e07f6001f83738007e0652001f83fa8007e082a001f81c38007e1462001f815e8007e05d2001f83728007e0e16001f85d58007e1486001f841b8007e0826001f866e8007e1742001f81ff8007e0806001f800f80106009a004185f6801060d12004183ce801060f7e004183508010612620041829e8115a00570ca30015c1054005703870015c0f4c00570a310015c0dac005703ad0015c104c00570bf10015c20b4005702810015c139c005705030015c2f7c005701ff0015c06ac09050021800d8008600220021865180086001e002181b58008618c600218202800860802002185d18008607fa002181fd800860dca0021800480086175600218521800860822002182078008600020021866e80086059a002185d08008607fe0021820180086088a002182ec800860ef6002185f1800861536002182dd80086175e00218195800860b7e00218219800860042002b82ce800ae1066002b80e0800ae16a2002b8373800ae17d2002b8517800ae0836002b817a800ae146e002b80958197200430c630010c1014004304010010c2e8c004303fd0010c0fec00430ba10010c0ffc004304030010c006c00430cdd0010c1dec004305c70010c1b7c004303f90010c002400430bab0010c1114004300110010c16ec004304330010c034400430bf10010c1394004305d90010c2a6c00430be30010c003c004302e90010c1b9400430a430010c104c004300010010c007c00430aa70010c2d3c004300e703e64006e1946001b80078006e06d6001b86318006e080a001b82008006e1746001b81fe8006e07f6001b83728006e0e16001b80048006e1756001b85218006e106e001b820a8006e0826001b82088006e081e001b80008006e19ba001b85d08006e07fe001b83768006e003600218483800860042002b81e9800ae1206002b8517800ae0846002b8373800ae0fea002b8065800ae00a6002b8014800ae0652002b8217800ae0b3a002b800b800ae1636041a8010c006c004300110010c003c00430c630010c1014004304010010c2e8c004303fd0010c0fec004306e50010c328c004304110010c0dfc004300090010c2eac00430a430010c10540043040f0010c000400430ba10010c0ffc0043002b0010c108c004300410010c10bc0043006d0010c031c0043059d0010c0704004300210023c1d14008f0be90023c2954008f016d0023c1b9c008f04db0023c0acc008f05c90023c0af40f65002182088008619460021863180086080a0021820080086174600218008800860036002180208008600da002182ce80086038200218004800861756002185d08008607fe0021821780086018e00218015800860846002183768008606fe002182338008600020021800780086082a002181c38008606d60021858c8008607fa002181fd800860dca00218385800861486002182078008617e20021820d80086008e00218274800860042005b85f58016e145e005b802d8017e0766005f85398017e09aa005f83898017e032a005f80ab8017e0efe005f839d8017e055607648010c318c004304050010c100400430ba30010c0ff4004303fb0010c1b9400430021002fc1b9c00bf07f5002fc001400bf07b1002fc1e7c1721005b82088016e0382005b83768016e06d6005b820a8016e070e005b81bf8016e17d6005b85178016e0766005b826a8016e0e26005b80ca8016e02ae005b83bf8016e0e76005b815481d92008f04110023c0dfc008f04670023c1054008f03870023c0dac008f0b190023c0a24008f03cf0023c09e4008f008d0023c2134008f077f0023c0e7c095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1181ff800460022001b820d8006e002e001b82748006e12ae001b82178006e018e001b80878006e0046001b800d8007e02f2001f85c18007e18d2001f82a78007e10a2001f861f8007e0ad2001f815e8007e05660d16800dc328c003702cd000dc318c00370405000dc100400370ba3000dc20cc00370009000dc2eac00370ba1000dc0ffc0037000f000dc2fc400370001000dc21fc003703fd000dc168c00370011000dc106c00370017000dc13a400370957000dc10bc00370023000dc043c003700c7000dc31dc00370779000dc0d9c003703fb000dc0b1c00370ad7000dc105400370197000dc0e1c00370a43000dc119c00370411000dc337400370423000dc122c0037001b000fc32dc003f) (ReplayFast.packedGroup 2 0x461946001181668004618c600118202800460802001185d1800461066001183bc8004607fa001182d18004606ce001180008004607f60011800780046058e0011856b80046082a001180cb8004610fe001181c3800460012001185d5800461486001182088004619ba001185f8800461742))))
def a20 : List (Nat × Nat) := [(7,0xe2030013c071), (8,0x7101fe0fc07203000e202c), (11,0x1c407f83e41c80c906002b413e09d), (21,0x1c407f03f41ca0e006002b414009d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3870017c119c005f06ef0017c065c005f00110017c0a74005f02050017c0b3c005f08b10017c21fc005f0ca30017c1044005f037f0017c290c005f0cdd0017c0b34005f0bf10017c2e84005f03ff0017c2cb4005f042f0017c006c005f059d0017c20cc005f0af70017c2d9c196d001b83bc81e6a002300010008c10540023000f0008c065c002306ef0008c21fc002302c70008c0e1c00230ca30008c10440023037f0008c318c002304050008c1004002300090008c2eac00230ba30008c290c002304670008c0ff4002303fb0008c2fc400230011000dc0b440037001b0017c0eb4005f03af0017c0dac005f0b190017c2184005f002f001ec09ec007b0037001ec13a4007b0be7001ec00f4008304f50020c2084008301e10020c078c008302050020c29c4008302a50429400f617e2003d8274800f6082a003d8208800f61946003d858e800f6003e003d8265800f602fe003d83a382fea006f0ca3001bc09ec006f0411001bc0dfc006f0467001bc0dac006f0415001bc0e1c006f0b19001bc1bbc006f040f001bc2fc4006f08cb001bc2ce4006f03cf001bc113c006f0b3f001bc07ac1465002f8007800be1946002f8208800be06fe002f8233800be0002002f800d800be06d6002f820a800be070e002f858c800be10c2002f81d7800be075a002f80cb800be0dde002f843f800be058e002f8631800be080a002f8200800be1746002f81fe800be07f6002f85f8800be005e00378274800de17ce0037801b800f609ea003d8410800f603c2003d80f1800f6040a003d8538800f6054a0852801bc003c006f02c7001bc318c006f0405001bc1004006f0ba3001bc0ff4006f03fb001bc328c006f0411001bc0dfc006f0467001bc0004006f001b001bc0dac006f0415001bc0e1c006f0b19001bc2fc4006f087f001bc00bc006f04e9001bc2f9c006f02f3001bc2e84006f041b001bc0044006f02d1001bc2b5c006f0197001bc0024006f0bab001bc290c006f0413001bc3374006f0b1d001bc007c006f059d001bc17f4006f02b9001bc1de4006f0517001bc019c0d15002f800d800be0022002f8168800be001e002f8000800be082a002f81c3800be0012002f8651800be17e2002f8465800be0996003c800dc0044003702d1000dc000400370c63000dc101400370401000dc2e8c003703fd000dc0fec0037000f000dc0b1c00370ad7000dc105400370197000dc21fc00370387000dc104400370009000dc2eac00370ca3000dc2fc400370ba1000dc0ffc0037001b0017c0acc005f00050017c106c005f002f001bc31dc006f04e9001bc255c006f042f001bc00dc0083059d0020c07040083084b0020c324c00830a610020c0da40ea100378000800de18c600378202800de0802003785d1800de07fa003781fd800de001e00378163800de15ae00378209800de0012003785d5800de19ba00378169800de0ef20037854e800de175200628017c0004005f04150017c003c005f01970017c1bbc005f087f0017c0e1c005f0ca30017c1044005f037f0017c119c005f00090017c2fc4005f02890017c2fdc005f027d0017c3154005f08610017c2b64005f04cb0017c1cd4005f02050017c0f1414f1001b80088006e05a2001b80008006e082a001b80078006e032e001b843f8006e070e001b82088006e18c6001b82028006e0802001b80048006e1756001b866e8006e1946001b85d18006e17e2001b85d08006e07fe001b800d800be09d2002f84ab800be085e002f8010800be0b3a002f843a800be1096002f8649800be14de002f8428800be0362002f814881dfa004304130010c1de40043004d03cd4006e0002001b80078006e113e001b843f8006e0826001b82088006e18c6001b82028006e0802001b80048006e1756001b866e8006e1946001b85d18006e17e2001b85d08006e07fe001b81448006e18aa001b82ce8006e0996001b82fe8006e0ef2001b83cd8006e085e001b842e8006e04de001b844a8006e04ea0ae08008c0004002304150008c003c002301970008c21fc002302c70008c0e1c00230ca30008c10440023037f0008c119c00230c630008c1014002304010008c2e8c002303fd0008c0fec00230bf10008c168c002303670008c20c400230011000dc0eb4003703af000dc2c640037001b0010c09ec004300210017c13a4005f0be70017c13d4005f001f0017c05fc005f074b0017c08dc005f023d0017c1d1c005f02170264400861946002182088008606fe00218233800860002002181b380086082a002181c38008616320021841880086001e0021844f8008610fe002180048008617e20021859c80086104a0021859e800860512002184aa8008616b6002181b18008603520b26800dc328c00370411000dc0dfc00370467000dc000400370c63000dc101400370401000dc2e8c003703fd000dc168c00370367000dc105400370387000dc004400370b19000dc003c0037087f000dc00dc003702e9000dc0ebc003703ad000dc0b3400370833000dc1de400370831000dc0fec003702c7000dc2b5c00370197000dc002400370bab000dc290c00370413000dc103c00370cdd000dc2fc400370ba1000dc0ffc00370403000dc106c003700cf000dc00140037001b0010c13a400430be70010c0bcc004304f50010c007c004302b90010c1a2c004306110010c019c004306fd0010c0114004306250010c105c0ba1001f85f88007e09d2001f84308007e0dde001f820a8007e0822001f82078007e0a72001f85388007e03de001f84298007e054a06ea800dc318c00370405000dc100400370009000dc2eac00370001000dc2e8c003703fd000dc0fec0037000f000dc0b1c00370ad7000dc2e840037041b000dc0014003700cf000dc328c00370411000dc0dfc00370467000dc0d9c00370415000dc0e1c00370b19000dc103c00370329000dc290c00370cdd000dc2fc4003703ff000dc2094003703cf000dc09e400370b35000dc0af40037084d000dc10bc003702e1000dc008c0e5d) (ReplayFast.packedGroup 3 0x4181788010609f6004181bd8203a007b0415001ec1044007b0367001ec0744007b01cf001ec2144007b074702b4400be0002002f820a800be070e002f8233800be001e002f8377800be032e002f8008800be053a002f8102800be059e002f8631800be080a002f8200800be1746002f81fe800be07f6002f8163800be15ae002f8004800be1756002f8521800be19ba002f8651800be1742002f81ff800be019e002f8002800be005e003d858a800f61206003d82d1800f60846003d8009800f6020a003d8285800f600ba04a68017c318c005f04050017c1004005f00090017c2eac005f00010017c2e8c005f03fd0017c0fec005f000f0017c0b1c005f0ad70017c0014005f00cf0017c1054005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41814e80106040a004185d080106005e0041820d80106007a004182d1801060012004185d58010607fe004185f88010610fe0041845880106165a0041821780106018e004181678010614860041820980106081e0041866e80106021e004180118010615ba0041801a8010600ce0041808e80106084600418289801060a320041813580106056e) (ReplayFast.packedGroup 1 0x41863180106080a00418200801061746004181fe8010619460041800080106082a004181c38010608ce00418007801060dde004180cb801060022))))
def a21 : List (Nat × Nat) := [(8,0x1c407f83f0180071), (13,0xe201c409e02f0150080022008), (15,0x7101fe0fc07c03801a80cf060027c13408e), (16,0xe201c409e02f0168080022008), (23,0x1c407f83000e2049), (27,0x3880ff07c83941920c0056027c13a030), (30,0x3880e406482b41560a9), (32,0x7101fe0e406002000e202f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xba10006c0ffc001b04030006c1114001b00010006c003c001b087f0006c0044001b0cdd0006c1dec001b05bb0006c10cc001b00d10006c2e8c001b0a430006c2f8c001b0b6b0006c0ba4001b03050006c2424001b0baf0006c2fc4001b04e50006c1764001b0a9b0006c0ff4001b03fb0006c0b1c001b0ad70006c1a24001b0b650006c2d24001b013105a74002e000a000b807d8002e0dfa000b832f8002e0a16000b800580036001a001b83358006e08ae001b80588006e061a05368001c004400070cdd0001c2e84000703ff0001c100c000704450001c176400070c630001c1014000704010001c002400070bab0001c2a6c000700010001c2e8c000703fd0001c0fec0007000f0001c0b1c00070ad70001c21fc0007077b0001c16ec000704330001c035c00070ca30001c10440007037f0001c119c00070a430001c2f8c00070b6b0001c0dac000704150001c0e1c00070b190001c0ba4000703af0001c0eb4000703050001c242400070baf0001c1f6400070bf10001c1394000706ef0001c104c0007040f0001c0b34000704090001c168c000708330001c1de4000706890001c00bc0007041b0001c01140007042f0001c006c000700030020c1bcc0083012f0020c2d0c169d001b82098006e081e001b80208006a008b036b0022c0114008f0a550023c07ac008f0a330023c0d8c008f01750023c085c09ad004580ad801160e8e004583a58011614660045823480116031e004581178214a008300570020c01540083042d0020c19ac0083012d023a400be01ae002f807d800be1522002f86458204a002300010008c10540023000f0008c065c002306ef0008c0e1c00230ca30008c10440023037f0008c318c002304050008c1004002300090008c2eac00230ba30008c290c002304670008c3374002303fd0008c2e84002303ff0008c0044005f029d0017c0814005f02cf0017c00bc0083041b0020c0104008b036b0022c2c64008b0b150022c0f4c008b09030022c2184008b05a30022c2cfc008b04230022c20ac008b0b110022c004c008b01050022c0bf4008b042f0022c129c008b005d0022c046c008b05b30022c160c008b02b30022c1674008b01c1052a4010617420041863180106080a004180178010608360041800080106082a004181c38010608ce00418007801060dde004180cb8010600220041814e80106040a0041816780106116200418200801061746004181fe8010607f6004181638010615ae0041843f801060012004185d58010619ba004186518010617e2004181ff80106165a0041821780106018e0041801e801060b4600418022801060b3a004183bc8010616c60041863c80102008b0ca30022c0004008b04150022c0e1c008b04670022c003c008b06ef0022c065c008b00110022c0a74008b02050022c2e84008b0c630022c1014008b002f0022c106c008b003d0022c22c4008b087f0022c1044008b037f0022c0024008b0bf10022c2bdc008b0cb70022c21f41675) (ReplayFast.packedGroup 4 0x1ff0009c074c0027073b0009c062c002707850009c246c002704a90009c06a4002708ab0009c1d7c002704b90009c0bf4002704230009c0bc400270013000dc114c0037011b0253400360006000d8008800360002000d820a80036001e000d80cb800360dde000d843f80036070e000d82088003618c6000d8202800360802000d8004800361756000d86518003616de000d817e8003618e6000d8378800361266000d842880036053e000d84a1812d2001700030005c0044001700010005c003c0017087f0005c1054001703870005c318c001704050005c1004001700090005c2eac00170ba30005c290c00170ca30005c2fc4001708350005c139c00170c730005c2dac001703d30005c0a040017002b0005c28c4001701a9026f4000e0022000380008000e18c6000382028000e0802000385d18000e07fa000381fd8000e001e000381638000e15ae000383778000e10fe000380048000e1756000385218000e082a000382088000e081e0003866e8000e1946000385d08000e07fe000382018000e088a000382ec8000e0ef6000385f18000e1536000381828000e0b76000385d78000e16d6000384848000e0866000380688000e01ae000380018002e0016000d820d80036001a001b82ce8006e0382001b852a8006e0566001b80ad8006e0e8e001b83a88006e056a001b80e98006e0cd6001b82b38006e022a001b817982d22001b00030006c318c001b04050006c1004001b00090006c2eac001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3856b8000e000600058005800160b46000580068001606d60005858c8001607a60005859f80016162200058217800160022000582ce8001600460005801080016006a000580028004e0846001383208106a00230ba10008c0ffc002304030008c0034002302e90008c004400270c630009c000400270ca30009c10440027037f0009c119c0027036b0009c1054002703870009c2c64002700030009c003c002703d30009c2cfc00270b110009c10bc002706870009c0ebc002703ad0009c2fc4002703ed0009c0df4002704050009c100400270ba30009c0ff40027000b0009c168c002701970009c1bbc0027087f0009c002400270bab0009c290c002704130009c1d44002705670009c0b3c0027) (ReplayFast.packedGroup 2 0x2c1014000b04010002c2eac000b0cdd0002c2e8c000b03fd0002c2ff41869000386318000e080a000382008000e0012000385d58000e00020003866e8000e1946000385d18000e07fa000381fd8000e1742000381ff8000e0822000382098000e082a000382338000e1486000381bf8000e070e000380078000e058e))))
def a22 : List (Nat × Nat) := [(1,0x710180071), (2,0x1ac01fe0fc07c83901c20d406783141800ad04f0260120084038814006000e), (34,0x72835019e0c905f02ec16e0ad054827c13a037)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1682 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1682 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1682 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1682 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1682 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1682 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1682 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1682 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1682 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1682 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1682 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1682 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1682 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1682 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1682 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1682 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1682 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1682 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1682 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1682 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1682 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1682 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1682 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1682 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1682 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1682 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1682 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1682 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1682 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1682 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1682 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1682 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1682 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1682 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1682 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1682 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1682 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1682 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1682 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1682 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1682 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1682 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1682 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1682 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1682 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1682 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1682 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1682 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1682 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1682 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1682 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1682 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1682 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1682 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1682 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1682 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1682 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1682 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1682 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1682 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1682 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1682 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1682 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1682 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1682 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1682 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1682 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1682 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1682 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1682 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1682 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1682 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1682 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1682 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1682 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1682 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1682 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1682 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1682 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1682 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1682 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1682 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1682 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1682 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1682 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1682 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1682 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1682 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1682 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1682 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1682 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1682 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1682 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1682 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1682 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1682 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1682 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1682 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1682 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1682 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1682 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1682 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1682 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1682 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1682 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1682 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1682 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1682 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1682 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1682 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1682 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1682 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1682 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1682 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1682 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1682 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1682 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1682 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1682 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1682 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1682 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1682 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1682 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1682 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1682 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1682 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1682 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1682 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1682 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1682 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 31, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1682 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8351) : outRef i%2≠0 → outRef i/2<1682 ∧ newAt (outRef i/2)=i := by
  by_cases he0_65 : i<4160
  · by_cases he0_32 : i<2048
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
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
    · by_cases he32_48 : i<3072
      · by_cases he32_40 : i<2560
        · by_cases he32_36 : i<2304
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
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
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
        · by_cases he40_44 : i<2816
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
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
          · by_cases he44_46 : i<2944
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_56 : i<3584
        · by_cases he48_52 : i<3328
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
        · by_cases he56_60 : i<3840
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
  · by_cases he65_98 : i<6272
    · by_cases he65_81 : i<5184
      · by_cases he65_73 : i<4672
        · by_cases he65_69 : i<4416
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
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
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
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
      · by_cases he81_89 : i<5696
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
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
        · by_cases he89_93 : i<5952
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
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
    · by_cases he98_114 : i<7296
      · by_cases he98_106 : i<6784
        · by_cases he98_102 : i<6528
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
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
        · by_cases he106_110 : i<7040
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
      · by_cases he114_122 : i<7808
        · by_cases he114_118 : i<7552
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
        · by_cases he122_126 : i<8064
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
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
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8351 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8351 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8351 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8351 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8351 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8351 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8351 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8351 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8351 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8351 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8351 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8351 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8351 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8351 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8351 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8351 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8351 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8351 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8351 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8351 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8351 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8351 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8351 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8351 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8351 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8351 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 18, newAt (1664+i.val)<8351 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1682) : newAt i<8351 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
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
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
