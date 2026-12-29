import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x32548f957495c0346c78c56fc619188d59b158c5772a0055915c0a6656f55a12d282162b482122b3d5a02a8ca060510a0512544d511884ff1be04741b095b656b959f567826d081c78908102031e20786080159d1cb463118f413a04e463518cc63204d826e099c26607801c106fc1be else (if page < 2 then 0x57e55f63484e5434bce553b655f857d4cb132cccbe38f4e3c32fce3e3b315f457a15e257555cc570d5ba56cd5a930a0edc2d54b6137acde93b58ed02ac0aba36e0ec957c55ef57b15e757855d457095b956c95a826008532124852377c7631d58db01d74daf57048f423f0bb623f8bbb else 0x53810353a159752d54c1558558f562948750713e74fbd5214c852cc541554b33c93fb4ff0c7e4ea93f94e9d3f845313f7452510944210c54ea10c246051404b9d10349d10b6440517e45f112643fd0fe42910a24284e933a50f013a54f023c0d5fd57f15fa57dd5ea57955c556ed5b5)) else (if page < 5 then (if page < 4 then 0x1f1c7c61ed479f1e646a61a1c68519a4668199c666199464e101c40610104030fc03e00f403ca0ee83b60e64f593d4cf4c3ce0f363c7cf1b3b74eda3b48ebe3a88e5b3958e4c3898e0737b0dba35e4d48335cc392d8cadd2aeca12265891421587941da064618285a70e1c27608701cc else 0x3118c44277c60116e81e258a5625363cd8c3610cd83170c513134b902e3cb8e2e34b8a2e24b872dfcb7e2decb7a2de0b772dd8b6f2db8b6d2db0b6b2da4ae82b94ae228b8a2d2870a1928589a926a09a722b88ad22608922228886220c882220487f21f887221c4870218c86221847d9) else (if page < 6 then 0x50053ff54553ad53cd57a55e12ee557551249f527c55314f0552954d54f553b494d26152912604e493915189460517938e496912c44a50b8429d0a542a104b4124f192840eca3b2c7913944645190ce3738e08472d40842341c8442d307532aac736324474c2a906091810d473358607 else 0x45a4d3b3aa88ff2d7161e16ad1190028d4430f89dc322cb9a2c4ca5c25f8d023a48e0e1fdcec83ad4eb4393ce1d3870dd93b54ed400f0da73cacf343d44f4a58a1623587561c586d618586961758596155851613584960f582d606580c01c3d50d1542742f51dd91b2184896456593fd))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x301416b062023817b423f50514c352454b7505d26b4da018a509956d533d1cd4395121528549d5270e5755a54d34a281a739092f554612f743550cf433936543751c553891ab4ee53b7546916f3dbd11d090d62632f06fd32d001e00a924b44fcf5b1de16201fe065d46d401811386fc else 0x4c50e0c52cc60b4564758271819117ac1a334a89b708941db04749fe28013e504a90c128f520444dcccf43a90c044d54c9528c69c519d09944594a7445d4a64244fde54e46bb207084317605e707e0b590904e5d26e425206802553328cd00564d5b35782d10b642f60cb8c0037d0c02) else (if page < 10 then 0x3bbc9b60148621006493a24f4ca50c14246250c5f60b5c9d6524820c3bf11d13aa162126d05d417901603a413b306c85d24ac854926d5624325cea71764e0826cd6273834d24185cd25494549952600993848b712dc8b142974b9b340cda83768b152978e503410c8d2e70da9383ce4d else 0x22f07f9267c9a0216085743a45403c5825352782c24c445ec170c1a6164075c3a706e127dcccb44482880a4424904cc7624a242593220a990a4ceab1c60e410950574250081825541ea1de8d41092845030045f3177cd1e1bf904c38ec6c645dcf413bcc3d619d46aa1eb065e2e44b92)) else (if page < 13 then (if page < 12 then 0x3cc8eeb478ceec2dc07ec39eca7316b02f409209f807fcac24898a8e04d46100f689872648d263f54a32262d1932bacb8b16ccf5d3274df0283d09a4f98161208025d1b0c81b2134ab2443c5f5279c60339b8b5a494898937bcd3926e0ca43bf8830533081506541e311087ab1ae4688 else 0x261548f3e45420489524a4b5145d4b253a04e98f10555553555d162a4e24ced2a985f442a401f2d9d1464b8464032ecefb183838d43b11fe3310f6b587d310445405616a8b6400f8bc20a8c29c093c94d06acf6607942de09f473453641e905785ef508d38744e94c61b246df11a46e8) else (if page < 14 then 0x4f206b610e0d3f3c4cb251b986c744907c429f0618492508e42b90f7262898f265498c3104cb93010e800074aa707352ba5084d054f88e8e3c2cf7e1ad47f5115cd712accd771d6ccc72b5c9b23a185fc240c79344810dc52402b04e913f63b3960d583012f1f202d33e3862227e443f else 0x1ff09c53a806bf2324d1c3e249130f791b811c081404488cb23485da33e45891f9c7f64bb460c1c6c5fb1ba8c931cc92b917b802d211452f18b45062fcc841129c9fa24ac5e051c444c33c0f9d23e8db323f49fb1744d2021546e2488ca6252c905720244a80150953021008051f8efa)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x51f534755cd4e952ad5994d2933c4ce120c4cc110d41292294f8d42b51bd4a953fd5793774275462104d55ed22f50553554d4c3fe0f6536f1b38b9936502823c3009717c804d2a04a7100e52823c109863ef898434ac0931775418213105214f924800ec444026ce4643a1405072409c else 0x480c377242890c079cee14e51070547550f535931648614574dc9456529557146ec0fe0374e1e387cdb45478dae377910c442d04454f12625401542547153e47051c254d11be48f459936b4dfa48c942a51b156a462d35a36c41ca4ac523e55c921a50e943b4d891eb4b11436566942f) else (if page < 18 then 0x3ac0b323304f5c4195212504d22b47c520548e94dd34c0fa154e106903dd49a413957752f10e22400716549d50850c925417a54fd55951744d20b884f3934050391b34f4d0df35fcd7b544c21a35f021b38850cc416954055f10810e194ed378c27453b137539895114dd1376072d294 else 0x413d1b745884854c7d326323ceae305d3d04ed047e3b8c4e905cd1b4256065f19247ad19d81bc1238d9b419ceaf386006c0c8c9693864e15253151f4871208087507e41fd1df52584094211346399143943e08ca46a8a93531ca3140212d905fcfa3115955354dce16440139a3a08f2c)) else (if page < 21 then (if page < 20 then 0x4d98b6a38505dc38b8e2a14554dc3f7d3f14e5943845513862d1d0f024854f74e352354bf097f48192554d2536c0aa10d14a6928d1cf93604d7d0833b00ebc484d57f4ed5546380ce293afc107420954511b8f2725394b953682852a854f6551d580444d38a48749074f3d1e236713bf else 0x38b53c63d7831049954c44e70a29535d6194078e012cc477f3f2901343352ad00a4d1a32804803d153c44900d1232993574598e0420207233034fa433200bd3b104bf48644ba4d412dc5589520537810854e807248b0fd75204ab755f94973b8924c53293ed3fd50733dc1211561d29e) else (if page < 22 then 0x3dd4d744d8c1b501bd1e84834fd24a4891e3e315264b5d4834bd14bd22f507c3aed0e7554545b403d01233d915c42b120b5538391411d02e40d13073af410530ec7742880e1a35990f332d4f43421508a47791d347812df3f6c9970c0d2412a50e2753a921542a934c2de48b945c0a2a else 0x446ce252ab0f630b391b64b807af1e9d1ae1e952f13ce50e335d807339c4f293cf8f3a3d20e8438a156e4be90803d4103a2e61072523139855501bb55f49544568ae33ecd2af4a20e32532c9d535c0e692c4520241507f33f1d1a219cd19d3e3d01c40586714074fd152c4ff13c91469))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x2440ca248a11ed484118e3e793e134308162a78fd032101044558965399cbd8423522720c4a834804bfb37b4c1530700351d7d0d30bb062f00c063029ed28025b90f44889256479d1ee479906f536c0ef258872402989931c4090e24107ff307cd644ca90213f591fc4bec4c811209e0 else 0x142804503c4c250290d6814ad2fd146851e06040b813ec4ce406031413e0656343cc9e0c082ac3644d923660d9a3618fea123c45f0a606c448d13154b3d42c4c0cc032010c26149c58e305830f43f55434b6c97103208c7254534b135082a013cb854f44c130c208d14a309723538d56) else (if page < 26 then 0x13dc6f732a02eb2118c1e24d84f013c451d2d08b282488f794c3871e20ac82621380ad3a7c704031c9012d0c7c53ab532830500ae01300be2d10b4548280e41d381640ab8c1111cc49202b02801b5c4fa1bfc2ea3d3c82c25bc0b925b07292528e9925247251b3497a13a093e1c44959 else 0x3efd33a12c407c4d5143d0ab53582b7cf610c548f74d04aea47dca150ff502647cd02347c839847e0f861c350392cb44c037c86cc20348362a08a751ccca7648b80950ac870630c14160b7cf99205d06e3e080c9130c8194c3ca9524bc9333030a9d3decf98414c58c1d180964665209)) else (if page < 29 then (if page < 28 then 0x35b4f9f01446933e00c2a40293e440302c750c500d1a492a129f4fc946a11c74164ffd4a60f4928aca7f10052d61534a9c102c3c34bc83ff46a4b2c4ae12c73ff91a729c8a7029e025b0fb48400fbca742ca54274b00b3e0f2cb2b4cf84e54d14f0746454b0520927f4694d782dcc4bc else 0x3df4f9c3f652be4d6c7853e4106338911bc4838fc64784fc524604d83eec81226091f63dfc5313ca13bb3f6098848dc3ee3a203aa1cfc3a70ea43a84650b5729f87483a1d1ce4090eac10148e60c6c912302020a4d342cd40883eb0618ee54094fb23f10000414140d3f34694195d18f) else (if page < 30 then 0x14803d82fac9322e5d06d0aec7081c3ca9b2a307a63c24bed1c24aa04ef06de1c80f442a402e60b9507738082e7251880209f04890a2456514384882a7ca843c213b20af0f0a0268c2411ec7024d648c624344ad28f04f502f003f1c4874b01380a53a5c80c13888002088b8c1b2cb95 else 0x58b4b65248cb94148491c147cb6630245661c987223eb40401244292029c70c01ec81014a4b93)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5441510544151035411a6397046326c8c82497478954415105441510442c90537e4cac1a343d854402b239f0df33ca8ef527049b722686ab3b910e23c70ac0398913121a8e614a9932e00ec25b11dd51020c42eb1f1cdf437e90d5244d132446c8ad38351970a5c30400043071964b0a else (if page < 2 then 0x5441510320d510544151054415105441510544151054415105441510544151046d51c9544151054415101ae95100bd85c9544151054404c454409b85441510544151054415103a7951054415105441510544151043c5510544151013a151023615103c506712df951054415105441510 else 0x54415105441510544151054415105441510544151054411ce54415103d1c92954415105441510133d51054415104520919431890354411453c9551012095105440b05544151054415105441510544151026cd5105441510544091c544151054415105441510544151054415105441510)) else (if page < 5 then (if page < 4 then 0x544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054404fb544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 6 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544025d54415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x5441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105440a935441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x54415105441510544151054415105441510544151054415105441510544151009955101431510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 10 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510)) else (if page < 13 then (if page < 12 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 14 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 18 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510)) else (if page < 21 then (if page < 20 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 22 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x544151054415105441510544151054415105441510544049f5441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 26 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510)) else (if page < 29 then (if page < 28 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510) else (if page < 30 then 0x54415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510544151054415105441510 else 0x151054415105441510544151054415105441510544151054415105441510544151054415105441510)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x3f80fc076037fc07603700fcec25b3b08fff03d80fc077ec07602b00dcdc23f3605b00f8070037019009802d3605b01d807c03801b80c802d31084f101880a4023c406202d008f101880b4053880bc052011c405e02d008e202f01680a65a11f968447881b406202dd603b015802f580ec05a02bec05a02b005f602f01680ae52111e206901880a7380dc052027dc052027003e701780a404f84042019008e1010807402308074032011c202100f80470808403e0198403e019008c201f00e80663e11d8f84663e1118e8446e808403a00db603b00d802ed80ec03e01bb601f00d802fb00f806c0176c07601d00df601f00e806fe01d00d802e32111c20590108066100f806402f5c06e01f00bd700f805c00fb807c02e007ae03700c805eb807c032017dc03e01900bfc032017003cd016807401b3403a011006da01d0088036d00e803401724052011004c900c804401348064022009,0xab60a880a5b0a450a2f0a0109d309bd095908f508df08b108830855082807fb07ce07b807a207740746071806eb06be06a8067a064c061f05f105c305950568053a050c04df04b2049c04860470045a042c03fe03d003a203750347031a02ee02d802aa027d024f022101f401c60198016b013f011100e300b60089005b002d0000) else (if page < 2 then (0x2fa171be8587d81ac0b603bfe07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161ee06702b80dff81dc0ae037fe07703380dff81dc0ce057f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e213bb884dee212db884a6e211fb88476e2119b88447881b40d20318103e81c40dbc40da04d016fd03881b405bf40e206d026f103681ac09bf40e206d035c081e40e2069e206902480a7c81c40d2029f20710348127c81c40d2067b0853ec214db08526c213bb084dec212db0847ec211db08466c2111c205d02c8087e81840ba01dc205d0268077081740b601dc205d02d8137c81840b2019c20590248067c81840b2049c205902b8067081640ae049a7847ff80fc05e01ffe03f01b807ff80fc06e02ffe03f01d807ff80fc07602f,0x942092c091608e808ba088c085e0830081a080407d607a8077a074c071e06f006c20694067e06680652063c0626061005fa05e405ce05a005710543051504e704b9048b045c042e040003d203a4038e03780362034c03360320030a02f402de02c8029a026c023e021001e201b401860158012a00fc00e600b8008a005c002e0000) else (0x43801e1400bfe0fb07b82fe020ff07d83dff41f60db05dfe83ec1d60bbff07e83ec1b7fe0fd07d83ae020f907a83a7e41ee0d705bfe83b419a0ade90738324153f20e907382a7f41ba0db066f083741b609df906c8324133f20e106c8327e41c20d906bdf02f01760b20550268075f60bb05982afec17e0bb055fb02f81700b7059025806dee0b7059829fbc17e0af055df82bc1560a7eb05d82bc157760af055822fac1760ad055d782b415608be905882a4113620a905382279c16e0a7043f382dc15e0a7af054829c10f4209d04a82376c17609b045ed82ec13a09ba104c8254113ae0b704c825f5c132097043e882c4122089cd056824411b9a09d04882367412208d045e482a4122089c904c824411352099044821f24122089043d482441120878103c81c40c30207d0388186040fa079038c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe13bbf84defe11fbf8476fe119,0xafb0ae60ad10aa20a720a430a1409e509b609860957092808f908ca089b086c083d080e07df0789075a072b06d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x1fc0ae04e01f805c01ce005702700c002e00e5702a013802e0140073c013c09c03800780395c09e04e00b803c01cf806402600f004800c7f02b813007e0170062d815c09801b00b80317409e04c00e803c018b604f026006c01e00c57027813002e00f0062b013c09801600780315009e04c00a003c018ae04e026005c01c00c7e02b812007c0170043e015c09003c00b8021980ae048013005c010c8057024009002e0085702b012002e0160042b815009001700a0021e009e04801c003c010ae04f024005c01e00878027012007000e0042b813809001700700215c09804800b8030010808207fc0fffa07dfb03dfc81e7dc0efea075ed036f581afa40d3ca065e1030ee81776c0b7b2059d502ae881473409b92049bf01fde80f6e407362031ad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c01712009,0xa550a0c09c3097a093108e8089f0856080d07c4077b073206e906a00657060e05c5057c053304ea04a10458040f03c6037d0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xf4067d80dc067680a404bd00c80576013ac01a00be8072de2c703fe06603200fc04c0247c03301900780260123801980c80300130091980c805d013009003acc06402d809804801b7f02e816c07e01d00db801740b603000e806dfc0fc05701f80f802efe07c02b80fc0780177e03e015c07c03c00bbf815c07e03980bbf81c00ae03f018005df80e005701f00c002ef807002b80f006001770033015c06002600bbf81900ae03f012005dc00c8057018009002ecc06402b80980480177f02e815c07e01d00bbe01740ae03c00e805dc00ba057018007402efe05b02b80fc0360177e02d815c07c01b00bb8016c0ae03000d805d980b6057013006c02ec805b02b80900360175d02d815c03a01b00bbf815c0ac03f00b8059c00ae056018005c02cba05702b007402e0167002b815006001700a2e815c0a801d00b8051e00ac05401c0058028cc05602a009802c0145702b015002e01600a3f015c07c017008fe015c078017008f8015c060017008ff01e009e03e01c003df00f004f01e00e001ecc064027809804800f7802e813c07001d007bc016c09e03800d803d740b604f00e806c01efe05702780fc02e00f7c02b813c078017007b8015c09e03000b803d740ae04f00e805c01eb6057027806c02e00f5d02b013c03a016007ad815809e01b00b003d5c0ac04f00b805801eba054027807402800f5b02a013c036014007ab815009e01700a003d980c804e013009001c,0x1098108510651045102610140ff40fdc0fc40f7b0f320ee90ea00e570e0e0dc50d7c0d330cea0cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05d6059a055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 6 then (0x3ec1d60abed07582afb41d60cbef073829fa41ce0c7eb072f383976c19609bfb06e836f741b60cbf706b825f641ae097f706c835f641ae0c7df06c835f6c1afb60d5d706afa02f01700b20520252f412bea0b9b904adc8296cc14b7a0b3b9059dd82dc1675a0a9052ce826412b5608d045cd82341174e097043e3822410f4e089043c5821e2c10b0e085fa07903ae9033809fb81a40cfac0cf740b601bf605d02df702b805ec815c02fdc0b2057b6057fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05be4072019f2039014f202900cf901c80df901b8067901b80a7a8056500af501ef501cf2015,0x76607440722070006de06bc06a706920670064e062c060a05e805c605a40582056d0558054304fa04e504d004bb04a60491047c046704450423040103df03bd039b037903570342032d031802f702d602b502a10280025f023e021d01fc01e801c701a60186016501450125010400e300c300a200820062004e003b002700130000) else (0x2f01600ad05502901197c04001f40e806c02e00f3ab1c0c0d40660325f810007f03e81b80bc03b00ff5638183900e206d03300b7761abff81e40e407103701a00c805e02a014007c03b0180088025b40ba04f026c115c80b405602a008802400a0030013ca1d082f0079d00dd41700b201c00cb4c19182900498d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051910280041978c6a0ba01d70237683800c1b68d5e0d606a01580a96a0afe09c00e72c38b83980cdcb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078ed60fe03f76b07e01f39f1c5f811b6f581a27571a1f44197f43197743197f2f18df2e18d71b17ef1a17e6fd174efc1746d315fe75130ff21e5ee834daa808604200180093ac200080bf02000fe07d037017807c03be606b032018e0868003081780b005001f008003e01a0074e80f403e01e00ec05401aee05f02c015e0a604758410007903b016004001900b58010006102f01700a0020fd07c83d7ac1960ab,0xd2e0ce50c8e0c4f0beb0b920b7a0abd0a810a1209e1099609650933090108cf089d08790847081507c9079707650733070106cf069d066b0639060705d5059605640525050004db04b6049e0486046e0456043e0426040e03f603de03c603ae0396037e0366034e0337032002e102bc0258021c019f014800ff009b004400220000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xb802000e206e03601400611002800c004001100700223005801c008003201400447007802000e806802800c8e017007802000e80680291c02e00f004001d00a0032000fd07a03ac1760ad8003f41f40f407602ee000f907b03d01920b88003f41e80ec06e02ee000fd07a037019a0adf606f03601ae0c604b4001c20de06e03401411802c00800320160047f03c01de0ea07302ba020fe07e03e01e00e08003f41e80ec06e02f3c01620ae05602a0121d00b80548298148088ca055026811c08c045c001f20f607a03a01710007c83d81e80d805c4001f20f607403601717c04001f40f406c02e4001fe0fa07b03b81bd0007e83e81e80ec05e7c03801b20d606a02625006801800a404c008bc02000f20760340163801ba0da06a0330139f80e006e83681a80ccfc07003741a80cc04e6802c01400910470223401400910470230111600a004882381180888003841bc0d80680283601700a004c8250111c00a104f02701300908003fc1ec0ee06f02fb7817c0a004f826811df00f007483901900a8f007483981c80c80547e03c01da0ea0720333b01780b00568290119980ac04e0234114084ea05d02b015608a8e00ec03e01d00c8033a01c0ef008003c81d00e206701bff03c81840a003700f8066f008003c81c40ce05801bca00e406a03200dc06002d014804801400800272035019006e0290138048014004d706382e014009904a7702f81600af04d822f2015009804482181093a05d01e807c03b015006b811ac6d302700396a013809800e0063b817c0b005782a811d5500140060024600c204901c00640280118003c81d80c205e02800dc03e019,0x12d4127d122611cf1178112110ca108010360fec0fa20f580f0f0ec50e7b0e320de80d9e0d550d0c0cc30c790c2f0be50b9b0b510b070abe0a740a2a09e10998094f090608bd0874082a07e10798074e070506bc0673062a05e10598055c051204fa04a3044e03f7035f02f002a7025e021501be01a60181014200f900c700700000) else (0x8003f41e80db05d8277811abc0b405602a4001fa0f4070836c1771802c00dc04001d00c805b8417809d04d02501197804001e40e807102480665007103380dc0600290124600b0037010007c0320088e013407802000e80680292801b80c005a0290130022f808003e81d00e206b01dca009203801800a404c02488012406002000880380197102500a803400e006002ee2046013005801c008003cbc0ec06e034019c08c026b081d80dc068033811804d0007c83d01b00c9054c600b001f00c804400fd00b805802a4148087cc06402d81500360147602bc15a0a404e8246ec1600ad05202441177804001e40e606801c7382e01600a90520222dc1600a9052026410f760a004e825012208bff07e83d01c20db05e4001fa0fa07602e79416c09801b0063f81ee0e606b02db9816c0a8053821ae813c09c04d822bf81f60ea06d02eb6813c09c04d822bf01f60ea06d02eb5816c09804b821b5013809804a8213f01f00f507203523c05e01f00dc04001f00d0066c008003881840bc04d0100076740ba03f816c07c03b01900763004901c008003201600a4600c205701b80800320148e017007802000e80500177c03e81e80e807103080b63807d030808003a0140065f810007f03d01d80dc05e9401a007003001480980492c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc02000f207403401600717804001e40ec07403400e220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f008003e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b806002f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030,0x13e8139e135f131512be1275121e11c71170111910c2106b10140fbd0f660f0f0eb80e610e170dcd0d840d3b0cf20ca90c5f0c160bcd0b840b3b0afe0ac20a860a4a0a0e09d20996095a091e08e208a6084207de077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 10 then (0xe7e0fc07801f00e1c0c047ac4aa811e06a01780a803e010007c03a00e0025b02000fe076037017807c03801b80c802d1808400e005002000e806402c0100030012000f207403401840bc05802800e0041fc0fa071030817809a03b0105f80fe07903881b80bc03e01bc780bc03e01d808003e01d0074001f40c205e028007403200cfa07403881840bc04d01e00823806102d80ec04001d00a4780bc03b010007c02c00e9601c40d603b01800b4049fe0fd07c83d81920b89600ec06002d0120074017ac41e0070dc05e0274134094048eb103501980c9d5cd63ac4047ac40270006102f015c0a0037010006402940070030010006402c0140088038011ac41c00608003e41e80f007203601900b805455400c8044014009aa8013f906482c01520a404ccb00d804d01e00c005a024008f40376808f9f1bb6fc08003f81b80d605e01d80dfb51abc0d40660324001840bc05802800e004001900b00535783800c005a02b0153b51abc047da8e07ac40b405602a5f010007d03881ac0b803b8f01840b603e01d808003e016be02000fe07d0360170077c20db05d828013a094fd07c83d81c20d805c7e83e41d00e106c02e35895501a805400f80740360170026b106b81680a97e416c0ae01b00bb1b02d815c0360175d305600b2e982a00517ec15c02ec6e0ba01d65f06401234483300997e015802cbf00a80146db06d016b2e02e80758d016c036c680ae01768606401235883581a805602a6d907003680c005a,0x110c10cd10b5101b0f910f060e890e270dc30d5f0cfc0c9a0c430bec0b950b4c0af50ad00a870a550a3d0a250a0d099d092108fc088b084c083407eb07870762074a06e606a7062a05de05b905a1056f051804b4045d041403cb0382030f02dd029e025f023a021501f001cb01a60181015c0137011200ed00c800a3007e003f0000) else (0x2e8027803d74013801cba05a70115d22d4808ad4827804401eba45a704f008803df00f007203201700b0054829011174013809801080475881ce000e206e028013407803001680900190007e83e41ec0d805c4400c204d01800b40400110074001fa0f406682b413b0006102f01700a003c01000740340148f017807c02000f804fe81c40dc06802800c00520260045fa05602a00e2031008d8010006102f01700a0019e7e0fc07802040fe0618003081780a004d01680740333605b01d807c03b01c00dc04d7804001f40f206802c00e3b81d20e705802bc15808e0454400e2050014807c0320110074400e205001480800320110074700b802000e80680191802c00e004001900a001f5881e40b405900cfc03801b20c804c4b00d803c01800b405200cf907382f816e0b205480dbab1c0c2e008003e81c40dc05001800a62007102480c0040019008803bab1c0c1cc0e40330193811abc2c008003081780a004d0100067ab1c0c2f00e403f81e40e206a0320162000e206e036014007803001680900197c09602000fa06102680c005a0118003e81d00c205e02d8140076020be047010007d02d80ec04001dfa07103701a00c205e02680823803c00f8074028011005ce80fe06b01f00ec05a01abe01fc0fa07403881ac0791c02e00ec04001f00e80323807d026808003a014008dc00fa07103701a00a00308e01f409a02d01000740291802c00dc04001f00c8052f808003e81b00c205b01dc600c205501b807c033760a004f8274118085bc01fc0f2068030815e3005801b807c03a019eb06682ec1600ad04673f07f03f00fc07ce7e0fe07801f80e174813c09000f0042e9027813001e00c55507002600c0018ba409e04e007803974813809800e0062aa83f015c07c01755507f02b80fc02e,0x1482145d1438141313ee13bc137d130d12ce12b6123911ef118b114110c4107a100b0fbf0f680f1c0eb90e550dfe0d9b0d370cd30c890c320bf30bb70b600b0a0a8a0a2609da095a08da085d07ec077c071806b6065f060805b1055a050304ac045503fe03a7035d031402ca0280023701f801b9017a013b00fc00bd007e003f0000))) else (if page < 13 then (if page < 12 then (0x1cfc1fc0f803f01e2aa83e01e00780387e833413a099048f3f07c03c00f0070d505b02b806c02eaaa0f004e01c0039abc1c00730305c41a00a004882380d806801e00e006002d014df810007f03e81b80c805e02a00f806e0220094780bc037010007c03400e8003081780b8050010007403400cb603f81e40dc06102f00ec06e0269d02e807c03b01900b403400b9d02e80fe07d01f00ec06402afd06682b4152091bc04a010007903380dc0600298c018409202000c805800f0007903401840bc050010006402d74813c0980480184042010ba009e048018404374013c0980480087b585f01f80f803f8170077dc0d005f02c015e0a00488212aa82b815002e0145d004e02600c2021d005682a414009104755505702b005c02caaa0e0057018005d5f8aaa0128a04302135885f810007f03701900bc05401f00de000fa07a03881b80d806802e0142f008003c819c0b0027f705b02a014e0868003e41e80e106482a6c014007003001000640280110070023e81e80e206c03081780a002000ef5638184b01c80b805802a4110066032013407802d0150032f012407603700f8074033f40f2071030817809a02000ed8010006102f01600a001db802000e206e0360140053780ba05802b815a0a4046022a000c205e02d814007602000e8052fd17441580a8012dd204f027013001e00aeaf07001a80cc06403076a35781c80e206d03300b7f41f20bb05c02c8148094ba409e04e02600c2021d6216006e835813a08002f01600a17c04001f40e206502e00f2000e206e034014007003001480980490007f03c81d00dc06802f00f806fc0c1e0070ba4098048018404201d8003f41e80eb06e02f3e81e40e206102480e004001d8882000f207102480800320089d02e807c03c01d80c801a00bba009000855504f027003c01cba009800c555057026005c018,0x153514f614b7147b143c140013c1138f12f7125f12081198112810c4106010240fc00f690ef90ea00e610e220dc90d660d270ce80c9f0c600c210bfc0bda0b5a0aea0aa00a640a1a099e092f086e081907b70760070906a6063605f705ab055f050604b0046403f1039a031d02ad0288023c01f20190012c00c800a30064003f0000) else (0xba409e04e02400c20218003f41f20df06a02f0171bc0d405f02ec14009f0470213f41da0e6056f303341780ad0548247e41b40d405b8280132094f906d0364133740b6059ff83f41f20ee07203781a80cd05f8267ab1cb41ec0ee07503a01c80c605375039016e0a9053f570397c83841b40d9da06b0353a81cc0e4ed073ffd07303901760b00568292f81780bb055028013a08c04580eaf007f03c81c407a037014f903881840b605802800ec04001d00a58029c140091046021ee9046013c09c04c00e006e022010007801400800265e05d02d815c0330176582f01600ad052022ffc1f40ee06f03701a80ca05f02dc13574013c09801b805f5885e01f008003a01c40d406401bf6a35783c00e10006102f01540a0038010006402d7481380980480054021d00b005482981119a09f04e8247b583f81f808003c81d80dc06802f00f8071900a80538260112084ed4741357fe834019a0ca0568277a81c20de06a03401980cb064028013008aaa811e02f00ec06e02000f80380097e04001fc0fa06e03201780a8037011007c025d00dda6340b802ec100071037014009a03001755402f017007c03c00f807403200e0060013a01abc2fc07f03e81900c205401f00bf7014007c03b01780b404001d008803b0817809a03e01d807c03a0110075f023808003e81b009a02000e803358858010007d03081780a00490104001f40e206e03400e005a0290046802dc13a0990488238110084a003b0180074032011007002ef017007c03b00f807403200ea00300168074034019008803a000fa071037012405a02900cc001fe0fd07703901bc0d405f5001e00c003e01d00a0044017f40f207101680a40180088e01f40c202000e80680290007f83f41e80eb056f602ec1600af05682936c19a0a004e8264117fa0f9075838419a0bc8e017007601f00e80663006102480a403a0198e01f409a01d00c80463806102d80ec03a019,0x160415b8156114fe14cf14861430140113df136212ef12b3129b126c124a1228121011ba114a10f31077102e0f870f3b0ef20e750e360dc30d910d210cd50c990c6a0bdd0b940b6f0b260a9c0a29099108f7086a07ea076e06ff068e061b05ab054804e60484042203bf035b02f902a4024d020301ba0171012800de0094004a0000)) else (if page < 14 then (0xd6065d07e83e41c80b005682a7589748aaa09800c5d22aa83c012007000876b0be03f01f008003d0170079740aaa073d6217809603e010007903881900c205a02a00ec07003701800b75884701c005602a00ec03a0198c01e40c203700f80740337c0b605802bc15008e046822efc03b015e0a404880b0039d58e0617007202000e206e02800c005a0299b02d807c03801b808c02df20c90548280132094ec05d82c015a0910435b8280132094048821e6412208a044eb12e915541380980308086e80278138061010dd004f0270130021ba009e04c01840433a05d01b40d603e01e00ec06574023009e04e02600b0037b801e40e206e0360140061d041f00e003c0182aa026412208900300135885e010007903881a00c205a01b80a6fc02a0130090004c001f20f406482a41330007e83e81e80e6056dd02aa84e817407a01f00f00770007c83d01ce0b7054eaf2e815541c0060ed60fc07c02040e3a00b004e826412208e04276a3579748aaa09800c6b12e9155413801cba011804e026007002900b00471a02d813c07f01fde00f207603881840b0029cb80ba05b027807fac42c008003f81840ac05402801340337804001e40d006102a80e2e882b815806b01d80aeaa008fa083f81c007e0305d008e027813804d01d80800296004001840b8058028007ee8027813805b00dc001fa0f406d03301960bc0457c03801a80c805c02801320940444001f20f406b831c1710006102f013406001d008803b1c16c0a8053e582e81580abd6207903881a80d3ac4ba0555ed46af2e815565006801b80c0052011003da82aa82b813802e00e4780c203e00f806802c00ede06a02f814009f04e8238109dac1fc0f805b02000dc05e01f00e006e03200b76b07f03e016c06e03081780760370136b12e91554120010,0x14a4143e13ff13b3134d1328125a11f4119d113a10e110540ffd0fb40f6b0f220ef30e9a0e5b0e1c0ddd0d790d200cc90c8a0c3e0bbe0b7f0b350aeb0a850a3b09fc09bd0967091b08dc0876083707e007a1072106ca067e0666062705c1056a052b04c70457040d03aa037b034c030d02e802b6025f021301bc015900bf003f0000) else (0x11c030813407602d010007c03b1f05b019c07c03b01b80c0052024ed60fe07c02040c355023008003e81840bc05001f80a404001f00e8066e8027013008003e81e40c205e01f808003f8d816c0ae03f80fc077bc0be054827c13a09904702138019a0be05c02b813806000fcc006202e01600a0021dc0e405f02ec16e0b0057823aaa018409203701800b404001f00c8047811abc10007f03c81c40dc06102a014007c0370100076aa007402200d0036b10b002000fa071030812404001fd121600700330100079038808003f0007903081780a0038010006402c014ff06d82f81760b204e80eae008003c81c40d80490180046e915541c009c0300073b51748aaa09c00e4001fa0f406d82f0137f00cc06402000c205e02800e005a01d00c805b5899742c00cc06402000fe06102a0140040019d625d004c02000c205e02d014006e02000f8052c00cc06402000c205e02a014003a019e0617e04001fc0dc06402f00f8076037d6217809403e01c007101800a404c0198003f41f20e406a033416e0a904cc001f40c205e028008003a01a00a55408c00a404001f00c8050014004eac7030be01f40e206603080ec03bf40e8071030816009a03c01000472e02e816c08003f81e40dc05e00b5540880184092030016807c0230007903b01c40dc06102480c2f807d03c81c40c203c0168076000c205e028013403a01a008db01fc0fa07903600ec06e026f207103701840bc0490180083081700ae05001c007c032014fd07c83841bc0d005d82de300790248080032014008fd02f81780bb059022c075dc0bb05b82c015e08e0424d816c07902b80ec06e01fb801e40e206e03601840937e03f81e40dc06101b807e6c0b603f81e40760370136af078038010207f009df00fa079030816c0777c03e81e80f206100ec700c204d0168074033d00bb05c02b41520919601f40e202d01500a7f41f20e106c82eeec15e0ad0488217f81f40c203b00f8076380610268074034011aa811e02f00f8056027010007c01c004d6216007c02000fe06102f014009a020aa811e02f00ec06e02000f8044009740aa809e04c01400780380180074022004fd07c83841bc0d806802dfa09abc1e0070,0x191918b518441805175e16d11685162215bf15751512149213de139f132c12b9123c11e61182113610f710ad10160f7c0ee20e640de40d640cf30c830c100b9d0b2e0abb0a5509f2098e092b08c80866080407ae0757070106ab065405fd05a6054f050304b9046f042503dc03920356031a02d20288020801880115008800320000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x7f82fc16ffe0bf04fc041fe0e18083fc17ffe0bf05dc041fe0f9ff06f827efc16e09fbf057827e8413e091e1050827fa419208989042d882a4123720a9bf05d82befc1760b7bd05df48344193d20e5e2051026ed02680377419a08d8d042f68396c415a091bd056c001780b80580282f81780b80580282fc02c4058010bf002c01080432f83e41c20a0d6208003f81c40c2049014808003a019ed455505700bb58197413a099026012388160092037018008003e019008803bb583f81f0081038d5405f02dc1640a904200d803e01900b8012000fa07902680b404001d00a5540b881b00bc04d01b80c005a029010007c03200e00275638195502e20d0050024411c07103600ec07002d014f5638195502e207101e00ec06e03001680a6bf155026c0b601f00dc06402900f80280090007c83d01e00e407003581a80c805c02a0131cfc1fc0f804081f40e37401380900308087b01980bc05802b414809c0480212e80260120061010df010007d03c81c40d603bd6255408e04600f204d01d808003a01900a00135882000fa07902a00ec06e02000e80640290007e83d01c20cd056df010007d03a01c409a01ddc05e028013a091042dd007e83e41a809f0308084023b40c90548280132094d6265f2e90320150098044821010007d03881b805a0290050012e8155025811c08c02600d805701800b403a012008d54096047023003001680a404001f00e8064009ac41f006102d0167a016e0b005482901110007e83c01c80e106a83301780acba40980480124052009aa811f01800b405202000f8074032004,0x1233121111ef11cc11a9118711641142112010fe10dc10ba109810831061104c102a10080ff30fd10fbc0f9b0f7a0f580f430f2e0f0c0ef70eba0e7e0e4c0e1a0de80d680d360cea0c6e0c2f0ba20b3f0a8b09d7094a08bd082507d9079a072a06eb069405fa056d052304cc0483041d03d40306025f01c50186013d00cc00800000) else (0x508274123f008803f0817c03ffc0be01ff803c017fc0e206fe5052d28217b41a20cdeb066832ff417b7a09db10508246020bf058df82c41437e0bd058fc82e6020f9070f703781a00ca063023a48017400b640ab740ab94093aa0cdaa049aa04dd9064822744192089e406a0330190084d906aea825754193ea0d5dd0688337741ab9608fd1047f78346bc12208fd1066824788144023c40a2049e2061028d882bc1237e0b7057dc82dffc1c20dfc9058028013209104740017c0b00506902c8126c8124013c20a104cf083441230107e838784142091e105f02f01700b08002f81780b805840017c0bc05c028284132091b904cff83bc15f0107f83f7fc17e0af,0x80707e507c607a5078407650744072f071a06f806d606c106ac068a066706450623060e05eb05a2058e057d056905550541052c0518050404e204c00484046f045a04450430040e03f903e403cf03ba0398037603550334031302f102cf02ba0298024f021f01fe01dd01bb019901760154011800db009e007c0067004500220000)) else (if page < 18 then (0x1d58e060710378192e008003881b809a030016db80df201720890430213601700a004c8216f81760a90500247fc1d60cd05d82b7f419a0ad0550246f815a099048df02a413a0918002f81780b8048ff83e41c80d405f5d80ee4411e084ff06f8352f014009d04d02163807d030808003a0058003e41ca0d805c68028012208e042ff83bc1c9fe0fd0770378177b009d04c8222fc07f03e81c407601fb002000c205e0248080033ca0cde5064f7839015fe80bb05b829012918034812407002000c805334193fa0fa07c8373b015a0a90466f835013f0105701f80f80600177082f815a0a980038417c0bc05c027f8417c0b805782b6dc15e0aa054823b841760af054ce826412c088ce057023d7024811fac1b60cbb604b005e7024811f5812c017940abce0c7043ca8217941abea0e5e5042ef007f3832418fb40ba04dba04d006ec832418f7e0bd050ff030817f441970105c8286020bd050e902480268413a099,0xb0d0ace0a770a620a2609ea09ae09720936090708d8089b085f084a0828080607ca07800743070706e506a9067a063005d905c405af058d055104fa04e504b604870465041b03ec03a20366032a02fb02cc02ab028a026802470226020501f101cf01ba01a50190017b016701450124010300e100bf009e00890066004300220000) else (0x3401600910470217b81d60be05782b411db809d04c8232aa044010805001800b4040019008c001c20de06c035813b0007f03841aa0a004f7f83e41c80de06a02dc06dabc1fc0710378192e008003881b80ca030d106682b41530007c83d01e00d806402e01511002480c003e019008f5638b83a81cc071037c40092030014808003e011a0037018007c0320140088022000ff072037815e0a90475800fe07d030813404174014201c00c5d20508078038018ba00a100f0072e8028403c018aa805001d80c003a0190088026aa044009a0300100064023ac0cba04c0247a02f01700b204c8217b51abc0e206f0326af07001fc0be054aa80110078013811abc22208003701840a804d010003b811abccba16006a032010007d03081780a0020e046af03f817c0a9c08d5e06102f8153811abc2c00d404001f40c205e02801240410007e83841bc0d8066f403241520a4048df02e015e09d048d7e06c02e014009904a002f2410b9a085d806482741320918003e41d00d505c6a82b812002e0086ae042fc838417c0bc04feb106a81840bffe0fd05b82c2a412208a044d8010006102c012404001fd405f028013e09a04775638185c010007103201340600298003f41f40f406682f3301900ae05400b8051a80be04f8274109aa0bc050027413555022008402800c00400110044f823c1091e03080f803e016008fe83e41d00d8e106f83535881840be054e406a0330152091044df02c015e0aa0537e03801980c803e0183b584040f8078,0x1152111610cd109e102b0fe10f970f410f020eb80e890e250ddb0d8f0d380cd60c7f0c350c030bc40b920b600afa0aa10a6f0a2609e709a8097608f6085c081d07de0751070706cb068f06360621060c05d005930557053f050304d104a20473041c03d30360031602cd0291025501ef01cd018301540132010000b7007b00320000))) else (if page < 21 then (if page < 20 then (0x3fc1c20d806802832f02fc16e03a01b00bb5783f80c205f02a4901f00dc04001f00d006402997c0b4056cbe055d6065d2aa04400600290100047fc1f40f6072035017dc80d404e82681320960427282f01600ad0556482e01600ad054829a000ff05e02dc161a00b00500244119d80b005682a8149d58e066b032e85c010007103700c005bd00ad0548223e81e40c205e02680b404197c1980c8ac0540297fc1c20af048ea82ec14009f04ec001780b801f8086000a904e8247d01640ad0548253841aa09f8003841aa0a088013406002000e804401da009104702301110005802741339a09d04d0267e81d00e206102f017005a019ff07e82dc1410007f82f016e0a0cbe085cbe065d60085032c001780a905002472f8396000f907803541700a8cbe0d5d6065d03881475819740abac0cba065d6065d002eb032e82175819741abc40bc03e01b80a404001f00c8047b583b01b807c03c6b10b002000f206102a0124041fe0fd07a0370177fe0f907203841a80bee206802800dc05201f00c804401dd58e066b032e85c010007101800a75819741980c8d5c0d5d5c0e5cd05d027413209104566832c1780b00568293e41920a9052024758817c0a801f8002f815a0a9db0668274132091cbe04c0247602b41540a9,0xeaa0e6e0e220de30d810d5c0d440cde0c950c3f0c030bba0b7d0b410b050a850a560a0109dc09ba098b094f091208e208a60884085407fd07c107910762070006d10694067c0664063f060205ea05a0058805560531050c04e704c2049d042e03ef0389034d03040295022201f001d801c00177012e00f200c000900054002f0000) else (0xe0465d02d015b2418e0b805802b4153a00b005002741220860426b108f0150076037010007c01db009d04c825bfc1fa0f407602ef5c17c0b805b82c814d7e8ba20b101600a2000ff07203781a80c705f7163581977901980c805e02e01640a4042780380120070028dc00f2071037013406002d8003f81f40dc05e01d80dc0359a0cb0500264122084ee06a034017c0a004f8213341400910458223f81fa0f9064827c13355029006802c012402200a00265f0bf02000fe03e01ddf810007f038815c07c037f205e02480f806e01f00c8047b583e417c0b005001f3b01d40ba05702b415397c1a2091bf02000fe07102d80f80777e03f81e40e205e01f00dff41c20b80580283541780a004e82332f81c40a33a03580ec06e01f00ee5f0b002000fe061028008003397c2e007f03e81c40a0030ad054823c1097804001e40ca05801c6b12aa047810805401f00dc04001f00265f035019a3c07f01d807c03a011d906b03501900a1048de02680f807603000f80740237c0b805782b4141f40be05e02ec15409afd07c83ac1b9fa0f907083781b40cd8003fc1fa0e406a02fb2f801761035358974013c0840078013fc17c0b005782a8123fe0e405782a4122084ff07c83901bc0d405beb103881a80d2029d6065d072c001f20e506b82e3ab1c0c15c08503881bfdc1ae0a004c8252000fd0728370179fe0fd07c83b81bc0d7054ea02f814009f04c8212d81600ae0548217a016e0b00548244114084e406a02c01520a0048fe83e41ec0e8fd06d82ec13a099,0x11981166111d10c7106110320ff60fad0f6e0f170ef20e8f0e530dfc0d990d500cfa0cbe0c750c0f0bc30b6c0b0a0abe0a750a5009f909a20966092a090508bb085507fc07cd0783070306de0694064b05e905ad0564053504ec04a2048a0472042603dd0394034b030c02e702aa025e022201e5018f0146010a00b4006b003c0000)) else (if page < 22 then (0x1fe0e406602c015e09c0470234109780b8048820407ffe0e106e03501a00a0aa80170050026aa007c01e004e406a03401600a004c8247501a00a904f82475016e09f0488213501760b70500274133ac40fa07903081500920290107f835013e0990470213f41f20ef07203375819742000e104cc001fe0e406a02de000fd07283801a80cc05e0273fc1fa0de05ddd007f83f41dc0e406a007af01740b005702b410b97410a065e705782a4148088fd07c839c1b1e80e406a03301900bc05c02cbb81bc0b0057828013e084d405d828013e084fa05e02ec16e09a01d6d828013a0940465d02dc1600af056023810fba0d906a02f814009f048c001f20e506bdd205082400380180087203841a80d10427f839015e0ad0427202dc1600af0424001c20d4064828013b9741980c8032eb0066032000bac426c0b602d016407c03801b80ca7403e01e00ec06402a00d5f80530220058028d6207f02f81532e85f81ca0e004001fc0f206e01f7282e01600a904476b0bc04040f206802c00dfb584040fc07cb004e82441100869d048823410daa0bc05c0274132091dc0568274128091da0648274132091fe07e03681760b704d7203501a20910425d82dc160021d5e11e070015007c03b010007c03a00eff0708354123abc2e00f804001c40dc04d01800a72e83940ab0007c83d01ce0e0064031f901a80b00568280123ce0c6054825812208e043ff83f41dc0e4070827eb810a04c02400bae803fc1a809d042007bb01600ad0520232fc02c4058028,0x1171110110c5107c104a10180fc20f860f4a0f010e9b0e520e160dd70d9a0d360d070cae0c650c400c040bd50b720b1c0ae00a970a5b0a0509af097f093308f708bb087f0835080307d1075e070706c80696062305e7058e055c052004f104a8046c043003e703ab037c02fc02cd025a023501de0195013f00f600ba006e00320000) else (0x7502dc15e0a704565d06603200abf00cc0640260072029e406603201320910438212c015c07c038010007c0320140077602ec1600af056823be81760b704d5d006f02f017601e00e5d005d823803c01cba00d405d827c13a08eba00d405f021003c01cff07e838017609e04e76b06a02f817609c03f01f3f41ba09d04c8222bc10a03fc6c554057027801e004e006603200ca060ed66b032e84001f20ef03e01e3b583d01b80bb03f01f3b583b81a80bc05d82740fc07ced60ff07703901bc0d405f01f3f81c00cc06401f80c1ac01ca055fd07c83941c3fe0fd07283801a809cd5042d5507f033019007eff07e83c01c80af04263407602ec15a0a40177582b41520858003fc1f20e505bf282e01600a90537e83e41d40d8a701b80bc04a0248038013da8d60555072eaf0b003f81f00f004001c00c20500268083f01c00d406602f014009d04a02331b17441dc0bb01d00b8059ca0c805802a41300900424001c20d406482801330007c83941c00d406402635881f40c205d02b4001fa0f40730370179ac425806602680ec06002d0126603201740b604f01fc07ffc0e0066032013c05fc680bb057829011802ce406a02c014009d048d80280122085ba00de06a02f813e08e0420073501780ad04e8264122084b7050027c13208eba00b70470078031bc09f04d025811dfe0d404f827411c0848003e41c80e106a0280109c80af054827c1097401a80be0420078031fa0e40708350140084af054027c1220848003fc1c80d405df2037c1a809d04c8213b5837c1a80b803e01e3f81f20f407403981c20b6,0x123311f711c5117c112610b7106e103f0ff30fb40f680f1c0ed30e7a0e3e0e1c0dd00d940d2e0ce20c7c0c160bcd0ba80b790b300b1b0adc0a930a470a1809db099f0970091908e7085a07ea0791073b06f1069a065b061105ab0555050c04c00477044803e2038c0350031102d5028c023501f901ad0164012800eb00a200560000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x65d07f017c03fabc2fc0e004001fc0f2064030017807c037e505b82bc152091e505782a4132091e406a02bc1520a0048e802b41320910477703901760b00578238109ac0cba10007e83e41c20de05b82a75799742fc0e407002000fe07903201800a803e01deb032e85f82c00e004001fc0f203e01d808003b9742e00e004001c40c0030014c001c80e106a0274122084f605d82dc14c036cba0cc06400175819741980b00548244119abc2c00fe04001840b80500106c307f03c01c009e038017ff81e006f017f0835817609d048821adc15e0a9048c001c40dc04d01800b404801dd6217004001c40dc05001680a6c015a0a004e82475885c010007903881b809a030d6265e2e882fc15007f03e81c40dc06402f01500a197c2e008003e81c40c8030cba17004282000f207103700c357955023c11807f00ec07002000f8064014004e046af03081680b2019d6065d0580244118088cba5d008f02700bc03e010007c03200ecba5d000f807403601900be5d2e8016803e01900b8028009974ba009c00f806c032017eac7030b80390100071032014006002d014f282f01700b204e0262c00fd07c82000c205e02800839c1b00d006482a4111760b705682a4123e80b205682a4129aa0a90500264123ca0b005482641235e0a90500264123b80bc050027410bfe0fd07203841a80be8c00dc04001f00c801758858010006102c0140041c08cba16004001840a002000cd5408f02100c203e01d807c032004ad04880872e83e01aa080038818406002000ce5d070017c03fabc1c005f02a007f5784781c005401d80bc04001f00ee5d0b803e01aa08003881b80619742fc0fe07e03c01c808003801b807d780b7058028013fc80cb05d02c015e0ac05482139017c0af0548244109aa0ba04f0274123fe0bc05d828013e09dba016102800c005a02000e8046800dc06002900f8064028011bf00e8048822005a025,0x15db15a9151c14e014a4145b141f13c9135612af121511af1158111c10ea1091102b0fd20fa30f5a0f2b0ec80e620e260dc00d190cc00c5a0bc00b740b280aa80a4f09e90990090308ba0856080d07d107950759071d06e106a5065c061205b9055304e004be044b041903da036703010281024501e20199015d011400ae004c0000) else (0x2fc1740150098048018407c037018007c02397caa814e08802100dc05e018008002200e0024600b0038010006400b9742e00f807282000e2030ba016105d02100f406101f00f007602000f8064009ac4cba17e06a82000fe07d03700fb811ac0cba55404001e40e206e0308178060020008ff82ec14009f04ef6a32e955010007102800c005a020008eb032e955022003001680800235502200500180080022008aa811e02f00ec06e02000f80123c05701f00dc04001f008e5d2aa044010a0300100074023dc0e105802bc13e084e0465d2aa05fc0dc05e02800f804001f00765d2bf04780c203e01d80dc04001f008dd00478210038018ed46af0bf02000fe06402a00f8077ac42fc0e404001fc0c805401f00dfb51ac0cba0fe070020007c037010007c03a00ecba5540880330190030010007402200ecba0850260123580214098048cba0d50260122aa8394098048e50700180098048fd06a032413e09d04c8213811ac0cba55404001840a00300100064023550220050018008003a019008eb032e9550220030010006402200eba01d80dc03e01d00cc001c20be0578247f41c20de06a02f013b0007083341330007f83901a80bb057ff83f41c209f04ef5638185c01000710340140061c08d6065d0b003f81c0080010007c03bda8cba17007e03e01e008001876a32e98d8ba00fe057027813003e01800800237007e83e41e80e407082ec10007f03880c00239742e00f806a82000e206401870232e95502c20e006a01b80a805001f00bc04001f0077f83901a80d006482d813c0980488238113fa0f906adf02f01760b7055026b2e97402c00f807002781300800308140041da8d5e65d31b174023c0fe057027813005401f0080009da8d5e65d2e803e01c009e04c02000a003e010007f5819742c008003c81840bc04c0107f83e41dc0e4070827f811ac0cba160070020004001d008eb032e858010007903881840bc02000ef02357955023c05401f008003e01900700135783f81c00ae02f815005dca0b805b02c015c0a9eac70332e85c01980c804001f40e20640186b132e955023c0d406603200bc03e010007c03a00ed6265d0b0033019008003c81840bc054010007e000f90728380131ac42c00fd07c82000c20500106af0bf03901c008003f81f40c806002a00fb5885f810007f03e81900a803e,0x1aba1a2d1993194918f0184917d6172f16f31673160d15b4154e14f71491144813bb133b12fc12891216117c10fc10ca1098106610340ff80fa20f150eaf0e3c0df30db60d6d0d3d0cf30cb70c510bd10b6b0ad10a3909d3091f08950873082a079d06e9064205cf058605130493040603ad036402d702300196015900f300660000)) else (if page < 26 then (0x1ac4cbe5d006a027007c030010007c02397caa811e02f00f804001f00ceb132e974023c0fe04f027013008404001b807c037d6265d2e8035013808003f81e40d006402f00f804001f00c803b2f85f02f008003e81e40e203b00eeb132f85c010007903881b8061ac4ba011e08c027813809803c80dc041d58e0665d2aa03901aa080038814005a02000f80475895501f0071030817805a02000f804758997caa80e404001c406002d010004758974013009003f81c40c2030016f563969b6cbf45d108003fc1fa0f9077035013a07103700ec06002dd6265d2e8027813009004001c40c202d0106582b013808d0427f83f41f20ee06f035015209dd6265d0b0035410006102f0140040019d6265d0b00354100071030808003bac4cbe16006a02000c20540100077589974ba016006a0260100061028007758974023c0d404f02100bc05401f008003a004d620f0072035415809d04081875899741aa080038818405a029010006758974023c09e04c02100bc05701d808000997c2fc08003f80ec03fac4cba5d007c027813007103080c005bac4cba5f807e03b81c80d4054027812208e04201c40c20300168073ab1c0ccbe0e406c034015209103c81c40d2064cbe0ff07e83e41c80e106a027bab1c0ccba17007282000fa07103200c358974023c09e04c02100a803e0100074009974ba055402f01700b003e01c00b404001f00e806402800e0026b12aa047810807f02a00dc04001f0026b132f85c01c8080038819006002dd6265f0be04b010007d03c81c40d2030016ff83e41c209d048c400a0020008803800bfc0f406e02b812407c03700cc4009a02000e804401c00888012406002900e804401dd58e0617004001c40d806403080c32f9550220030010007c032011cbe55408800c0040019008eb12aa035010007f03e81900a803e010007c03a004d6255408e01840a003b01c00c003a019008803b58197410007d03c818404001d00ceb108f0150076037010007c023ac0cba07f03c818406e01f00ceaf32f95501c00d404001840bc05801f008003e01900765d08003e41aa0b703f6b12e8026010007d03c818404001dd6216007c02000fa061028008358997caa80f804202000f206102a014007c037010007c009ac4cbe16004001f40c205e028008358997c2f817808c03fc1c80d405f02000fa079030808003397c1fc0fc070020007c020cba5d0066032013809803e81e40c397c1fc0f807203801a808001f00835819742c00fc07002000c205e01000675819741fc0fc07002000c202d014808003a019cba16006a82000fe0790308083811974afc06e02f00f806002f014808003e011d6208003e81d00c205602a0140076020d6208003e81e40ec06102800e0040019cbe16007c02000fe07903081500a0020,0x1fb91f391ed31e2c1d5e1ceb1c851c051b5e1ade1a5e19eb19101883184717e4176416f1167e15fe156414fe147e13f113a51325124a11b0114a10ca103d0f6f0eef0e7c0def0db30d690d070cb00c590be60b800b270a8009e60973090d08a707f307a7073406ce060d059a04d90480040d039a031a0280021a0180010000800000) else (0x4001fa0eb05802b415209c0480213fc1c20b004feb032e974023c07f02f00dc04001f00e8046aa01fc0dc05e02800c005e01f00e8044009fe0bc05c02c0141fa0f905f02e0161ac0cba55408800c004001d008803bfc1fa0b805802831a02e014003601700b3501760b605802b815a0a904c8218109974aa80fe07e03c01c808003801b80a003e010007c01ddac2fc0fe07e03e010808003700bc03ffe0e105e02e013f8d8ba20b705000b8059ac0cba0b004c8246e884041c80b104200b8058028bf00d4057027c1320910160043fc1f20e406a03341600ad0548213fc15a099048ff83e41c20d405802b815a0a90427082b4132091bf00e10160060021fa0e106f0264123fe0e407003501a00bb05b82a41380990470213b519741c008003881900a003001680800330007e83e41e80e407003781b60d006682bc1099742e00f804001c40dc064028012406002de2061028013405a02901000740233087e60ee07403781a00ca03401780a19741c0080038813405a0290100074033abc13207103081780a004d01680a404001dd5e0f804001c409a02d01480772e83801a00a0048823810007d038818009a03801680a74014009104701e40e206e02680f006002d014c001c40dc04901800b4052019d0050024411c08003c81c40d803c01800b40530007f03f41e80cd05d02c015a091e0465d2aa03901a80be05d82dc15a09e04e02100a803a01b007c03201700270232e955022206e02f014007c02000f804401d0007103701840bc05002480c005202000cfc83c01bc0c905702b415209d0470210063dac1fe0fd07c83901bc0d406482b72f85f029c11c08c01f40e206e030817809a02000e806401df20ee072037819a0bc05802b415208e0426b10be047010007f03e81c40da06102a00ec04001ddc05e027c13a0858003f41e80ee07203781a80c806302b412208e0426b132f97401c80d405782b413c09c04202000c205e02a008000955022007103080a404001d008eb132e974023c11c06a02780fe05e01d808003bfe0fd07c83901a80a904ef56381997c2e008003881900a0030014eb132f81e40e20640308150060020d625d00a6047023009c04c01e40e206102f0134062020eac7030b8039010007d03c81c40a0030eac7030b802000fa07102800c005397c1f00f007703901bc0d005e02dc1600ad054826012008e04277039c1bc0d006482f01600ad0548238109c209f048821758974022009c04c0140060011d6265f07e03e01e003701800675895501c80d405f02f01760b7056827813808402a00d803e01900b8013f41c80d406802dc1600ad054824411dc80e106a02c013a091,0x1e331dc21d931d061c791c3d1c011b8e1b521b061a8919d51955191918cd188e182817c21752172316b3168416451609157214e5144d13c0135112d1125111c4115e10aa10130fb00f190ea80db30d190c8f0c050b920ad10a4709a0096408bf07f1078b06f1069b061b05a804f404740401033302a9027a021401ae00c600490000))) else (if page < 29 then (if page < 28 then (0x74107203801a80d005d02c015e09e042018007f0007f83f01f00e405802bc11c084d5e55408f03800c005e02a00f804001f00e80380095501c20600180063901a80b004e824411c084bf00ac04801c4063fa0f9072035016e0a904e8212000f907a035c1920a9fd07c83901a80bb056827410997caa81710370178060020008803bfc1f20e406a02be000e4070835013a084aa80f004c8180060018fd07c835013a099ed217007e03e0100071037014006002d014fc83b81c80d404e8264122084ed60fd07c83b81c80de06a033417e0990477e03e41c80e006a02b415009d04c8243f01c00d405002741280858003f41f20e406a02ec15a0990426a82b013a099ed60ff072035017c07cbf00e505e02e0058028ed60fc07c034014009104701c406002d014eb032e83f01f00d4057028013208003f81f40f207103701b00780300170043f81f20e104cca00ce04901800a404c011ed617007f03e00e206e02800c00538d017c0bc04c80b802197017c0af04c82100fe07d03880b805a01d0087f83f41e00e00578273b598d01fe0fc057826410807101700b4021dac1fc0fd07c83b81c80d4066826411d9741fc0f807001c40c003e01800b7b59ac0cba0fe07e83e417e0ae0548267f41f60f905d8266000fe07e83e41dc0e406a034019a0bf05d02d815c0990424001fc0fd07c83b81c80d4068033417409904765d0b8038010207903881b80c003701800b40539742e00e005d01f40e206e03000f807603201800b4053dac1fe0e406a034017c0a004882380e203c01800b4053fc0fa071037014007802d0148032fc0350140099014004358997c1c20de068028010007f03e81e40e20300168076fc02c4050010ed60fc07c02000fe07103700fc07803001680a75883f01f007a0388140078030016f082ec1700b0057fe838415e099d6217007f03e00e205001800b758197413c0990170078021ac4cba0fe07e03e010007102f00f806002dff07082dc13fc0c1f80f804f02000f4071037014005a01e008fc838417609fcbe0e105002040e3fe0e407083501380910477f83901c20d405dff83901c20d405bf203841a80bb05b829014009c04c6a02ec13e0990477202bc15a03fc6c5f907082f01600360176b132f95501a803e018007c03a011,0x19ef195518e4183d17fe17a81769170616bc165915e615aa1560151414d8144b13e8135b12de1288121711e8119c115010c30fce0f9f0f480ed50e890def0da60d190c990c260ba60b6a0aab0a13097908c5081107a2075606a2067005d60563052704f80492043903ac037d02e302b40275021f01e301a7013700fb00cc00730000) else (0x7703901c20d4058026012208e0424001fa0f907203841a80ad04702135819741fe0af0488213fc1fa0f007002bc133fa0f90580283811b64cbc63507e82f81760b201d007c03a01b8003f41f20ee07203801a809d0470213e01c009f04c82175802140ab0007e83e41c80d4064823bfc1c80d4068027c123dc0d4068033414009d04c8244109f20c904e8264123f20d406802dc1620a004e8264122084ed66b032e83fc17c06102f00b40520209600c005a02a01200740237c0a804f8264120084fe07d03701840a003b01b808003b7481c80af04f0244108061010ff03e01e00e005f02c0132091e405b02c013c0990488238109d00e046b032e81fc0f206102f00f8040011ed60e507001f00f1fe0f90780354151c80de06a02f815e0910425d005f02bc13c0910308087fc1f20e506a02f8160091bf00e406a0280050010aa8101078038415c0840307f03f01f00f007082b81580a004f821010007101700640217e41f80f807802d815c03001700675883f81f80f8078038415c0ac050027810808003c81c406202e01100640217e01fc0fc07c03c01c20ae056028013c08404001fc0f207101800b8032010fe07e03e01e00e105702b014009e04202000e203001700b0032010fe07e03c01c20d405702a41400910475f010007d03c81c40b802dd0050024411c07d03c81c406002d014fd03c81c40dc0490180066aa04041e00ae05682100c1e00e006882c015a0a90486a02f81760b705802b4152084eac70307703781600ad054826012008403c81c40d2064e005702b413e0600170043f41c00ae05682a412208404001fc0f2071037018006002e00fd5407002b815008404001e40e206002f00c005c02c00f803a020e006682c015c0a904882100c001fb802b4152098048021010007103701400611c02d813404001d005ff82b41520a0d5e0e003c81800b405401f00e004001f00c805001dd00de068032416c0b005702b4152084bf00e105682801080280085d02aa03781a80be050027c10805001c00c0022008cba0fe07801bff01e00de068032416e0b005682a4109f00f006f03501a00c805802b41520980480213f81e00e106a02b815a0a004c02441095500c0018b004c824410bca0ba05802b815bc80d406802c013209104255403000c00317401c00d4066025011808800e0063901a80d0058026412208e,0x1adf1a6f19fe19b21969193a18a0182217e617c1176a172116b1167515f81578152114d81469140313a0133d12b01271123511df1186113010e4108b0fcd0f5a0e650d700c980c1b0bc40b470af20a990a4309e0092c08d6080b074a06cc064105f705c8052104a4044b03a4037202f5025e01e101bc018d015100fb00c900560000)) else (if page < 30 then (0xd6255407c83901c00d405702a013209004202000e206e02f00c005c020008eb10b003e415c09004001840bc0500170080021ac4cbe0fe07c035010007103700f8061ac4cbe0790388184060020f0057824005dc20ba04f027410bac0cba08003e81e40e206102f00c0052020008803b5899741ca0e004001fc0e205001800a4040019d6265f2e883901580a804001fc0e206102800c0040019eac70332e85c01ca0e004001c40dc05001800a7b583f81f007102f014007c03701800a6e803f01c008500f00737683f81f00e004081c75899741fc0f804282000e203e01865d04282000fe07103080c005202000cdfa2e885c01f80f807802b010007101800a6000f90780354151ac0cba07103080b405201d00ceb10b002000fe07d0308140040019ed60f9072035019208e03e6b107f03e01a807103201500a003e01800a75895501fe0ee05f0214100071030814007c02000f806401dac4cba0cc06402000fe06e030814007c02000f806401df00f005782a410b97410a071028eb10b082000fe06e02a00f804001f00c803b58997410a08003f81f40dc06102f014007c020d6265d2aa021410006102800f804001f00ef102c00a403e01900b004401dd58e0665d2aa039410007d03880b4040019008f5638182000fa07103700a403e019008803bab1c0c2e008003e81c40dc05001480475885801fe0e504001f40c205000f804758955010007903880b4040019008f56381997c1fe0e405f02000fa0790388184060029fa079038816005a029d6065d07e03e01c0081038ff83e41e00e405782a3581974aa80ff07e03c01c80be04001c40c205e01800a404001100776b07f03941c2081038d5408f0178076030016809004001f00e8064009ac4cba17007283841000710187903880dc05201f00c80472e02e816c09c00f8067e41c20bc058028358997caa808404001fc0dc05e01b808003ffc0e002f807f8818407c03b016808003e01d008e34057823806c0289d04c82000c205e02800f806002000f804758955010808003f81b80c805e02a00f806e02000f8013589748aa80e006a027813809004001780a805001f007c02000e00265f04001fc0c205001f00ec040019eac70335783901c00b604001fc0c805701f00dc064019d5e5d008f03800c005e02a00f807602000f806401c004e0465d2aa038010005401f008003e01900273f07f03b81c80e006a027411c08404081c40c3ac42c00fc07002000a001f00eeb10b003e01c008003081780a001d008eb12aa038010006102800f807602000f80775885801c008003081780a002000ef801c005d978bf20ba05b007c03a019c680f407603841980bb05802bc14809c04a023410802e,0x1eb81dc31d291ca91c501c211be51b3e1aa419f0195618d6188a183e17cb174b16be1681161b15a8154f14c21401134d131112df125211b8112b10c9102f0fa20f220ea20e2f0d880d400ce70c9e0bc30b770add0a770a2209d6099a090d08de086f083007a606f2061705a404f0043c03af031502af022f01a2012f010d00b40000) else (0xaa817105702140e206001800b804001100757024010a07101880bbe015c08504001fc0e206e03080c005c020fe07802401080800176b12aa84602200fd072038415c08403c80c005c020008e8832e83f41f208003881b80c205e02800c0052020aa80cc06402b810808003c81c40dc06102f00c005c020008eb008003f81e00e407082a413009004200c405dac4cbe5fa2e885c01c80a904c024010808003881b80a0030eac70332f85c010007102800a402397cba055408f03f41f20b002f0080033ac42c00f904001fc0c205001000675819741f80f907803781a00b005702b4152098048021357974023c0e004f01fc0c005e02a00f804402000f806402200e0027033581974aa80e004001e40e203001000640239741c0080038818005202000c804401d55023c08403f818407601f00c80132f85c010007903881b80d606102f00a4040019aa811e03f80dc04001f00e804400997c2f817008e02000fe07d03881b80c2031016808003b7e0aa816105482000fa0710370140060020008eb12fc85f81c80bf05702000fe02e,0xc700be30b9a0b100ac70a13096c08ab0811075006dd065d05ea0536045b03c1034102ce023401c1010d00730000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1942 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5677 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000040000000002000020001000000000001400100024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5678 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5678 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5678 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5678 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5678 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5678 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5678 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5678 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5678 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5678 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5678 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5678 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5678 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5678 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5678 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5678 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5678 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5678 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5678 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5678 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5678 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5678 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5678 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5678 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5678 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<5678 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<5678 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<5678 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<5678 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<5678 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 22, refAt (1920+i.val)<5678 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1942) : refAt i<5678 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5678, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1942) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5678, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1942
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d0122c2544048b03f50122c0e0c048b01b50122c0a34048b0b2b0122c1b0c0489025b81818096e10d6025b82438096e064e025b84d48096e0a02025b84a48096e0666025b81978096e0652025b81b28096e063e025b84d28096e142e025b80f98096e1bca025b83648096e0afa025b84ca8096e1ae6025b85748096e0e92025b848d8096e006a025b824f8096e1b72025b81ae8096e18d2025b85868096e1b6e025b84378096e107603de80b6c3a1402db0ef700b6c121c02db032700b6c0cb402db033100b6c0dd402db015300b6c3b9c02db09ad00b6c304402db022500b6c096402db011b00b6c098402db030300b6c21ac02db033b00b6c12d402db033500b6c26a402db033300b6c0cbc02db032900b6c0d9402db031f00b6c161c02db050100b6c252402db085f00b6c26bc02db09a500b6c285c02db01cd00b6c123c02db09f300b6c00cc02db002100b6c00d402db025b00b6c0f6c02db01ff00b6c0fac02db03dd00b6c159c02db0def00b6c211402db035d00b6c39b402db03ef00b6c244402db057f00b6c1c1c02db04e700b6c004c02db024500b6c05b406b103eb83e480fae101a03eb84ac80fae034e0c1281edc000407b7029101edc269407b70a1701edc0ccc07b7032d01edc0cc407b7019301edc09e407b7060501edc16e407b7095101edc0d0407b70bc701edc1c3407b70e6d01edc24440d41025b877b8096e0666025b81978096e0652025b81b28096e063e025b82c38096e090e025b81938096e02a6025b81968096e0662025b84d68096e1822025b87428096e06ea025b87738096e044a025b82808096e091e025b84f98096e0066025b812c8096e0236025b81308096e10d6025b812d80f6e067603db842f80f6e134a03db850b80f6e039a03db80f980f6e1bca03db82be80f6e07b603eb86ec80fae06ba03eb80b280fae108a03eb81a480fae14ba03eb804d80fae001603eb8293815fa02cb030300b2c217c02cb08c500b2c0fac02cb04cd00b2c05940ce503db818f80f6e0b0e03db824780f6e13e603db802e80f6e00a203db801a80f6e135203db84a480f6e135e03db819680f6e066203db824880f6e07ba03db813d80f6e1a9203db800480f6e053a03db83e480f6e101a03db820c80f6e1cc203db84a880f6e12ae03db80d380f6e0b4203db83858372a044b01c50112c3bdc044b03330112c0cbc044b03290112c0d94044b031f0112c161c044b04870112c0c9c044b0e850112c26bc044b09a50112c26b4044b09a90112c285c044b01cd0112c0cb4044b03310112c0dd4044b01170112c044c044b071f0112c1b04044b035b0112c089407b70e0501edc095c07b7094901edc12d407b70c4301edc2d7407b7003301edc008407b7003501edc017407b703db028cc11dc0a3302ad028cc07f40a330df3028cc39cc0a330241028cc24440a330213028cc021c1e21047780cd811de066604778197811de0652047781b2811de090e04778193811de142e0477811b811de150206fe8156c1b04055b0e050156c09e4055b018f0156c0dd4055b035b0156c12d4055b00090156c0a74055b061b0156c0fd4055b01b50156c0ab408ef09a1023bc12e408ef01bf03c640f6e1dee03db824380f6e064e03db84d480f6e066603db819780f6e065203db81b280f6e063e03db82c380f6e065a03db819880f6e0d8203db84a480f6e1c0a03db862180f6e006a03db801080f6e031e03db811280f6e10be03db874280f6e135e03db84d280f6e135a03db850b80f6e046603db836580f6e07b6047780fe811de1ce604778488811de042604778788811de0106047780d3811de048e047786ba811de1bde03dc81edc1b0407b70e0501edc0a4407b7030301edc063c07b7085f01edc064c07b7027901edc1adc07b705b901edc06c407b702a701edc2cfc07b7096b01edc12e407b70a2b01edc231407b701b301e24054e1dee015382438054e064e0153870a8054e1d0a015387928054e137a015384998054e126a015385a68054e113e015383f38054e0fa2015384d38054e15b6015381948054e16fa015381c68054e09b2015381b28054e096a0153818f8054e0676015383488054e0b0e015385588054e1e52015380a980f6e032e03db81eb80f6e036e03db848580f6e1bf203db80c780f6e0bae03db82b880f6e0a3203db843480f6e187a03db823b80f6e175203db81ae80f6e067203db80c880f6e036a03db860680f6e14ca03db807f80f6e093e03db82ea80f6e0fe2092881ebc133c07af004701ebc01141c05015387948054e02fa015384de8054e0652015381b28054e063e015382c38054e090e015381938054e134e015383488054e1292015381c68054e096a0153819d8054e09b2015387678054e15b60153844c8054e0fce0153844f8054e10e2015385a68054e126a015384998054e1e56015383358054e036e015386fc8054e1b9a0153848e8054e1232015380a980f5e067203d7860680f5e019a03d784a980f5e0a7e0a8680a9c217402a7090b00a9c217c02a7086b00a9c30f402a7030300a9c342402a702db00a9c033402a7040100a9c30b402a701bb00a9c19c402a703db00a9c054c07ad091d80be82476090e091d819382476134e091d84de824760652091d81b282476063e091d8348824761292091d826c82476071a091d87678247615b6091d82a782476019a091d820082476123a0a09805d82a1a0cd70f290335c121c0cd703270335c269c0cd709350335c24cc0cd70b7d0335c2ac40cd709bd0335c0ca40cd703650335c0c7c0cd705870335c1a440cd70ecf0335c22640cd707d10335c1f9c0cd7089f0335c2d340cd704cf0335c31940cd70e030335c063c0cd70ee30335c33ac0cd709190335c12440cd70a810335c2acc0cd70a090335c2d140cd50c6584d383196099e0c65863283cb601420e868795c05f41e5704870795c0c9c1e5709a70795c26f41e5703290795c0d941e57031f0795c1a441e5709490795c0e341e5704b50795c0cf41e570f270795c3cac1795) (ReplayFast.packedGroup 3 0x16d84d6805b61822016d8199805b6065e016d8194805b606ca016d818f805b60b0e016d84d2805b61352016d850b805b6039a016d8260805b6044a016d8280805b604b2016d84a4805b60236016d8130805b610d6016d8181805b60cfa016d80b68085e04b6021786218085e0066021780108085e006a0217819a8085e048a021780ff8085e1be60217824f8085e06b20217810b80e0e16e20383848880e0e0ce20383874780e0e1cda0383857482b5206b3030301acc140406b3048701acc0c9c06b3070701acc1dac06b3024b01acc0d0406b3047f01acc37c40cc9033580cd80cd6142e0335824880cd6150206fe8122c09e4048b03030122c21ac048b04870122c0c9c048b07190122c0024048b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16d81b2805b6063e016d82c3805b602a6016d8243805b6064e016d8196805b60662016d81ba805b61d0a016d8773805b602da022580348089600d60225824780896066a0225810b8089604b20225808d80982042f0117010bc044c04ad016d8742805b61dee016d8243805b6064e016d8196805b60662016d81ba805b602a6016d8773805b610be) (ReplayFast.packedGroup 0 0x16d877b805b60666016d8197805b60652))))
def a0 : List (Nat × Nat) := [(169,0xfe078024010002e), (178,0x10007e83e41e00e406682b4150099), (182,0x35803f81e00e0048021005c020), (267,0x3f01c00ae04081fc0e202e), (342,0xd5e5d009604702300e003e01e00c005402800c005a02000e804802200e), (410,0x1ac0cba5f807e83e415202c), (491,0xd625d007003501980940460220042011), (493,0x1c08d6065d2e8047023010007e83e410806102800c005202000e806402200e), (571,0x6b007e83e41c00ae054818005c02c), (1586,0x1974aa80e004282000bc050018008003a011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe850028c20b400a30ac30028c217c00a3086b0028c19f400a303030028c3bdc00a304870028c0c9c00a30c450028c00cc00a300210028c00d400a30d1d0028c2f0c00a301a70028c35d400a3005100a4c066c029305bb00a4c2a040293084500a4c0a740293061b00a4c24f40293061500a4c2ef4029301b100a4c132c07c90051842f8014610d600518612801460cfa00518181801461dee005181228014607ba0051824b801460e26005181f982cfa00030c250000c2c44000307eb0000c37a400030ac30000c217c0003086b0000c19f4000303030000c1264000303650000c0ca40003032f0000c27d400030ab10000c01440003000100a4c07ec0293020300a4c0d84029305d100a4c09e40293014900afc360402bf0cfd00afc157c02bf003900afc1e6402bf084500afc124c02bf015f00dec1a94037b0b3f00dec0fcc092d014981b280526010e01498041805260942014983978125a0003082d0000c01ac0001005181b2801460652005184fa8014610be0051843580146184a0051833e801460606005182dd80146108a0051824a80146145200518304801461236005180d98014608f60051833180146038e0051825980146092e005183618014609420051803f832da000303650000c217c0003086b0000c30940003067d0000c135c000304d50000c1264000303210000c0a44000300010028c0144029305c700a4c1ae40293031d00a4c09e40293057500a4c258c0293087d00a4c05240941005181b2801460652005184fa801461562005185128014610be0051843580146184a0051833e801460ade0051826a80146195a0051801a8014600a201bd80fb806f6198201bd867e806f6094201bd8041806f60e5e04968028c0d9400a303290028c32b400a3005100dec00cc037b0a2500dec2524037b000100dec0a44037b09bb00dec0cbc037b085f00dec21ac037b0c2500dec19f4037b027900dec1344037b05b900dec06c4037b02a700dec129c037b093d00dec2cfc037b070300dec27dc037b01bb00dec124c037b01bd0112c1284044b0e210112c0e5c0791016d82c08383202bb0c2500aec2c4402bb07eb00aec37a402bb0ac300aec217c02bb086b00aec19f402bb030300aec373402bb048700aec0c9c02bb049900aec0c8402bb01cf00aec161c02bb068100aec074402bb064500aec075402bb031f00aec2ffc02bb036500aec0ca402bb015d00b6c076402db05bb00b6c211402db049500b6c28a402db060900b6c11ec02db066300b6c125c02db06c300b6c16cc0941015d81b2805760652015d85128057615ee015d84fa8057610be015d81c680576096a015d819d805760522015d80a4805760942015d8660805760022015d801c80576006e015d823c805760856015d83a2805760362015d84c1805761c42015d82548057615ae015d82518110a0293032900a4c27d402930c2500a4c1cbc0293070300a4c125c029301b100a4c05740293008300a4c2ddc090500c180a980306039a00c1877b80306090e00c18193803061d0a00c1819980306142e00c1819780306065200c181b280306063e00c182c38030602da00c1857380306018201498035805261e3a048e8060c3bdc018303330060c0cbc018303290060c0d940183031f0060c121c018303270060c054c018301cd0060c05b401830ae70060c160c018309a50060c285c01830de90060c15f4018302790060c2b0c018305870060c3a14018309af0060c26a401830e150060c0894018305010060c3114018300330060c0084018300cd0060c030402930b1100a4c1fac0293057f00a4c096c0293026100a4c148c0293060300a4c0a840293095100a4c18540293081b00a4c116c070900c1824380306064e00c184d780306066600c1819780306065200c181b280306063e00c180e68030615ce00c182c180306134a00c1850b803061bd200c182be803060a0200c1862280306019a00c1801080306006600c1819680306066200c1819d803060c7600c1813c8030614da00c181ba80306098200c183d38030604be00c18130803060e5a00c183698030610d600c185858030612a200c18060805260faa014983f58052614ce01498352805261126014981a280526185e01498248805260496014982a68052602ea014980a480bfe034e02ff80c8828b2044b0ef70112c0ccc044b032f0112c0ca4044b03650112c0c7c044b04870112c0c9c044b01530112c0734044b016d0112c2b9c044b05830112c2694044b0a170112c37a4044b057d0112c09e4044b0ac30112c161c044b0e850112c26bc044b09ad0112c26a4044b01130112c089405ff085f017fc2c4405ff07eb017fc15fc05ff087d017fc2ffc05ff025b017fc0ce405ff0503017fc12d405ff0c2f017fc311405ff01a7017fc021c05ff0083017fc00d405ff049f017fc0d7405ff07dd017fc0b2c05ff080f017fc0d6405ff0543017fc1ed405ff0663017fc103405ff0191017fc2dcc05ff02ff061140d66063e035982c380d660afe0359843e80d660b06035982be80d6604f20359824780d660d96035981ee80d6605220359869a8134204b70333012dc0cbc04b70329012dc0d9404b7031f012dc121c04b70327012dc2b9c04b70583012dc269404b7090b012dc161c04b70303012dc091404b705bb012dc2fc404b70341012dc127c04b7000304b14091606ca0245818f809160b0e0245843e809160b0602458247809160d9602458148809161706024582dc80916093e024580d881c0a044b01150112c044c044b03330112c0cbc044b03290112c0d94044b031f0112c0734044b04870112c0c9c044b09a50112c285c044b0de90112c15f4044b0ae70112c160c044b032d0112c0cc4044b09ad0112c0d2c044b09af0112c26a4044b07b70112c0974044b04b50112c1ef4044b0b0b0112c250c044b09490112c3114044b07eb0112c00d4044b02150112c30bc044b0d7b0112c28d4044b01a70112c127c044b02490112c0b2c044b0e750112c186c044b040d0112c34d40921) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5870028c121c00a303270028c269400a30a170028c073400a3032d0028c0cc400a303750028c045c00a301130028c085c00a306c10028c0d6c00a30e0d0028c12d400a3018f0028c2d7400a305d70028c15c400a3091107394000602a6000180e6800061dee0001824380006064e0001870a800061d0a0001806080006071a0001825a800060676000183db80006022e0001808980006099e0001819c800061d62000186e680006184a00018588800060fd6000180ae8000602da0001800080146063e005182bf8014617fe005180288052600d6014986fa80526091e0149851e839f200a30c250028c2c4400a307eb0028c0c7c00a3057f0028c21f400a30de90028c15f400a302790028c1a4400a3) (ReplayFast.packedGroup 2 0x146066600518197801460652005181b280146063e005182c380146090e0051819380146134a00518196801460662005181ba801461dce005180288030604b200c1808d803060bb200c183c98098200a301c50028c0ccc00a3032f0028c0ca400a303650028c0c7c00a3))))
def a1 : List (Nat × Nat) := [(0,0x1fc0f0048021005c020), (40,0xd600fe07002b812008404081c405c021), (182,0xae04c018005c018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb8057807ee037a01fb81ae807ee004a01fb8277807ee00fa01fb839b807ee048601fb84a8807ee089a01fb8048807ee016e01fb82e2807ee03060a5a80dec121c037b032700dec269c037b033300dec0cbc037b032900dec0d94037b031f00dec2694037b018f00dec2c34037b09a900dec38bc037b049f00dec35b4037b05ed00dec05fc037b002301c24054e00020153809a8054e0ff2015387428054e1dee015380a48054e0666015381978054e0652015381b28054e063e015382c38054e090e015381938054e134a015384718054e135e015384d38054e02a601bd8112806f60b0601bd80de807ee067a01fb804a807ee052a01fb815a807ee194e01fb85b5807ee173201fb80fd8085e042e0245827a80916091e02458248809161502024580dd809161c6202458708809161c260e1a8112c3a14044b0ef70112c0ccc044b032f0112c0ca4044b03650112c0c7c044b05870112c0004044b01490112c054c044b01350112c1fe4044b04870112c0c9c044b09af0112c2694044b09a70112c063c044b08070112c2c34044b0b990112c04ec044b057d0112c2574044b08690112c35dc044b01fb0112c2a04044b02170112c0cf4044b07bd06374085e018a021784ef8085e12a20217860d8085e01ba075c80fdc3bdc03f7033300fdc0cbc03f7032900fdc0d9403f7031f00fdc161c03f7087d00fdc121c03f7032700fdc2e6403f70e8500fdc000403f7014900fdc054c03f7013500fdc1fe403f70a1700fdc3acc03f70ef300fdc0cf40f79013b843e804ee063e013b850b804ee013a013b834c804ee060a013b84a8804ee0142013b85c2804ee0352013b81fe804ee12ca013b8248804ee0302013b8247804ee1502013b8164815ca026b0ef7009ac121c026b0327009ac285c026b09a5009ac3a14026b0001009ac0524026b0433009ac0ccc026b032f009ac0ca4026b0365009ac0c7c026b0587009ac238c026b08d9009ac26a4026b09a7009ac0cb4026b0331009ac0dd4026b0b07009ac2b94026b0671009ac04d4027706c1009dc0d6c02770255009dc383402770949009dc3c3c0277018f009dc3c34027701a1009dc37d40277048f009dc1f2c027702c9009dc28f4027707e3009dc38c402770bb1009dc387c02770e11009dc10d402770a7d009dc04ec03f7085b00fdc19440b550135877b804d6090e01358193804d6142e013584d2804d6000201358583804d615ca01358338804d6066601358197804d606520135824f804d606ba01358742804d6029201358219804d606ca0135818f804d60b0e013584d7804d603f6013580d0804d600d6013586fa804d6091e01358164804d617620135870f804d6130e013580d3804d60ffa013582bf804d617320135809a8085e1842021783268085e014e090e809ac21f4026b07e3009ac285c026b018f009ac04d4042f095d010bc15cc042f0629010bc06a412a101fb8199807ee065e01fb8194807ee090e01fb8193807ee142e01fb84d2807ee15ca01fb824f807ee160e01fb81ae807ee06ca01fb818f807ee135e01fb84d3807ee02a601fb814d807ee02ba01fb82c1807ee037a01fb819e807ee012a01fb815a807ee194e01fb83a0807ee0afa01fb84a8807ee150a01fb8001807ee0b16096880dec121c037b032700dec12d4037b07bd062340576134a015d84d38057602ba01bd82bf8057e12220aea80aec01f40181015382438054e064e015384d58054e135a015381968054e06620153819c8054e0a060153812e8054e096a015384a68054e12820c7280a4c0ccc0293032f00a4c0ca40293036500a4c0c7c0293058700a4c121c0293032700a4c2694029308e300a4c285c029308d900a4c26a40293032d00a4c0cc40293037500a4c200c029308d700a4c2b7c0293061700a4c2b940293035d00a4c2e64029301a700a4c127c0293065300a4c052402a706c100a9c0d6c02a7025500a9c383402a70c6900a9c3c3c02a7029500a9c3aac02a70a5500a9c004402a7007300a9c068402a70df500a9c123c02a7024f00a9c01c402a707e300a9c066413d5014984d28052611c60149850b8052611b201498401805260c2e014980d380526063e0149856f80526032a014982c380526135e014980a48054e1842015383268054e014e090e80a4c2694029308e300a4c285c029308d900a4c200c0293061700a4c069c0293031f00a4c161c02930adf00a4c21f402930b9900a4c235c029309af00a4c269c0293032d00a4c063c0293080700a4c0304029301a100a4c01ac02930df500a4c35c4029309c700a4c123c02930d7f00a4c257402930a5100a4c18a40293016b01a44030610fa00c185cc80306135a00c1819680306066200c1874e803060afa00c1834c80306152e00c180128030612a200c1801a80306061a00c1840c80ff200030ef70000c121c000303270000c3a14000301530000c0734000300010060c05f4018309bd0060c24cc018309350060c2d34018308710060c227c018308990060c269c01830ecf0060c3ca4018303290060c2df40183038d0060c0d94018304b50060c0c7c0183033b0060c1edc018306910060c161c018301170060c044c018301150060c2ac40183085f0060c3834018304cf0060c0ce401830b030060c063c0183086b0060c0c0c01830c3d0060c2b54018305710060c15f401830d090060c00cc018300350060c0304029308b900a4c364c029307f1033840306065200c181b280306063e00c1834880306090e00c18193803060afe00c1868e803061e0e00c181ae803061192049e8028c063c00a3085f0028c0c7c00a305870028c123c00a306cb0028c133400a302910028c06c40b71000180a980006039a0001877b800061d0a0001800080146032e0051802880306071a00c1825a80306067600c183db80306022e00c18267803061d6200c184e682c4200a301cd0028c121c00a303270028c0ccc00a30a170028c269400a3032f0028c0ca400a303650028c0c7c00a305870028c014401830ae70060c37a40ae1) (ReplayFast.packedGroup 3 0x19819380066135e001984d280066134e001980c780066161a001984ae8006617320019843e8006603f60019804e80066060a0019805280066014e0019807e80066042e0019825a800660f7a001980de8006606ba00198273800660a62001982938006614fe0019800c81d9a042f09af010bc0274042f0305010bc03f4042f00ef010bc0a84042f09a5010bc285c042f033d010bc1be4042f02b5010bc16c4042f01c7010bc0df4042f0951010bc27c4042f00cb010bc0244042f01c301e3407ee090e01fb8193807ee134e01fb8199807ee065e01fb8194807ee06ca01fb818f807ee134a01fb80c7807ee161a01fb843e807ee059201fb84d7807ee135201fb8281807ee04ba01fb860a807ee014e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9a5000cc238c00330a17000cc2364003309a7000cc054c003301a1000cc01ac00330df5000cc123c003307cb000cc28f4003307e3000cc38c40033001900dec3844037b0a7d00dec3434037b085b00dec198c037b030100dec0bec13010019819980066065e001981948006606ca0019803580066091e0019870f8006603420019818f80066090e) (ReplayFast.packedGroup 1 0x330001000cc04d4003307f9000cc3a1400330ef7000cc052400330333000cc0cbc00330329000cc0d940033031f000cc161c00330487000cc0c9c0033))))
def a2 : List (Nat × Nat) := [(0,0x7f03c012002e), (12,0x6b007c03c01c0090040018405c020), (40,0x17e02000f907a03c01c80c805402400a0030010006402800e), (96,0xd6065d2e80380132080030814007c03b018008003e011), (154,0x6b008003e01e00e0048020005c020), (157,0x3581974bf00f807802e010007d03081780a0030010007c03a011), (174,0xd6065d2e803fc1c009904001840a003b01b80c0040011), (175,0xff06a027c132084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b5005ec24b4017b08e3005ec1264017b0321005ec1a04017b00bd00a9c23a402a70a1b00a9c3bf402a701a700a9c1ff402a704a100a9c029c02a70a3900ea402f60b0e00bd818f802f606ca00bd8194802f613ea00bd8267802f6121200bd84de802f6136a00bd8496802f6071a00bd825a802f6093200bd8190802f6067a00bd805e8054e0a1a015380af8054e1222015383fe8054e039e015385898054e1baa0153814a8054e03a2015382c68054e0b620982805ec0e34017b04b5005ec0cf4017b0587005ec0c7c017b0365005ec0ca4017b09f5005ec133c017b0909005ec2914017b0a25005ec26d4017b092d005ec1264017b0321005ec1a04017b0487005ec0c9c017b032d005ec0cc4017b0af7005ec02f402a701cf00a9c025402a70ba300a9c328402a700a300a9c03bc02a700fd00a9c069c02a70c9506ea402f6093200bd8190802f60d0200bd82c3802f6063e00bd81b2802f6065200bd8512802f615ee00bd84dd802f613ea00bd8267802f6071a00bd825a802f6067a00bd868b802f6034200bd8484802f6136a00bd81a9802f6148a00bd826c802f6039600bd80c7802f6100e00bd805e8054e15520153864d8054e056a015380538054e01de0153807e8054e02a601fb824b807ee0e3a01fb83cf807ee190a01fb8273807ee0f1201fb8349807ee055203c680a9c0ad402a7049900a9c0c8402a707dd00a9c35dc02a70ac500a9c1e5c02a702a100a9c027402a701df00a9c1ce402a7037d00a9c076c02a700bf00a9c23cc068d00bd824c802f6064200bd8340802f60b0e00bd818f802f606ca00bd8194802f6144a00bd857b802f6032a00bd84fa802f6099e00bd8484802f6136a00bd8496802f6160e00bd8572802f6138e00bd824b802f6094200bd803e83a6200330001000cc3bdc00330487000cc0c9c0033032d000cc0cc400330e85000cc0ccc003309a7000cc285c003309a9000cc26940033032f000cc0ca400330365000cc0c7c00330587000cc04d40033015d000cc0064017b01cd005ec2c1c017b0ae5005ec0d74017b049f005ec07ec017b06c1005ec02f402a708e900a9c054c042f07fd010bc06f4042f057f010bc00d4042f0b990634402f6066600bd8197802f6065200bd8243802f6064e00bd850b802f6134a00bd80e6802f615ca00bd824f802f6065a00bd8198802f6026a00bd81b2802f6063e00bd8360802f61c1a00bd8146802f6135200bd82c3802f6129200bd8583802f60ca600bd81ae802f6134e00bd80ae802f611b200bd84d7802f604aa00bd875b802f6017a0217856f8085e1332021785cc8085e00fa021786348085e0022021782478085e14aa0217801a8085e00e6021783f18085e049e021780de8085e00e2021780d08085e1bea021780cc827aa03f70ef700fdc0ccc03f7032f00fdc0ca403f7000100fdc121c03f7032700fdc285c03f709a500fdc0cb403f7033100fdc269c03f7036500fdc0c7c03f7013500fdc057403f7001900fdc073403f70ae500fdc127c03f70b0700fdc0d7403f7058700fdc238c03f708d900fdc3a1403f7011b00fdc07ec042f08e9010bc054c042f01a7010bc1ff4042f057f010bc2e64042f0225010bc085c048705830121c31fc04870c410121c338c0af90225843e80896066602258197808960652022581b280896090e0225819380896135e022584d580896065a022581988089606720225828180896096a022584a6808961a6601bc810bc23a4042f07fd010bc15fc042f01a7010bc238c042f08d9010bc3794042f066f010bc15f4042f0a3101a4407ee1d0a01fb877b807ee090e01fb8193807ee065a01fb8198807ee000201fb84d3807ee134a01fb8199807ee065e01fb8194807ee06ca01fb818f807ee026a01fb80ae807ee003201fb808e807ee142e01fb80e6807ee15ca01fb824f807ee160e01fb8329807ee06ba01fb82c3807ee11c601fb846c807ee14da01fb84d6807ee135201fb819e807ee1d6e01fb825a807ee0f7a01fb831d807ee15be01fb84a0807ee18d201fb80ca807ee00fa01fb801a807ee00e601fb803c807ee037a01fb80d0807ee00d601fb86fa807ee091e01fb83f1807ee1c6201fb870f807ee03f6021782c18085e0c9a021787088085e051a021784f58085e0332007080fdc063c03f7088100fdc257403f70d7f00fdc290c068901bd84d4806f6129201bd818f806f6188601bd86b9806f618da01bd84f9806f60b0601bd82be806f6150209c680aec161c02bb014900aec1b0402bb0e0d00aec063c02bb003d00aec2a140ae1014982c38052600820149854281e9200330ef7000cc000400330135000cc0ccc0033032f000cc0ca400330365000cc0c7c00330587000cc121c00330327000cc2694003308e3000cc3a14003309af000cc26a400330a17000cc0cb400330331000cc0064029308e900a4c286c029307fd00a4c1fdc0293049f00a4c15fc0293035d00a4c2e640293087d00a4c054c0293014900aec1b0402bb0e0d00aec31a402bb003506214054e063e015382c38054e134a015384718054e142e015384d38054e0342015380358054e1bea015382478054e1aba015381648054e0dfe015387188054e108a0153826383c4a0293031f00a4c285c029309a500a4c23a4029307fd00a4c15fc02930b9900a4c1fdc029301a700a4c161c0293015d00a4c160c02930c7f00a4c193402930c4100a4c243c0293057d00a4c029c02930d1b0646404d6066601358197804d60652013581b2804d6063e01358243804d6064e0135850b804d611b2013584d2804d6134e013580db804d60ff601358573804d61586013586f4804d61b1a013586c5804d602da013582be804d606ba0135824f804d61882013582bf804d60fd6013583fe8298200330ef7000cc0ccc0033032f000cc0ca400330365000cc0c7c00330587000cc121c00330327000cc269c0033032d000cc0cc400330375000cc3a1400330135000cc0064029306c100a4c0d6c0293025500a4c38cc02930e0d00a4c37d41e1d) (ReplayFast.packedGroup 3 0x681000bc072c002f0195000bc19fc002f05db000bc21a4002f0807000bc35dc002f01a1000bc33d4002f00d3000bc035c002f00d9000bc03c4002f00ff000bc005c005b08030016c1fe4005b0aa90016c3aec005b0d610016c0a7c005b0da30016c38e4005b0cbd0016c071c005b009f0016c0f1c005b01c304f84005e100e001784348005e06ca001781948005e144a0017857b8005e032a001784de8005e136a001785838005e15ca001784ea8005e092e001782508005e0e4e001784fb8005e0366001780168005e0d12001780c68005e002e015384f78054e062a0153815d80dc2017b0587005ec0c7c017b0365005ec0ca4017b09f5005ec133c017b0909005ec2914017b0a25005ec26f4017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d82c3800b6063e002d81b2800b60652002d84de800b6125a002d8471800b60932002d8190800b602be002d8488800b60ffa002d8343800b60b2201d0800bc0e34002f04b5000bc0cf4002f0197000bc1364002f0587000bc0c7c002f0365000bc0ca4002f09bb000bc23fc002f0a45000bc26f4002f09b5000bc24b4002f0499000bc0c84002f) (ReplayFast.packedGroup 0 0xb6032e))))
def a3 : List (Nat × Nat) := [(11,0x35883fc1f00ae04802000e2061017008403e010), (12,0x35803c012002e), (22,0x7f82b813e09003080b8042010), (94,0xd620ff07002b812008003880b8040010), (154,0x6b007f838415c02e), (164,0x17401fe0d404802100c2021), (174,0x35797401fe0e006a0240108021), (222,0x6b032e97e0aa811008000c0040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cf006cc3a1401b3082d006cc000401b3032d006cc0cc401b30365006cc0ca401b300d90091c1a44024705830091c3084024700950091c028c024700ef0091c03f402470ca10091c069c02470c9506ea403661dee00d9824c80366090e00d9819380366000200d9800c803661d0a00d9800b80366105a00d980ca80366173200d9800d8036606ca00d9819480366137a00d984fa80366144a00d981c680366096a00d9819e80366099e00d9877c8036600d200d980358036601b2012384348048e03420123826c8048e13760123847f8048e065e0123846c8048e11c6012380e58048e06c6012381b08048e0fc6012387188048e1c5a012381648048e147a012386878048e1c22012382508048e0352012384628048e1a1a0123853e8048e1306012383b18048e0cc60123829e8048e10b6012382978048e01de012381cf8048e0ca2012384558048e15520123819c8048e0382069e806cc0e3401b304b5006cc0cf401b304cf006cc0ed401b300bd006cc308401b3057d006cc029c01b30c9d006cc336401b301a706ea402f606c600bd870f80d8200370ef7000dc121c00370327000dc2e6400370019000dc0e34003704b5000dc0cf4003704cf000dc005c00370e85000dc201c0037001b005ec26d4017b08cd005ec233c017b0a91005ec0ca4017b0c09005ec0d94017b00dd005ec31e4017b0069005ec01ac017b0df5005ec1f2c1ba5001b84038006e1dee001b82438006e064e001b85cc8006e0032001b81c68006e096a001b819e8006e099e001b87428006e002e001b84168006e09b2001b80008006e003600bd818f802f60d2200bd8677802f6092200bd83e5802f6015e00bd8440802f61aee00bd80d0802f6150200bd874e802f6017200bd80d3802f6186a00bd86ea802f601ba0c9a8057c121c015f03270057c2e64015f04cf0057c0c7c015f06910057c33bc015f04910057c1f2c015f08d90057c21f4015f01950057c0e34015f04b50057c0cf4015f08e30057c20b4015f04d90057c072c015f057d0057c3a2c015f00a50057c029c015f00a10057c0374015f00af005ec03bc017b00fd005ec32e4017b0d1f005ec123c017b0a81005ec0b24017b00d9005ec1fe4017b0aa9005ec344c017b02b5005ec0a84017b009d005ec1c6c017b0f29005ec02f4024705990091c0df4024701c70091c0ca4024703530091c06fc024700bf0091c1e8c024709e50091c2304024703470091c192c0247098d0091c0b14024707d30091c23cc0247049f0091c10fc0c9d00d983e5803660d2200d9819380366173200d980ca80366099e00d9858380366130e00d9856e80366034e00d9866c803661d1200d984fa80d7200370807000dc005c0037087d000dc3bdc00370487000dc0c9c00370b99000dc00640037038d000dc12d40037033d000dc133c00370e85000dc20b400370001000dc072c00370365000dc0ca4003709bb000dc27d400370d17000dc068400370069000dc01ac0037001b006cc2aa401b30c9b006cc0ad401b300a5006cc029c01b300af006cc03bc01b300fd006cc032c01b30497006cc1f7401b30d77006cc220401b3002d006cc1a4401b300bd02be4032e056a00cb86428032e08d600cb82738032e054e00cb83498032e055203c6805ec0ad4017b0a25005ec0a84017b009d005ec16c4017b037d005ec260c017b00cb005ec0244017b058d005ec296c017b02810296400b61dee002d81b2800b60652002d84dd800b6137a002d8403800b60032002d826c800b6071a002d8000800b60932002d8742800b606c6002d81b0800b60592002d851e800b61c62002d86a8800b60942002d86b6800b6073e002d8091800b6089e053c800dc0d9400370329000dc2894003709f5000dc26f40037087d000dc121c00370327000dc2e640037038d000dc12d40037033d000dc133c00370499000dc0c8400370b07000dc2b94003709c7000dc125c003704a1000dc29e40037007d000dc029c00370c99000dc3a2c0d710017800c8005e00020017877b8005e0932001781908005e0b0e001783408005e125a0017818f8005e06ca001781948005e136a001784de8005e11b20017800b8006e036e001b83fd8006e1586001b86f48006e1b1a001b86c58006e1c1a001b80e88006e092e001b82508006e1882001b82868006e0fd6001b83fe82982002f0ef7000bc161c002f031f000bc0d94002f0329000bc27d4002f09b5000bc24b4002f0019000bc1264002f0321000bc1a04002f038d000bc12d4002f0001000bc3a14002f04cf000bc2424002f0017000dc07340037011b000dc047400370339000dc3754003701e1000dc1ff40037001b0016c19fc005b0de502ed4006e0ffa001b80ea8006e0b0e001b818f8006e06ca001b81948006e136a001b84968006e160e001b824b8006e15ca001b82508006e04fa001b842f8006e034e001b85128006e0932001b81908006e18d2001b801c8006e006e001b80398006e0036002d80e7800b6051a002d8008800b61882002d8037800b603a2002d80e1800b61a36002d8271800b60ad6002d80ec800b603ba002d80d8800b60f060470800dc1ff4003701d5000dc161c0037031f000dc0d9400370329000dc26d4003708d9000dc26f40037092d000dc238c0037066f000dc379400370845000dc077c003701d1000dc34b40037077f00ed4005e0032001782678005e1dee001782c38005e063e001781b28005e0652001785128005e13ea001784dd8005e137a001784da8005e0002001784968005e11c60017824c8005e0642001783408005e1d0a0017805e8005e032e001780168005e0cfe001782ed8005e03aa001784348005e058e001784038005e15ee0017800b8006e1aee001b84748006e1436001b86f28006e0342001b80d38006e0fee001b82508006e03c6001b824b8006e179a001b80698006e01fe001b804f8006e0336001b83738006e14e2001b84228006e018a001b84e28006e0a3a001b80c88006e0966001b800d81a22013f0de5004fc377407b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x170057c21f4015f0ef70057c121c015f03270057c2e64015f01950057c0064015f038d0057c12d4015f033d0057c0004015f08e30057c133c015f0e850057c20b4015f04d90057c072c015f08d90057c0364015f031f0057c02bc024705830091c308402470ce70091c21a4024700950091c0a54024700a10091c0374024700ef0091c124402470a3b0091c1544024708ff0091c123c02470a810091c38c40247012300a9c3ca402a70e2d00a9c28f402a70e1100a9c155402a704f500a9c343402a70aa900a9c0ce402a701c100a9c183c0cc5012385e58388a01b3001b006cc005c01b3087d006cc3bdc01b30487006cc0c9c01b30b99006cc065401b30019006cc0e3401b304b5006cc0cf401b3) (ReplayFast.packedGroup 2 0x1b800c8006e071a001b825a8006e067a001b82678006e002e001b877b8006e090e001b81938006e1d0a001b85cc8006e003600af805780366136a00d9846680366119e00d9844c80366152200d9819480366181200d981b28036601ba00d9863c80366034200d98035803661666048e8057c006c015f))))
def a4 : List (Nat × Nat) := [(11,0x78024005c010), (13,0xf807803801a809004000b804001f), (22,0xbf25d10bc03c01c80e006a02ec16009c04c824010007903a00b8058028), (79,0x3e41e00e407003501620ae0540274132090), (94,0xbf45d107f8280058028), (101,0x35885f02f011e04001f40f207103081780a805001d808003e00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8190800be09ae002f8020800be0aea002f818e800be0b8e002f8512800be136a002f84ea800be160e002f8572800be0422002f8107800be0d9a002f82f0800be0d1a002f851b800be070a002f807d800be00b2002f801780e3a00370019000dc133c00370e85000dc005c0037082d000dc0e34003704b5000dc136400370001000dc072c00370ef7000dc121c00370327000dc006c035309b100d4c21040353083f00d4c213c0353083d00d4c249c0353032900d4c2aec0353036500d4c23fc0353031f00d4c1a44035301a900e8c217c03a307f500e8c394403a30c2500e8c24bc03a30c9f00e8c0ce403a301bb00e8c14bc03a30c4f00e8c189403a30f0300e8c37d403a309d100e8c261c03a307f70338406a61dee01a98243806a6064e01a9841f806a6109e01a985f2806a6002e01a9800c806a6136201a98194806a606ca01a9818f806a60d2201a984a4806a6071a01a98742806a609b201a9855d806a611fe01a98493806a6107a01a9844e806a6108201a985a6806a6105a01a9825a806a6000201a9819e806a61e3e01a980d0806a600d601a986fa806a6091e01a983e5806a6059201a984e8806a60fc601a982b9806a6030201a98016806a6067201a9864d806a6014201a98209806a6030a01a981bf806a6118201a9817e80eaa005b083d0016c20e4005b099d0016c24940ce1001b800c8006e099e001b800b8006e09b2001b826b8006e09aa001b81c68006e0002001b877b8006e0932001b81908006e1d0a001b84718006e0036002d83fa800b60352002d8603800b611d2002d83fe800b6005a01d182bf807460aea01d1818f80746063a01d181b2807460b8e01d1819480746137a01d184fa80746121201d1804b80746040601d180e780746034201d1803480746041201d1805e807461aba01d1851e80746076a01d1869782112039f0a2500e7c2524039f038d00e7c1364039f09bb00e7c23fc039f09bd00e7c20b4039f0ded078d4025e144a009784a48025e13760097847f8025e105a009780358025e1bda0f188016c1fd4005b0c070016c23a4005b01a70016c2c1c005b08e30016c286c005b08d90016c133c005b082d0016c121c005b03270016c0cb4005b03310016c2e64005b087d0016c00b4012f031f004bc1a44012f0583004bc073c012f09f5004bc3284012f0cfd004bc023c012f0093004bc029c012f04b3004bc260c012f009701824073e09ae01cf84168073e005a01cf818f8073e0af601cf818e8073e11c601cf81c68073e096a01cf82438073e064e01cf81948073e06ba01cf824f8073e188201cf862f8073e134601cf82be8073e014e01cf82478073e19c601cf85d18073e060a01cf819c8073e011e0b2c80d4c06a4039f01cf00e8c26d403a3089900e8c0ca403a3015f00e8c0d9403a3031f02bf4073e035201cf84748073e0ffa01cf82bf8073e063e01cf81b28073e065201cf84de8073e039e01d180d08074600d201d1803580746041201d18101807461aba01d1816480746098e084480e7c1354039f049900e7c0c84039f04d700e7c06a4039f08e900e7c1ff4039f057500e7c0c74039f05c700e7c15fc039f031f00e7c0d94039f032900e7c2894039f094900e7c133c039f09f500e7c2424039f038d00e7c1364039f09bb00e7c23fc039f09bd00e7c1fd4039f082d00e7c3bfc039f0ced00e7c37b4039f0d1900e7c0824039f0cb100e7c29c4039f07cb00e7c3574039f02c900e7c06fc039f09c703d1406a60fea01a9842f806a6038a01a98267806a6105a01a981c6806a6096a01a98138806a609b201a98243806a6064e01a980d48073e05e601cf817a8073e037201cf84da8073e152201cf87298073e168601cf850a8073e12ce01cf81948073e1d7e01cf82418073e06ca01cf824f8073e014e01cf806e8073e18ce01cf86638073e1d8201cf80d38073e1bea01cf84c38123a0353087d00d4c121c0353032700d4c2e64035307f500d4c238c035304cf00d4c23a403530a1b00d4c2c1c035301a700d4c00b40353031f00d4c1a440353015300d4c15f403530e8700d4c3a24035300a700d4c02840353035d00d4c243c0353040900d4c32e4035309f502524054e138e015380d083a72005b038d0016c12d4005b03650016c1284005b03290016c125c005b09f50016c3294005b00a70016c2edc005b0c97019c4006e0032001b82678006e071a001b825a8006e0002001b877b8006e090e001b81938006e067a001b800d800b6005a015380a9806a6136a01a98466806a6119e01a9844c806a6065201a981b2806a6063e01a98542806a6169e01a9864880ce202a7002d00a9c006c02a7001900a9c0e3402a704b500a9c0cf402a704cf00a9c005c02a7000100a9c3bdc02a7049900a9c3a1402a708d900a9c054c0353032900d4c0d940353031f00d4c15fc03530adf00d4c1ff40353033900d4c327403530ee905b54054e11b2015381c68054e096a0153819e8054e11c6015382678054e137a0153877c8054e0342015380348054e00d6015380918054e0afe0153856f8054e1222015383fe8054e163a0153864e80ce2024703630091c0d84024707cb0091c1f8c02470e310091c28f402470e110091c343402470a7d0091c198c0247085b0091c0c04024702fb04c0400b60036002d8000800b61dee002d806c800b60afe002d818f800b606ca002d80168048e136a0328806cc39c402bd002d80c7800b60036002d800c800b6071a002d825a800b6067a002d8267800b61d0a002d800b800b6105a002d8000800b61dee002d824c800b60642002d81b2800b60652002d84de800b613ea002d877c800b602be002d8484800b60342002d8034800b600d6002d82bf800b60412002d8101800b6017a002d8718800b61102002d84ad800b61d16002d8077800b601fa002d8057800b6056a002d867b800b6005a02108057c28f4015f07cb0057c2364015f08e30057c072c015f0aa90057c0ce4015f0b070057c35fc015f06630057c2944015f0d0d0057c05ac1089) (ReplayFast.packedGroup 3 0x5981c68016609b2005984dd8016611fe0059825a80166067a005980d08016619ea0059807f8016601e20059806b8016601b20059840380166136a005981a98016611b2005984fa8016611c60059826780166160e005985728016604220059810780166051e0059837a801660546005980d9801660e3a00598241801660f220059819c80166072a00598508801660d3a005981e780166028a005980a18016602e2066c8017c065c005f0d770017c0684005f09b50017c0e34005f04b50017c1364005f01cb0017c00bc00b307f9002cc3aec1551002f805c800be071a002f826c800be1376002f847f800be032e002f86bb800be0342002f867a800be01e2002f806d800be01aa002f826a800be0932))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b50017c12d4005f033d0017c0104005f01970017c20b4005f01cb0017c1264005f03210017c201c005f00d90017c19fc005f08690017c0b1c005f0d770017c0684005f0cf50017c035c005f00ff0017c00bc00b30203002cc02f400b30059007dc200c01f707f9007dc2aa401f70d95007dc14d401f701c7007dc260c01f709f1007dc070c0e75) (ReplayFast.packedGroup 0 0x17c0e34005f04d90017c26ec005f08ff0017c133c005f09bd0017c0524005f))))
def a5 : List (Nat × Nat) := [(13,0x1e00e0048020005c020), (22,0xff07e83541660b0), (23,0xd6265f07f83e01c00d4057026412008003880b8042011), (75,0xeac70332f955010007102f00a4040011), (87,0x76b07f83901a80d005802b815a0a904e024010807c), (108,0x1fe0f8070035013e099), (145,0x17e8ba20f807803b81c80e006f03501600980480210058028), (169,0x40013a09904001840bc05001f008003e011), (231,0x1ac4cbe5fa2e895501c80a904c024010007102f00c0040011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f8540801be015e006f85d8801be03920432802cc0c7c00b30691002cc20b400b308cd002cc233c00b30be5002cc252400b30047002cc01ac00b3054f002cc03341d59004782488011e0f96004782478011e0fc60dd28022c0ca4008b031f0022c06dc008b016d0022c1fec008b082d0022c12d4008b04870022c2364008b0b070022c2b94008b035d0022c127c008b00410022c15fc008b0adf0022c1fac008b0d7d0022c0ce4008b0e1f0022c0684008b06cb0022c344c008b00cd063540106032a00418620801060afa0041877a837a2005f00190017c0e34005f04b50017c0cf4005f0ef70017c000c005f01b70017c0004005f07fb0017c006c005f016d0017c005c005f04990017c0c84005f0e850017c0d94005f03290017c26d4005f09bd0017c27d4005f0b070017c2b94005f0ac30017c37a4005f04970017c1284005f002f0020c0104008b01a10022c01a4008b006b0022c35f4008b02090022c080c008b05a50022c07dc008b079b0057401060032004181c6801061d0a0041826c8010613760041847f80106137a004184da80106096a0041819e8010600060041800b801061dee0041867a801061a0e0041806780106019a00418791832b2005f027d0017c27d4005f02950017c1264005f03210017c135c005f05790017c2624005f007d0017c3294005f00110017c3104005f0eab0017c2954005f00350017c01cc005f00710017c15f4005f068b0017c0d84005f04950017c32bc005f01990017c3af4005f07e30017c0684005f09eb01b14006e036e001b80c78006e102e001b85988006e1876001b87068006e13ba001b83488006e0652001b81b280c7a000700170001c00640007038d0001c12d4000700010001c3bdc000704990001c0c8400070e850001c133c0007001b0001c07340007011b0001c0474000703390001c394c0007033d0001c3094000708e90001c1ff4000700030017c0104005f00470017c19fc005f0de500f54000e184a000384748000e0ffa000380d38000e10d60003842f8000e0cfa000382678000e071a0003825a8000e09ae000382438000e064e0003824c8000e0006002f818f800be0d22002f82bd800be0afe002f85cc800be005e004584de8011600b2004582c180116008a006f8657801be006a0cfc802cc26f400b30c25002cc23a400b307fd002cc0c7c00b3057f002cc069c00b308d9002cc0e3400b304b5002cc379400b3066f002cc33fc00b30845002cc34b41be9002f818e800be184a002f8474800be0ffa002f818f800be0afe002f80d3800be15ca002f8583800be090e002f8193800be0652002f81ae800be093e002f862f800be006a002f8017801660b06005984d180166188200598247801661a36057c8017c21f4005f0c250017c2b94005f0b070017c19c4005f08e90017c069c005f086b0017c217c005f067d0017c2364005f03030017c3794005f066f0017c253c005f038b0017c2114005f06290017c347c005f0ea10017c34b4005f06c901164000e184a000384748000e0ffa000380d38000e15ca000385838000e10d60003842f8000e0cfa0003846c8000e099e000384168000e071a0003825a8000e09b20003826b8000e09aa0003824c8000e0642000381b28000e0942000381948000e092e000384de8000e1376000384fa8000e144a000381a98000e11fe000381a68000e1212000380178000e008a000380018016615be005982ba8016603d60059818e80166051a005982e380166129200598656801660066005986548016603ee005987398016619d20059841b80166106a00598104801660c7200598696821120007027d0001c27d400070ca50001c00d4000700730001c022c0005004586128011611d2004583fe8011610d60045842f801160cfa004581818011603420045873b80116076a0045868d801160abe00458696801160ace08448001c21f400070a250001c26f40007085f0001c0ff400070c7d0001c16040007028d0001c000c008b00110022c1254008b006f0022c070c09c5002f81c6800be09b2002f84dd800be11fe002f84fa800be137a002f8197800be184a002f8474800be0ffa002f8435800be10be002f833e800be11b2002f8181800be105a002f825a800be1bca002f8337800be108a002f8249800be1a5a002f8364800be02c2002f8271800be1cda002f82af800be121a002f80bd800be030e002f80dd800be079a002f80df800be080a002f8069800be019a002f86f6800be14f2002f84e58161200370019000dc133c00370017000dc000400370ef7000dc006c005f00470017c0114005f002f002cc2d3400b309b1002cc0ca400b30365002cc0c7c00b305d9002cc1e8400b307a5002cc317400b307f3002cc1ff400b30773072f400be0032002f8267800be002e002f800d800be008a002f8020800be0002002f877b800be090e002f8193800be065a002f8198800be1d0a002f80178016600b200db81948036e06ca00db818f8036e02ba00db82ec8036e0f260ee8802cc000400b30e85002cc3bdc00b30019002cc005c00b3001b002cc00bc00b307f5002cc238c00b304cf002cc011c00b30041002cc065c00b3038d002cc12d400b304d7002cc135400b30499002cc0c8400b309b5002cc26f400b309bb002cc27d400b30a25002cc23a400b30a1b002cc2c1c00b30149002cc0d3400b301a7002cc1ff400b3020f002cc084400b3067f002cc15d400b301eb002cc09f400b302c7002cc379400b309c7002cc0c7400b30339002cc068400b3009f002cc171c00b30bcd002cc066c00b306e7002cc036c00b300ff002cc02f400b30845002cc031400b309c5002cc147400b30191002cc123400b305e7002cc182c0685002f8267800be090e002f8193800be065a002f8198800be005e005981948016606ca0059818f8016602ba005982ec801661ce207a08017c133c005f00450017c011c005f00410017c1264005f03210017c135c005f05790017c26f4005f002f002cc07ac00b30389002cc24441625) (ReplayFast.packedGroup 3 0x4584cd8011610c60045826c8011613760045847f80116137a004586f48011613ea004580db801160036004580b6801160932004581908011609ae004582bc8011610fa004584c4801161d8600458020801161882004581b0801160d16004580e7801161ab20045803480d8a005f0ef70017c000c005f01b70017c0064005f00010017c1fec005f001b0017c05b4005f0e850017c005c005f082d0017c0e34005f04b50017c1364005f04870017c0c9c005f033d0017c00bc008b031f0022c1a44008b0ebd0022c1244008b00590022c2c1c008b0ae50022c011400e306710038c26f400e30a250038c2b0c00e30de90038c252400e304350038c01bc00e30f190038c03340a9d006f8248801be091e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4584cd801160fd6004584318011619920045819c80116008a008b82ba8022e063a008b82e38022e00e2008b80348022e00d6008b81048022e1ab202028038c26ec00e30bcd0038c03341959004581c680116096a004581b2801160652004584da801160f82004583f58011619920045819c801160ff6004585728011609420045858380116092e) (ReplayFast.packedGroup 1 0x116036e004583fd801160036004580b680116071a0045825a8011609ae0045826a801160932004581908011606ca0045819480116136a004584de801160f82))))
def a6 : List (Nat × Nat) := [(1,0x78038012002e), (13,0x1ac42000e106a02b813202e), (23,0x3e01e00d4048020005c020), (32,0xba010007203841a80ba01d80dc03e019), (34,0x6b12fc83fc1f20e106a02b812008003880b8040011), (35,0x2fc0394058028), (44,0x1ac4cba5f807283841000710160080032011), (55,0x1dacbf00ff07c03901a80d005902b81380940480210058028), (56,0x65f2aa02000fa0710180080032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31f0010c1a44004300210013c0cbc004f09b50013c26f4004f09f50013c2894004f07c10013c266c004f0de90013c1fac004f01a70013c218c004f057d0013c3324004f057f0013c3314004f02790013c3604004f03390013c00e4004f05250013c01ac004f0df50013c124c004f0d5d024740086006a0021818f800860d220021842f80086036e002183fd800860036002180b68008610420021841680086071a0021825a80086090e00218193800860652002180138008601160021819c80086113200218548800861686002185638008611ba0021806480086093e002182418008603620021814680086002a00218010800f60afe003d8542800f60fd6003d86be800f61b26003d83fe800f60afa003d80d0800f606ba003d84aa8385a004304870010c0c9c004308cf0010c233400430be50010c2524004308990010c20b400430ec70010c011c004300690010c25e40043029f0010c1ee400430021001ec0174007b024d001ec147c007b02870262400d6036e003583fd800d60036003580b6800d609ae0035826a800d606ca00358194800d6136a00358583800d615ca0035824b800d609420035801e800d6006a0040801ec06dc007b016d001ec1fec007b0365001ec0ca4007b09b5001ec2b94007b04a1001ec0a34007b0b07001ec125c007b099b001ec1f04007b0863001ec1fac007b09bd001ec37a4007b082d001ec1264007b0321001ec15d4007b01f7001ec0c74007b05c7001ec010c007b0069001ec01ac007b0209001ec35640405003581b2800d60652003584da800d61336003580d3800d60ff600358572800d6094200358583800d6092e003583e0800d610c6003584de800d61bd2003584fa800d6036e0035800d800d602da0035824c800d606420035826b800d60af20035843e800d6131200358620800d614f2003584d1800d60d160035801a800f606c2003d8656800f61ab2003d803480d8a006707fb0019c006c006708210019c0e34006704b50019c1afc0067086b0019c30f400670ae10019c00f40067031f0019c009c006709b50019c26f4006708d90019c2b9400670ba70019c2b7c00670ac30019c10d4006706710019c069c00670cff0019c01a40067006b00374009e036e002783fd8009e0036002780b68009e10d6002784108009e187a0027818f8009e0afa0027813c8009e0d22002785708009e105a002782438009e064e002781ae8009e05320027802c8009e119a002784678009e1136002785488009e141e002785f28009e0892002781a68009e036a002784a48009e091a00278013800ce07ee003380198033618aa00cd82a78033600d20046802cc121c00b30821002cc2b8400b3035d002cc0ca400b307fb002cc236400b30ae5002cc2b7c00b30041024f400f61042003d81c6800f6096a003d835f800f615c2003d8435800f6187a003d80db800f60ff6003d800d800f602da003d819e800f6052a003d808c800f609ae003d826a800f606ca003d8194800f6092e003d84da800f6137a003d86c8800f611b2003d8572800f61512003d85d3800f61586003d8250800f610c6003d802c800f6007a0040802cc26f400b309b5002cc20b400b30499002cc0c8400b30575002cc07dc00b3031d002cc171c00b30043002cc01a400b3006b002cc082400b300af01014010e144a004384a48010e195a004384aa8010e0c3e0043801081952007b09f5001ec26f4007b09b5001ec1264007b0321001ec135c007b0579001ec0e34007b04b5001ec3294007b0c41001ec3aac007b0035001ec1a2c007b0361001ec32bc007b00af001ec01a406c5002f8000800be0006002f83fd800be036e002f800b800be0032002f877b800be005e003d80cb800f6139a003d800d800f602da003d8021800f6007a0059842f801660f82005981948016606ca0059818f801660bae005982be8016610d20d66801ec00bc007b0017001ec3bdc007b0003001ec06dc007b0019001ec0004007b07fb001ec065c007b09cd001ec006c007b016d001ec010c007b003d002cc0e3400b304b5002cc136400b30487002cc0c9c00b30e85002cc0cf400b300590066c0c7c019b05d70066c15f4019b0d7d0066c365c019b0c370066c21a4019b0a850066c2af4019b0b870066c3494019b01a10066c0ce4019b09bd0066c2b6c019b0a130066c2f2c019b035d0066c06d4019b0e350066c0ad4019b00f10066c03fc019b04b10066c192c04790059877b801660006005980db80166003200598000801660ff6005980cb80166139a0059800d8016602da0059800b801660932005987428016606ca0059819480166136a005984de8016615ca00598585801661bd200598721801660ae2005980348016600d600bc8017c0004005f00030017c1fec005f01b70017c3a14005f00170017c20b4005f00190017c1364005f038d0017c3bdc005f04870017c0c9c005f002f002cc2d3400b309b1002cc210400b3083f002cc227400b3084f002cc20f400b309cf002cc273400b30329002cc2f9400b30abb002cc205c00b30365002cc05b400b3031f002cc1a4400b3057f002cc288400b30cf1002cc011400b3019b002cc01ac00b3054f002cc3b7c00b300cd0615401160922004583e5801160ff6004582478011615020045845d801161762004584f4801160fee06708017c0004005f00030017c1fec005f01b70017c005c005f00190017c0e34005f04b50017c1364005f0ef70017c121c005f03270017c3a14005f001b0017c05b4005f002f0022c011400b3031f002cc1a4400b30059006dc236401b7099b006dc022c01b70c19006dc069c01b709bd006dc26ec01b70a25006dc1f0401b70cc9006dc15fc01b70de9006dc23fc01b70949006dc218c01b70339006dc3b0c01b70cff006dc123c01b70d5906fa40166063e0059834880166071a0059825a8016609b2005985a88016600b200db876280ce2011703290045c1fec011704870045c236401170b070045c2b9401170c190045c0d740117049f0045c01040afd) (ReplayFast.packedGroup 3 0x84f0019c20f4006709cf0019c2734006703290019c25dc00670be50019c205c006703650019c05b40067031f0019c1a440067057d0019c009c0067085f0019c3094006709b30019c327c006703390019c066c006705f70019c0a84006700450019c0a340067006903824009e05ba002783fd8009e1042002784218009e12ee0027818f8009e0afa002784e68009e102e002781938009e109e0027841f8009e17ca002784e78009e107a0027844e8009e1082002784d88009e105a0027819e8009e0d7e0027814a8009e10d6002785708009e0f0a002781ae8009e033e0027814c8009e008a0027803581c12004307fb0010c06dc0043038d0010c12d40043001b0010c05b4004300330010c00d40043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3586c8800d60652003581b2800d6063e003582eb800d60ae2003583fe800d610d20035861e800d6125206be8019c00bc006700010019c000c006708210019c1fec006701b70019c3a14006700170019c20b4006700190019c0e34006704b50019c072c00670ef70019c121c006703270019c0b74006709b10019c210c006708410019c20fc0067) (ReplayFast.packedGroup 1 0x61d0a0001877b8000600020003800c8000e071a0003825a8000e002e00038001800860ff60021841080086005e0021801980086003600218010800d6032e))))
def a7 : List (Nat × Nat) := [(0,0x3c012002e), (19,0x76b31a97e0aa80ff07c03c01c20d504081c4032011), (34,0x17e01fe0f40708250058028)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5985e78016611de0059849c8016606c6005982838016617aa0059806e83a1a008703230021c0c9c008708270021c20c4008708090021c207c00870e0b0021c00840087002f0021c233c00870be50021c2a44008701b90021c0e34008704b50021c39dc008703390021c222c008704d70021c1354008703290021c010c00b30367002cc021c00b30633002cc3a6c00b3010b002cc257c00b3076506264010e064e004384138010e1c16004380108010e005e004385488010e119e004381c68010e096a004384048010e1cee0043819c8010e10620043840f8010e10be004384458010e104a0043849c8010e0f8e0043816c8010e0fba0043833a8010e06ba004380d98010e0106004381888010e09e6004383878010e0966004380858010e04020043804682482005f08270017c382c005f08310017c2afc1cad001587428005600020015819180056064e0015870a8005600320015826780056071a0015825a800560676001584458005610520015819480056067a00158017800560086001580dc80056119a001584678005611320015844d8005610e6001585488005600b20015804a800560ea600158052800560146001580858005601de0015855780056034e0015802e8005600d2001581b38005601c6001581cd800560842001581838005609b60015807c80056002a04b28034c135400d303290034c0c9400d303210034c135c00d300210034c15d400d3031d0034c171c00d3057f0034c0c9c00d30be50034c208c00d30bd90034c24e400d303610034c10d400d305070034c169400d307bf0034c232400d3021f0034c1e7406b9005d80d3801760652005d819180176073a005d80418017606ce005d81ae801761046005d83ee801760596005d849c82ee200b30899002cc008400b30329002cc0c9400b30321002cc01640a150021801a8008610660020802cc0ca400b30325002cc0c8400b306fd002cc0c9c00b308cd002cc233c00b30be5002cc2a4400b30873002cc226c00b30899002cc133c00b3088b002cc302400b300a7002cc042c00b30cc1002cc2abc00b30445002cc069c00b30083002cc208c00b3035d002cc24e400b3043504644010e099e004384458010e10520043826c8010e071a004381948010e064a004384188010e104e004384658010e006a004380198010e052a0043804a8010e1746004380858010e01de0043851d8010e0a72004381578010e0a7a0043801e8010e06ce004380718010e073a004385258010e0d66004382bf8010e034e004385b18010e17160360801ec2094007b013f0184400ce11960033801a800ce065200338192800ce0642003380198142a006b0827001ac1fb4006b08bf001ac2c7c15a500338194800ce064a00338190800ce0dfa0033826b800ce0af200338267800ce064600338193800ce104e00338019800d6056e003583f3800d616c600358764800d6154e03888019c0ca4006703250019c0c84006706fd0019c232c006704cf0019c0c8c006708310019c209c00670abf0019c37dc00670bf30019c0d9c006705050019c0d740067007f0744400be071a002f825a800be067a002f8267800be0676002f8445800be1c2a002f8418800be104e002f8705800be1cb2002f8404800be034e002f83f7800be104a002f840f800be1cae002f8467800be1522002f8557800be0216002f8604800be0e12002f84cf8087a00330329000cc0c9400330321000cc0c8c00330327000cc0cb400330331000cc0dd400330831000cc209c003309a7000cc285c003309a9000cc26b4003309af000cc358c00330a9b000cc37dc003308cb000cc2afc00330bf3000cc0d9c0033035d000cc008400330017000cc0064005f002f0019c12d40067035b0019c250400670ba10019c028c006700a70019c00cc006b05a5001ac141c006b0429001ac16a414fd002f8194800be06ce002f8191800be06ba002f813e800be064e002f84d7800be1356002f84d6800be142e002f8192800be0642002f8196800be0662002f81ba800be0676002f84a5800be00fe002f801a800be0a0e002f8017800f60be6003d81ad800f60cd2003d874a800f60e9a003d825c800f60212042c801ac0ca4006b0367001ac0c8c006b035d001ac01fc006b0327001ac26b4006b032d001ac0cc4006b094b001ac0a34006b027d001ac26ac006b09a9001ac0c94006b0321001ac3a0c006b0011001ac13e4006b00eb001ac00d4007b075b001ec0044007b007f001ec26b4007b032d001ec0cc4007b094b001ec26ac007b003d0021c1d340087010b0021c2edc1919003d85d0800f614fe003d8053812ba006b007f001ac0cb4006b0331001ac252c006b0af7001ac18d4006b0e91001ac04140e990019819680066066200198282800660006001982858006600fa00198017800660d7600188017c0cb4005f03310017c26b4005f09fb0017c217c005f01c50017c0d2c005f09af0017c26ac005f0a170017c269c005f033b0017c3974005f09010017c0ce4005f0ed90017c2c0c005f03030017c2edc005f09950017c042c005f0d4d0017c2934005f074d01a74005e0646001781ae8005e0652001781b38005e064e001784d78005e1352001784d38005e064a001781908005e065a001781988005e06ea001780178005e002e0035825a800d606b6003585d0800d6014a00358051800d6014e00358019800d60b4a00358283800d6085200358274829fa006703230019c0d74006703290019c0d9c006703250019c0c8400670e830019c01f40067075905cf4005e051a0017813e8005e135a001781968005e06620017819d8005e067a001784a58005e00fe001785258005e0d0a001780848005e00220017800a8005e0a0e0017800b800ce085a04b88017c0cb4005f03310017c1414005f00030017c142c005f00170017c1aec00310021857982c22003309a9000cc2bdc0033007d062b4005e065a001781988005e135a001784fd8005e06760017819e8005e00fe001785258005e02160c148001c14241c19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3670034c141c00d305a50034c0d7400d304290034c01fc00d306f30034c228c0e99005d842f801761116005d81c680176096a005d819180176064e005d849980176126a005d85b18017615b6005d85be801761d96005d862c801760672005d81b380176104a0d74802cc232c00b30329002cc0c9400b30321002cc0c8c00b30831002cc209c00b30abf002cc37dc00b30bf3002cc0d9c00b30e83002cc0d7400b30ba5002cc1ae41e150043842f8010e099e004384458010e1052004381c68010e096a004381948010e064a004381908010e0646004381938010e104e004387058010e1012004380108010e1cee004385d58010e0672004380178010e0372004385488010e0086005982bf8016606c2) (ReplayFast.packedGroup 2 0x59819480166064a0059819080166104a0059849c80166086a005982828016611920059838780d72006704cf0019c222c0067038d0019c0ca4006703250019c0c84006703230019c20c4006708270019c232c00670033002cc00d400b30f15002cc029400b300a3002cc029c00b3010b002cc017400b30abf002cc37dc00b30bf3002cc016400d3))))
def a8 : List (Nat × Nat) := [(1,0x7002600c0018), (10,0x1978bf20fe07c03c01c00d4057820005c020), (11,0x1ac0cbc5f907f03e01c00ba05b027813809804001c40dc020), (12,0x3581978bf20fe070035015e09104001c40dc020), (16,0xd4057827c122084), (23,0xe40578278132091), (25,0x1ac4cbc5f907c83901c00d4057826012208003f81b80a0020), (26,0xee06a02bc13e091), (30,0x1dc0e705b82c015e08e), (33,0xd6265e2fc83e41c00d4057826412208003f81c40dc020), (44,0x32f18d41e80d405c02dc15e0a404c024410807f03e818403e018), (46,0x1ac4c6c5f90bf03e41c80b0057821410007f03701840a0020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8270009c3a14002708cb0009c00d40027002f0009c15fc002705830009c3a8c002700130035c0e3400d704cf0035c1a4400d704b50035c20a400d7033b0035c21d400d7006b0045c0adc0117017d0045c24cc011709350045c1f9c01170b630045c2bdc01170aa70045c3b4c0117057d0045c3a2401170e870045c122c011700a30045c3b34011707e10045c21340117084b0045c146c0117076d0133401ae071a006b825a801ae0676006b8348801ae099e006b8465801ae006a006b82bf801ae1d46006b8017801ae0b06006b8418801ae104e006b855f801ae1bee006b85f9801ae0afa006b8754801ae0086006b8744801ae1d0e006b81ae801ae014e006b867d81222002700150009c0c7c002700010009c232c002700350009c00bc002705830009c15fc002708310009c209c00270e850009c004c00d702b70035c0ae400d7092b0035c21c400d707e70035c1f4400d709a70035c26e400d70aa70035c0c9c00d709710035c15f400d700690035c3aa400d707110035c1f8400d70b230035c0e1c00d7014d0035c198c00d70ad90035c154c00d7048f0035c2e0400d700670035c2f5c00d70d3b0628401a6134e00698193801a611960069847d801a6104a0069801e801a61d3e00698331801a612fa00698248801a604f600698033801a617ae0069869d83142002700150009c0c7c002700010009c232c002700350009c15fc00270ea30009c00bc002705830009c20c4002708270009c3a1400270abf0009c2a6c00270df70009c2fcc00270ea90009c15f40027032d0009c3854002709a90009c26b4002709ab0009c0cc4002703750009c004c00d306c10034c0d6c00d30af70034c0e8400d304b50034c1a9c00d30dff0034c37ec00d301050034c300c00d3040f0034c0ce400d301c70034c21ac00d300590034c1b4400d309010034c3b6400d303030034c246c132900598196801660662005985fe8016617de02628009c0c7c002708cb0009c00d40027057f0009c00bc002705830009c20c4002708270009c2fcc00270abf0009c37dc00270ea90009c0cb4002703310009c26b4002709a90009c15f400270ea30009c004c00b3085f002cc016400d3033b0034c12d400d3068f0034c3a4400d301a70034c361400d30b8b0034c35d400d304910034c322c091d00598196801660662005984d6801661352005982bf8016600860059802c801a6096a0069834783a4200b301c5002cc26bc00b309a9002cc016400d304890034c0d7400d302990034c1c3c00d309010034c0ce400d30ed90034c21ac00d303030034c2edc00d309950034c31dc00d301c7048d4016604f2005984d7801661356005984d6801660666005981468016600220059825d801660126005984a880166068200598217801661db20059805380166021600598055801660ac600598374817ba008706b50021c020c06b9001385368004e066e001382c18004e04f2001384d78004e0afe001387518004e1842001380518004e00860013819d8004e0bfe0013825a8004e052a0013804a8004e0de2001383b08004e04ca00138009801660cb20a7e8021c26bc00870c210021c029c0087032d0021c0cc4008705830021c15fc00870043002cc0cf400b30c1d002cc1ad400b3008301ae4010e04f2004384d78010e1352004386518010e052a0043804a8010e0ec2004382448010e06ba004380418010e0cb2004382778010e10ee0bbe800ac0004002b0831000ac209c002b0e85000ac0c8c002b0327000ac0cb4002b0e15000ac0cc4002b00150021c0cbc008709b50021c26f4008709bb0021c27d400870a450021c293c008703330021c232c008700210021c2afc00870df70021c381c0087038d0021c133c00870bf30021c12d4008709fb0021c0cec008700330021c010c00b300590034c3c5400d3010b0034c037400d300690035c316400d70e97010c401a60afe006984de801a6136a00698418801a6104e00698465801a617e60069855f801a6065e00698199801a6148a006980d3801a61b0a006985c5801a61dde00698034801ae00fe006b8103801ae17aa020c8034c082c00d30067010240166065e005981998016609ae005982bb80166099e005981c48016603da005980f7801661d0e0059803f8016602160a588021c0cbc008703330021c0e34008704b50021c0cec008709bd0021c26d4008708310021c209c008708cb0021c2fcc008704cf0021c136400870a4f0021c381c00870abf0021c008400870a450021c27d4008709bb0021c323c0087033d0021c069c00870d850021c3be400870c810021c2e2c008700dd0021c03bc00870043002cc025400b30539002cc3c2400b30205002cc01fc040d004380f48010e00ce01e68019c0cbc006703330019c0e34006704b50019c0cec006703230019c0c9c0067032d0019c0cc4006709f50019c133c006709fb0019c26ec006709b50019c006400670c8f0019c324c00670c050019c042c00670cd10019c170c0067049701b340066010e0019804180066092e0366800ac0c8c002b0327000ac3854002b0001000ac209c002b0e85000ac0ca4002b0325000ac0c84002b0019000ac0e34002b04cf000ac12d4002b0829000ac0cec002b088b000ac0054006701c50019c217c006700430019c00cc00b301b9002cc233400b308cf002cc226400b3089b002cc1f3c00b30873002cc2a4400b30e53002cc2f9400b30021002cc016400d3050b0034c15fc00d30f150034c029400d300a30034c042c00d300dd0034c300400d301a70034c24e400d305070034c169400d304ed0034c027400d301850034c2a0c00d303630034c031400d305210034c270c00d304030034c087c00d3028304634016610be005984458016609ae0059826a801660652005981918016600b20069878a801a6021600698600801a60c66006981bc801a6034e006981b3801a606ba0069849c801a6086a08c8802cc222c00b30329002cc0c9400b30321002cc0c8c00b306fd002cc016400d303670034c021c1d35) (ReplayFast.packedGroup 3 0x8b82b28022e0146008b804d8022e0c0a008b81a48121200d700150035c0c7c00d708230035c000400d708250035c24e400d7057d0035c285c00d703270035c20c400d708fb0035c3a7c00d70b530035c233400d708cf0035c226400d700210035c2c9400d7057f0035c264400d703750035c130400d70e850035c06e400d709710035c209c00d701890035c396400d708090035c35d400d70d6f0035c09ec00d700670035c2f5c00d703490035c121400d7082b0035c02ec00d704010035c043400d700dd0035c01ac0117033b0045c2d54011705110045c12d4127d006b8193801ae1b8e006b83ee801ae0916006b86e2801ae0106006b819c8316a002700150009c0c7c002700010009c20c40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8230035c209400d70e9f0035c24e400d7057d0035c01ac011b05830046c10d4011b02910046c2324011b048b0046c0a64011b00250046c022c011b06c10046c2d54011b03750046c0d6c011b04b50046c2bdc011b02790046c020c011b0dfb0046c1874011b01050046c06d4011b0a4d0046c0c44011b0e1d04d04022e04f2008b84148022e0e9e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10035c226400d700210035c2c9400d700150035c0c7c00d7057f0035c264400d70e850035c06e400d709710035c21cc00d707cf0035c226c00d708310035c23ec00d7) (ReplayFast.packedGroup 0 0xd70a170035c0c9c00d708cd0035c233c00d70ab90035c2d4c00d7))))))
def a9 : List (Nat × Nat) := [(9,0xcbc0fe07803901c00d4057820005c020), (10,0x5f907f03c01c00d4057820005c020), (12,0xbf20ba05b01fc07e01f), (25,0x32f97e41fc0e006a02e816c080037014004001f), (33,0x19781740b604f01fc07e01f), (44,0xcba17e07203801740b604001fc0f206403001780a803e), (52,0x6b02fc039016e0b0057823810a08003881b803a019), (53,0x1ac01fc0f007283801a80b7057820005c020), (69,0xd600cc06402000e206102f01500780290100074034019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f0009c0ca40027035d0009c0c94002703210009c0d8c002703610009c169c00270e5b0009c0a5c002700670009c000c00270d3b0009c15b412a1000f80008003e1062000f84138003e1d0a000f80078004e035e001385a68004e13620013841f8004e113a001384278004e157e001381948004e1196001381928004e17e6001381908004e00260039800a800e6005e003982bf800e6164a003985c4800e60a16003982d2800e6063e00398283800e60646003981b3800e6064e003981ae800e6132a00398267800e6105200398670800e609a60039805281bca002b089d000ac2d34002b0b0f05844004e001e001385a68004e113a001380008004e1062001384138004e1196001385f98004e157e001384278004e107e001384d88004e1326001380d78004e1d0a001380ca8004e1d46001380178004e1712001380088004e1c2a001384ca8004e1576001385f28004e071a001382678004e096a001384148004e0676001380218004e00260015818f800560b060015851083b4a002701950009c010c002704d90009c0e34002703290009c0c94002703210009c0c8c002703670009c0d7400270c590009c3a6c0027027d0009c040c002706fd0009c1ae400270e95037940046064e001187548004606460011818f8160a001f00010007c20c4001f08270007c3a14001f00150007c0c7c001f000f0008c0cbc0023032b0008c26d4002309bd0008c26ec002309f50008c289400230a450008c293c002303330008c0cc4002300210008c37dc002309710008c288400230e070008c0e34002304cf0008c15fc0023057d0008c160c002304b50008c27ec00230cdd0008c0cec00230d210008c037400230ecd0008c1244002301a70008c2f5400230b8b02474003e002a000f818f8003e0002000f84188003e104e000f87428003e0026000f80dc8003e119a000f83ec8003e1322000f84678003e1132000f83e78003e10e6000f84b88003e0042000f82bf8003e164a000f80088003e071a000f82678003e0d22000f825a8003e1052000f819d8003e0072000f80668003e0b06000f807c8003e064e000f85be8003e0ea6000f85f28003e014e000f85108003e1e16000f87698003e06ba000f80d38003e16ea000f80078124201f30583007cc0e3401f304b5007cc133c01f3057f007cc06e401f30489007cc1ad401f3064d007cc0a3401f3039d007cc191c01f30e53007cc170c01f3010b076d4003e1052000f818f8003e0d22000f85be8003e0ea6000f85f28003e0146000f80538003e01ba000f86608003e17aa000f82478003e0fc6000f84768003e08b2000f82be8003e062a000f82ac8003e001e00f982ef8099a019b06910066c133c019b08990066c0084019b057f0066c233c019b08cd0066c209c019b08070066c2024019b006b0066c19c4019b0b270066c036c019b057d0066c3a1c019b0e890066c029c019b048b0066c2df4019b0be5066c401ae0fba006b83f081f1a007304cf001cc20a40073038d001cc12d400730873001cc1f3c007308cf001cc23340073031f001cc209c00730823001cc209400730bd9001cc24e40073048f001cc15f400730e87001cc0294007300a3001cc0374007300b1001cc2f5400730491001cc23bc00730a83001cc183400730583001cc0614007307bf001cc13b4007303a3001cc09a400730e53001cc345417a10011846680046119e001180008004611320011801080046164a0011800a80046063e001182bf800461322001181ba800461d0a001180dc8004612e20011850b8004616a60011855c80046064e001180358004609120011801c80046002200cd8066803e60d8200f981ad803e616aa00f98264803e60d5200f9857b803e6096a00f9835a803e6081600f98082803e6149600f982f78394a019b0a170066c0c9c019b04890066c2334019b08cf0066c2ae4019b0b250066c0c7c019b057f0066c2644019b01b90066c25c4019b08730066c1f3c019b08990066c20a4019b00eb0066c3aa4019b048b0066c1ac4019b01930066c1bb4019b02970066c033401f3033b007cc2d2c01f304b5007cc2e7c01f300a7007cc234401f3053b013740336142e00cd824580336051a00cd846680336119e00cd855c80336132200cd81ce80336019a00f98729803e6062200f9807b803e614ca00f98080803e6020a00f98084803e60d8a00f9801482f2201d708290075c004401d7028d0075c285c01d703270075c21cc01d707cf0075c233c01d708cd0075c0c7c01d707e10075c2d1c01d704910075c032401d7057d0075c24e401d708ed0075c217c01d7048f0075c03ac01f300b902ee403ae00ce00eb869d803ae142e00eb8193803ae119a00eb8467803ae157200eb84c8803ae06ea00eb819e803ae167600eb831d803ae15ee00eb8136803ae0c6200eb806381ec2019302790064c1564019304bb0064c0d24019300930242400e6142e00398193800e6119a00398467800e6113200398010800e6164a0039818f800e60afe003984c8800e60312003982c1800e61012003986d5800e6011a00398358800e6007200c983608383200730a17001cc122c00730671001cc036c0073057d001cc009400730299001cc0c9c00730489001cc09f400730807001cc2334007308cf001cc2ae400730991001cc06e400730971001cc20a4007300c9001cc0cec00730b4b001cc12dc00730af7001cc31a40073057b001cc0c34007300390075c01cc01d700790075c0c7401d701b10075c1eac01d705890075c24dc01d7018b01fc40326142e00c9819380326091200c985a980326019200cc806dc201c01b70873006dc226c01b70869006dc0b1c05b500c9841480326132200c980dc803261cba00c980648394a019b08cd0066c233c019b0ab90066c2d4c019b09910066c06e4019b0b3b0066c316c019b0105063440326105200c98145803260e4600c9805c803260ed200c982f480326021200c980878032608a200c9802680326148600c9833480dea011b07dd0046c1f841b8d) (ReplayFast.packedGroup 3 0x329001cc00bc00730b89001cc0c94007306db001cc0c840073031f001cc396c00730323001cc133c007309a501934004e0002001384138004e001e001380cb8004e163e001384188004e1196001385f98004e173a001387428004e00420013854d8004e1bee001385fb8004e005e001384f38004e0ba60013836d8004e030a001380d38004e063e001381918004e064e0013870a8004e0026003981c6800e6099e0039825a800e61052003982ce800e6067600398190800e6093a0039824d800e6064a003985ea800e6065200398086800e614b204968009c0c7c002703230009c0c9c0027002f0009c209c002701970009c2c7c002708310009c232c00270bf30009c2e74002703330009c26bc0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3980dc800e612e2003983f0800e6153200398046800e611ea00398035800e61c9a00398244800e60b0600398247800e610be003981ad800e616aa00398033800e6096a0039835a800e61a7600398775800e60fae0c4a8009c0004002708270009c003c002701970009c2c7c002708310009c232c00270bf30009c004c007309b1001cc00540073) (ReplayFast.packedGroup 1 0x3980c4800e60646003983e1800e6063e00398466800e6119e00398413800e6032e0039858f800e6113a00398010800e6164a003984c8800e606ea))))
def a10 : List (Nat × Nat) := [(7,0x3f81e00e0057820005c020), (8,0xcb80ba05b027013001f), (9,0x3f81e00e407002bc10002e), (10,0x6a82bc13e091), (28,0x18d01fc0e507002ec15e09104001c405c021), (53,0xbb05c02c015e0a0), (100,0x6b0066032010006102f014007002d0100074032016), (109,0x7282c813a099), (117,0x35817e01ca0bb057824410007103701840bc037017008003e019)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbad001cc1f1c00730939001cc20740073006b001cc174c00730695001cc0e94007303c1001cc0b3c007302d9001cc0694007301ad001cc0aec00730393001cc1a7400730441001cc0604007308fb001cc193c007301c7001cc05e400730439001cc0554007301b3001cc0634007300390034c15fc00d3057d0034c01a401d3038d0074c133c01d30e8d0074c12d401d300fd0074c0ce401d3071b019e401a6100e006984c8801a606ea00698260801a60cc20069844c801a6119e00698466801a603720069850b801a616a60069855c801a6064e006986b7801a61d3e006986e0801a600ce006986a0801a6096a0069859d801a6129a006981a4801a608fa0069857b801a6062a006986f1801a6090a006984568118a007309b5001cc0ca400730325001cc200400730827001cc227400730e4b001cc22640073031f001cc0d8400730363001cc0c8c00730067001cc0c9c00730da3073d400be0002002f8413800be001e002f8402800be1062002f8400800be0612002f8009800be005e003985a6800e6107e00398427800e6002a0039855f800e617e600398560800e616920039850e800e60ce2003985c4800e61d6a003984ed800e60c7a0039857f800e61bfa003981dd800e6110e00398442829aa005f00010017c004c005f08270017c003c005f08050017c20c4005f08010017c0c24005f0a1f0017c3a14005f08e30017c37ac005f00350017c393c005f0ed10017c0adc005f092b0017c24cc005f09350017c21c4005f089f0017c1f9c005f0b630017c2c7c005f097f0017c0dd4005f0aa70017c065c005f01ad0017c370c005f04330017c00bc007300390034c15fc00d3057d0034c160c00d300e90034c133c00d305f30034c0d6c00d30b5f0034c269c00d306690034c23fc00d303270034c004400d303230034403a602fa00e98046803a60d2200e9857b83b52011b087b0046c24d4011b09330046c269c011b0e6f0046c0c9c011b048b0046c0c8c011b02990046c0094011b008b0247400e6137a00398194800e6064a0039849a800e612660039818f800e606c200398191800e6064e003981ae800e6132a003985be800e6071a00398267800e6096a00398484800e606720039819e800e6056a0039814d800e615da003982758314a005f08010017c1f74005f0c390017c2324005f08870017c16f4005f0ad50017c056413e1001384138004e1c16001384048004e005e001385d582c22001f00010007c3a14001f000f0009c073400270013001cc2644007308cf001cc227400730375001cc3b9c00730031001cc301c0073086b001cc379415c5001384188004e104e001384658004e0026003981ba800e6066200398495800e6132600398196800e6157e003985f9800e61bee00398010800e6064e0039872b800e6002200398191800e6063e057e8009c232c002701cd0009c20c4002708270009c3b9c0027085f0009c00c40027086b0009c309400270d750009c39dc00270e6d0009c0c0c002708250009c1f840027087f0009c19c400270ad50009c24cc0027082f0009c004c00730db5021a400c609820031800e800c606b6003181d0800c6096a00318353800c602260338800ec045c003b011b02884004e104e0013855f8004e1196001384188004e17e6001383388004e15360013842f8004e10d60013833e8004e1cda001381818004e15aa0013816d8004e1a6e001386a68004e13b6001383328004e171a0013834d8216a001f00010007c209c001f0e850007c003c002701970009c2c7c00270013000ec2274003b0021000ec007400630a170018c133c00630031001cc3934007307e10046400c6002600318742800c6000200318007800c6003a0031850b800c6071a0031825a800c6067600318267800c6105200318548800c6136a00318194800c6064a00318190800c6119a00318467800c6104e003180cb800c6163e0031844e800c6004200318592800c61322003180dc800c612e200318439800c60fb2003185ce800c610620031818f800c606c600318191800c60062003982ce800e6019a003981b3800e6007200e981ae803a6164e00e983a6803a6020e00e98086803a617aa00e981b0803a60fc600e98476803a6155a00e985a0803a608b200e98491803a6033200e980a7803a6154a00e9853d803a60e4200e98444803a61ca600e981ec803a603220a64801cc2e7400730363001cc0e34007304b5001cc0cec00730829001cc0c8400730827001cc065c00730b1f001cc0084007307e1001cc23d40073006b001cc207400730361001cc217c00730bd5001cc019c0073033d001cc3b5c007300f1001cc02e400730aab001cc021c0073001f0285400c6063e00318191800c6000200318007800c6173a00318009800c6136a00318194800c6064a003181b1800c61d0a0031800e800c6142e003181c6800c6096a0031819d800c6099e00318414800c6064200318466800c6119e00318413800c6032e0031858f800c6113a00318010800c6164a003184c8800c60372003184b8800c6100e003185d6800c600d6003181b0800c60b4e003181ae800c617aa00318033800c6052e00318086800c601aa0031806b800c609ca0031826d800c6143200318239800c606ce00318412800c6019a0031872c800c614a6003181bc800c601ee00318062800c61b5a00318283800c6006205c0800ec2334003b08cf000ec209c003b0197000ec2c7c003b089d000ec0084003b0b25000ec2644003b0375000ec06e4003b0971000ec0624003b0327000ec0c8c003b031f000ec1f0c003b057f000ec00e4003b048b000ec0234003b06c1000ec0d6c003b0b55000ec3834003b04b5000ec020c003b018f000ec007401d306db0074c033401d304890074c1cfc01d3027d0074c1d3401d3028d0074c394c01d304f90074c042401d305e50074c03a401f3005702d140336104600cd8412824e2011b08270046c065c011b0b1f0046c2274011b00210046c1b64011b06dd0046c3934011b00db0046c20940ce1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x698418801a6100200698184801a6005e0069844c801a6143e006980a5801a60b8a0069809e801a60f9e006985ba801a611ce0069801c801a6136a00698194801a6064a0069844e801a61c9600698467801a6119a006980cc801a61d0a0069818f801a606c20069859a801a60b4e00698191801a616f600698033801a6064e00698770801a61cf60069806a801a601e20069820f801a608d2006983a5801a6017201f4801cc00040073000f001cc20140073002f001cc227400730035001cc238c00730801001cc209c00730e4b001cc2264007308cf001cc2334007302f5001cc0bcc00730831001cc0c2400730199001cc287c00730189001cc3a1400730807001cc202400730d5b001cc39e40073) (ReplayFast.packedGroup 2 0x1d305830074c15fc01d309910074c0dd401d308730074c233c01d308cd0074c06e401d30a170074c2d4c01d303270074c2e5c01d303230074c2c8c01d304890074c123c01d3028b0074c193401d30d410074c1d5401d305f30074c0d6c01d309030074c09ac01d306690074c23fc0c3100698000801a6104e00698007801a6100a))))
def a11 : List (Nat × Nat) := [(7,0xfe078038015e02e), (9,0x7202bc132091), (14,0xe7e0fe07e02040e2061), (23,0x1e00e407002bc10002e), (24,0xdda0fe07e0380102071), (28,0x1e00e0057826410002e), (52,0x2e883f01e00e005d82bc10002e), (70,0x1ac01740a804282000e2061010007c03a019), (102,0x5b82bc13a091), (116,0x6b02e803f01f00e507002ec16c0af054027813008c04001c40a001d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3270080c0cb4020303310080c000402030a9b0080c239402030e010080c068402030e850080c3854020308070080c202402030bf50080c1f94020300390080c037c0203008b0080c03e40203038d0080c12d40203033b0080c222c020308290080c15f4020301c90080c0d94020303290080c125c020300fb0080c282c020301a70080c219402030f010080c3bec0203010b0080c0c0c02030ed90080c16bc020301b10266403ee0d2200fb82be803ee0afe00fb836e803ee01060e88807cc20a401f3057d007cc068401f30809007cc121c01f30327007cc0cb401f30331007cc062401f30333007cc26b401f300e9007cc0cbc01f30c11007cc2c6401f30329007cc127c01f30365007cc357c01f30da7007cc09ec01f30bd7007cc0a2c01f30951007cc02ec01f30401007cc035401f300dd007cc106c01f3081902d74037e10d600df80e48037e090e00df81938037e065a00df81988037e093200df818f8037e0b4e00df81b18037e06c200df81b28037e065200df824b8037e065e00df84dd8037e13ea00df85228037e066600df86088037e071a00df82678037e17aa00df825a8037e021a00df806b8037e067600df852c8037e09ca00df80758037e13aa00df803b8037e146e00df84808037e01be0420801cc000400730e01001cc068400730809001cc201c0073000f001cc121c00730327001cc38540073032d001cc0cc400730189001cc3a1400730d87001cc00e401f3057f007cc15f401f30ea3007cc022c01f30829007cc1b7401f300e9007cc0e3401f30e87007cc12d401f3010b007cc037401f3033b007cc25bc01f300eb007cc1f1401f30bd506d3403ae071a00eb825a803ae10d600eb80e4803ae06ca00eb8780803ae065200eb8405803ae13ea00eb868b8240201d306dd0074c20a401d3057f0074c3a8c01d3057d0074c068401d304870074c0c9c01d303330074c26ac01d3032f0074c0ca401d303650074c1f1401d30da70074c09ec01d30bd70074c01a401d30f210074c254401d300dd06a54022e031e008b83608379a00d309af0034c0ccc00d3057f0034c3a8c00d3057d0034c1b7400d30f210034c305400d30c330034c0cf4096900398435800e6039200398700800e60fca003980d0800e617ea00398404800e6100e0039824c800e6063e003982d3800e606c6003981b0800e606ca00398194800e6065e003984fa800e6148a00398199800e6071a0039826c800e6099e003985ea800e6096a00398086800e601aa00398078800e6067600398780800e6101600398480800e6017200398149800e60b2e0039828b800e6033200398241800e6005e00398250800e608e60039832d800e606ee05f08017c0b2c14e5000f80008003e1d0a000f84138003e001e002f8400800be005e003980e6800e6103a0039843f800e61b860039801c801a613220069844e801a61c96006981ba801a60d7e00698260801a6096a00698330801a606b60069808d801a6023a033e801cc209c00730805001cc20c400730801001cc0c24007300390034c0adc00d30b4d0034c238c00d30ae50034c258400d305bd01d9400e6106200398413800e6143a0039875a837f2005f000f0017c2004005f00010017c209c005f0a1f0017c0674005f08050017c20c4005f03090017c3a14005f002f001cc0bcc007302f5001cc2334007308cf001cc227400730899001cc392c007308e3001cc00d4007300390034c151c00d3008b0034c064c00d308690034c21fc00d30bd30034c033400d309390034c23b400d3081d0034c174c00d302cd0034c0b5400d301a30034c1a5c00d304410034c200c00d301ad0034c2cdc00d3017f0034c0aec00d302c10034c061400d303a50034c239c00d300690074c1d7c01d305830074c199401d303c30074c0fa401d304dd0074c070c01d301910074c03a401d7038d0075c133c01d704b50075c1b6401d703390075c320c067900e982bf803a6132200e981ba803a610e600e983e7803a6113a00e98467803a6119a00e980dc803a6142e00e985a9803a6157200e98193803a6069600e985cb803a6064600e98244803a60dda00e98247803a600ce00e98074803ae0be600eb8360803ae06b600eb8481803ae090200eb8334803ae070a00eb857b803ae11fe00eb82a0803ae115204648074c285c01d303270074c0c8c01d305830074c15fc01d309910074c06e401d306d90074c0e0401d300eb0074c0cf41299008b801c8022e0002008b80078022e100a008b80178022e113a008b801a8022e1002008b84138022e1c96008b84188022e0612008b850f8022e1d0a008b86e18022e01d2008b807c8022e0646008b818f8022e0afe008b836d8022e0afa008b8045803ee071a00fb8267803ee096a00fb819c803ee193a033c8045c0c8c0117031f0045c160c0117057d0045c2264011708cf0045c2644011707d90045c2334011702f50045c20c401170a170045c2d4c01170ab90045c122c011700110045c2e5c01170c410045c0a64011700250045c2f6401170b7f0045c3a7c0117063d0045c051c0117008b007dc124401f706c1007dc2e0401f70067007dc1e041d5d00f984da803e6065200f98192803e6064200f98402803e6113a00f9801a803e6100200f98413803e61c9600f9844c803e6037200f98193803e606ba00f9873d803e6152200f981c6803e6099e00f98484803e6096a00f98414803e60b3a00f9819c803e6067a00f9864d803e6056a00f98077803e601fa00f98299803e6190a00f98235803e60f1200f9826d803e60d2600f9807280f1a01d3000f0074c370c01d300390074c000401d308050074c00bc01d3089d0074c00d401d308010074c209c01d30e4b0074c1f3c01d308990074c233c01d308310074c0c2401d30a1f0074c072c01d30e850074c2dd401d307290074c052c01d303a70074c171401d3013d0074c195c01d302bd0074c065c01d309c90074c06b401d300690074c15f401d300e9007cc0e3401f304cf007cc12d401f30b67007cc32740679) (ReplayFast.packedGroup 3 0x6e1007cc211401f30495007cc298c01f300bb007cc0f6401f30561007cc188c01f30139007cc066401f3028b007cc199401f3002f0250400e600020039854d800e611ca00398700800e60fca003980d0800e617ea00398404800e6100e00398007800e6090e00398193800e61c2a00398196800e60662003980c4800e61d0a0039801c803e601be00f982be803e6011600f98414803e601f2010181c680406096a0101819d804061116010180808040e0f8a010386d38040e17aa010380868040e01ba010382d78040e1d0e010380d88040e10aa0103836e8040e1416010380d38040e10ca010382088040e0386010381528040e0ad6010382598040e1df60103852680d720203000f0080c121c0203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e5007cc068401f30bf5007cc202401f30807007cc126401f3031f007cc0d8c01f30361007cc0d9401f30329007cc0cbc01f309bb007cc291401f30333007cc32fc01f3038d007cc043401f300d7007cc12d401f3033b007cc0ce401f30f01007cc1c5401f300c5007cc0a7c01f3019d007cc151401f30185007cc272401f30181007cc049401f3) (ReplayFast.packedGroup 0 0x7cc2a6c01f308e5007cc380401f3))))
def a12 : List (Nat × Nat) := [(7,0x78038015e02e), (23,0x1ae0be05d82e016e0a6), (28,0x3f81fa0f007203801a809c04c821010002e), (52,0x1ac0cba5d00b003f81fa0e004f02701000710370184060029), (69,0x1abcba00f007002640c0030), (111,0x2e883f81fa0e407002e81700ae05602a014008003881b806002e), (116,0x1ac0ba00fe07e83801620ae04f0270100071037018405c010), (117,0x35897e42fc0fd07202e015c0a004001fc0e206403080c005c020), (124,0xba20fe07e03901a80bb057026412208404001c40dc02e), (125,0xd625d0070027813808003f81840a003b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf38000803ce11ca00f38007803ce090e00f38193803ce1c2a00f38196803ce066200f3824c803ce064200f38742803ce063e00f381b2803ce065200f38197803ce13ea00f38522803ce066600f38608803ce071a00f38267803ce096a00f3819d803ce023200f3809e803ce014a00f38053803ce021600f3806e803ce01fa00f38780803ce01e60139809f804e606c60139809c8050e0fda0143845f819ea027f000f009fc0c7c027f0365009fc0ca4027f032f009fc0ccc027f038d009fc12d4027f033b009fc3a14027f0a45009fc0ce4027f0a3f009fc26ec027f0353009fc133c027f0487009fc0c9c027f032d009fc0cc4027f09f5009fc3044027f07dd009fc3854027f0499009fc0004027f013f00a1c0d84028707e300a1c261c028702c900a1c1c5c028703e100a1c262c0287016700a1c19dc1089013f80d0804fe0666013f826c804fe009e013f82d6804fe0a5e013f805f804fe0926013f81a3804fe025a0512809cc003c0273031f009cc0d9402730329009cc0cbc02730333009cc0e34027304b5009cc0cec02730e85009cc291402730339009cc28fc027301a1009cc3c0402730499009cc0c84027304d7009cc15e4027304cf009cc136402730487009cc0c9c0273032d009cc0cc4027309f5009cc304402730a25009cc26ec027307dd009cc239c02730e15009cc000402730067009cc016c02730f05009cc0d8402730403009cc07dc0273068b009cc1f8c027301bb009cc3304027308eb009cc1284027303e1009cc281c027302cb009cc1cac02730543009cc071c0273053d009cc0ac4084100f3818f803ce06ca00f38194803ce065e00f38199803ce071a00f3825a803ce067600f38522803ce090e00f38193803ce065a00f38198803ce13ea00f38608803ce093200f38190803ce099e00f3808c803ce027a00f38085803ce1e0200f3806e803ce01e60139807c804e6027e013981b1804e6028201398546804e60272036080a0c1f8c028305e300a0c0b240283071700a0c277402830169032f404e606ca01398194804e6065e01398199804e6099e013981c6804e6096a0139819d804e601f201398522804e6090e01398193804e6065a01398198804e613ea01398608804e6027a0139806e804e6009e013982d6804e6037e0138809fc0cbc027f0333009fc0e34027f04b5009fc1364027f0a45009fc26ec027f07dd009fc239c027f0a9b009fc2394027f0067009fc016c027f0361009fc100c027f07e3009fc06ec027f0d75009fc0cf4027f00b7009fc02d4027f0ccb009fc1254027f053d009fc0f2c027f02e5009fc0ba4027f0849009fc24ec027f0a8b009fc2724027f02d1009fc1714027f02c5009fc0b0c02b5013d8197804f60666013d8267804f61482013d87438079202730365009cc0ca40273032f009cc0ccc0273038d009cc12d40273033b009cc042c02730f01009cc04e4027b085f06ba404e606ca01398194804e6065e01398199804e6071a0139825a804e6067601398085804e61e0201398077804e60dca0139815d804e60fda01398267804e613ea013983ee804e6191e0139819e804e60a2e01398241804e605c20139821d804e60272013d8169804f605ae013d8443804f60752013d81f6804f6025a03c4809cc0d9402730329009cc0cbc02730333009cc0e34027304b5009cc1f74027308eb009cc04e4027b04a1009ec021c027b0aab009ec025403d5013983ee804e611ce01398017804e6159e013980a0804e602ea0662808cc065c02330ad102ce403e606ca00f98194803e6065e00f98199803e6071a00f9825a803e6148a00f984fa803e6137600f9868b803e6067a00f9842f803e61aea00f98602803e602160f008079c0cbc01e703330079c0e3401e704b50079c291401e709f50079c26ec01e703210079c068401e708670079c1f3401e70ad10079c0d8c01e7059d0079c32fc01e70d170079c037401e70c05019e400e600020039854d800e611ca00398007800e6090e00398193800e61c2a00398196800e60662003980c4800e61d0a003980c7800e6101200398700800e617ea003980d0800e60fca0039801c803ce01f200f38081803ce0afa00f38045803ce105200f3808c803ce071a00f3826a803ce0ade00f3825a803ce067600f3819c803ce054200f3804e803ce027200f383e2803ce1b4e00f38062803ce1b5a00f385ea803ce030a00f3842b803ce000e00f3806a803ce01ba00f3807f803ce139200f38746803ce0b3200f38256803ce07a200f380c0803ce162e00f38079804f60732023a809cc20a402730365009cc0ca402730497009cc28fc027300fb009cc043402730f010505404661052011982be8046603420119847280466090e0119819380466065a011981988046603120119819980466135a01198197804661822011981948046606ca011983e2804661b4e0119813d8046617ae011984a8804660176011982008046601aa0119806e804660b5e0119840c8046608360119814580466093e0119857880466162e0119836e80402020704990081c0c7c020705a70081c0d8c020703610081c0d94020703290081c125c0207032f0081c2914020702970081c0ccc0207038d0081c133c02070bd50081c12d4020700d70081c03fc0207033b0081c0ce4020704e50081c03dc020700c50081c2864020704250081c0a0c0be100f9801c803e6000200f9854d803e611ca00f98700803e60fca00f980d0803e617ea00f98007803e6090e00f98193803e61c2a00f98196803e6066200f980c4803e61d0a00f986c3803e601f2010382be8040e0116010382bf8040e10520103836e8040e0202010381c68040e09b2010387468040e096a0103806e8040e0672010381ff8040e0a8201038062808aa020308290080c0684020304870080c0c9c0203032d0080c0cc4020303330080c0cbc020303290080c0d94020307c50080c369c0203027b0080c2f5c020309510080c02ec020304010080c037402030be10080c30cc0203009d0080c0ce40969) (ReplayFast.packedGroup 3 0x69809c801a6066600698197801a60652006981b2801a6090e00698193801a6065a00698198801a6135a00698608801a60b9e006982c1801a611ce0069809f801a60922006980348050e091e014383f18050e0bc6014381648050e0e2e014384228050e02d2065e8034c0ccc00d308290034c0cb400d303310034c3c8400d30d310034c01a40287095100a1c03741525013f8199804fe065e013f8194804fe06ca013f8243804fe064e013f84d5804fe0b9e013f8414804fe0b06013f82be804fe1dba013f82ac804fe1a9e013f8247804fe12a2013f83f1804fe11a2013f8399804fe0126013f8051804fe067a013f836a804fe1aea013f84fe8127a02730189009cc219c02730ad10074403ce0072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99824380266064e009984d48026610520099836d802660afe009982be802660b060099813c8026600ce0099802d80266053a009982ac80266091e009984a88026611a2009980498026601460099806e802660daa0099820180266093e009980dd802661106009985038026607ca009980c1802661782009985df8026601320564809fc1fb415a1) (ReplayFast.packedGroup 0 0x99819980266065e009981948026606ca))))
def a13 : List (Nat × Nat) := [(28,0x1fc0f007203801a809c04c821010002e), (52,0x35817401fc0fd07203801a80bb05702781380980488210100071037018406002e), (76,0x6b02e802c015c09e04e026012208404001c40dc06102f00c405c02d), (121,0x17441fc0f007203801a80bb04e021010002e), (124,0x2fc83f41c80b005702000fe07103080c005c020), (128,0x1ac01fc0fc07002c415c08003881b80c202e010007c03a010), (129,0x5d107f03f01c00d005d02b81580a8050024411c08003881b806002e), (140,0x2e9035017609c04c02100c2021), (156,0x6b02e803f81fa0e006a02ec1620ae04e024410808003881b80c202e), (158,0x32f85801c00ae04e026010007f02f014005c020), (159,0xd405d827c122084), (160,0x32f83f41c80bb05802b4152091)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d8197801b60146006d8194801b606ca006d8068801b60132006d8248801b60286006d8247801b60ede006d85d9801b60592006d803680406093e01018229804060c9a01018146804060b8a010180bf813da01a30c8d0068c037401a309ab0068c20a401a303ff0068c100401a301bb0068c033c01a304910068c050c01a3014b02474033e018a00cf819c8353a00d308290034c121c00d303270034c062400d301a10034c1f3400d307e50034c040400d3038d0034c136400d30cdb0034c12d400d300dd0034c0ce400d303ff0034c150400d300c501154008e01e6002380008008e027e002382bf8008e1d460023801c8008e0db6002382be8008e0b060023813c8008e0fba002380078008e090e002381938008e1c2a002381968008e0662002380c48008e1d0a002380348008e099e002383608008e04b2002381998008e065e002381948008e06ca002380a68008e029e002380688008e046e002387198008e025a002380df8008e02d60023833c8008e108a002380118033e091e00cf80b48052a004704870011c0c9c004704cf0011c26bc004709a90011c09e4004705ad0011c033c004700d30011c1d14004700230093404b6090e012d8193804b6065a012d8198804b606ea012d81ad804b6096a012d8267804b61352012d83ee804b60dca012d80aa804b602fe012d81c2804b60046012d8093804b6020a012d80ab804b611d6012d8169804b605ae012d8223804b60752012d81f6804b602ee012d809680f1202af048700abc0c9c02af04cf00abc26ac02af032d00abc0cc402af01a700abc1f7c02af0bfd01204049e090e012781938049e099e012784d48049e15ee012784d68049e065a012781988049e1bf6012782f68049e034e012781208049e104608ea8068c133c01a303330068c0cbc01a303290068c0d9401a304870068c0c9c01a309a90068c2bdc01a309ad0068c26bc01a307dd0068c239c01a3032d0068c0cc401a3019f0068c019c01a3005b0068c0a7401a3048f0068c1f8c01a301270068c100c01a300d100abc034c02af0dfb00abc069c02af008700abc1dc402af024100abc094c02af0be300abc0b2c02af046f00abc0e9c02af019100abc0b1402b5012782438049e064e012781968049e0662012781ba8049e06b60127825a8049e0be6012783348049e099e012784d58049e1536012784728049e0376012780a38049e04aa0127805b8049e016a012781278049e0a7a012784628049e024e015785da8055e112a015785f18055e0c86015781e58055e19ca0157817c8055e05c6085a80a7c0624029f048700a7c0c9c029f04cf00a7c0ccc029f032f00a7c0ca4029f036500a7c0534029f014f00abc08dc02af015700acc123c02b3047700acc38a404a9015782438055e064e015782678055e13520157857b8055e065a015781988055e0be6015783348055e135a015781ba8055e06b6015780cd8055e132e015787138055e01a60157812a8055e1bf60157842f8055e034e0d7480a7c0624029f048700a7c0c9c029f04cf00a7c0ccc029f032f00a7c0ca4029f036500a7c0534029f09a900a7c2bdc029f032d00a7c0cc4029f05f300a7c19a4029f09ad00a7c0dd4029f035b00a7c1f74029f08e700a7c067c029f09e300a7c0344029f00cf00a7c034c029f00d700a7c37ec029f078b00a7c069c029f008700a7c123c029f024100a7c1f8c029f02cb00a7c1dc4029f07b500a7c2f8c029f040d00a7c0e9c029f019100a7c0b1402b5014d80d0805360f8a014d86d3805361a8a014d869d8254200d3013f0034c15fc00d30ea30034c1b6c00d305830034c15f400d308e50034c121c00d303270034c20a400d301450034c029400d300a30034c029c00d3010b0034c037400d300b10034c02cc00d300ef0034c01a4029b038d00a6c1a44029b04b500a6c0cec029b013900a6c03e4029b014d00a7c001c029f049100a7c053c02af048f00abc1f8c02af05e300abc0b2402af090700abc113c0cbd014f81c68053e096a014f84148053e027e014f836d8053e0b06014f82be8053e009e014f81488053e0c0a014f82d68053e037e014f80aa8053e1a2a014f80a78055e1306032880aac072402ab08e500aac0cf402ab090100aac217c02ab030300aac3b6402ab0d7500aac0fc402ab084500aac055c11e1014f83488053e0db6014f82bf8053e0afa014f82c18053e04f2014f83ee8053e19e6014f83568053e012a014f83b08053e093e014f863d8053e0fbe0d048003c20a4000f02790003c016c000f029d0003c100c000f01bb0003c051c000f033d0003c0a54000f00950003c1d84000f03fb0003c2f04000f0af90003c001c07f1014d81c680536096a014d8200805360376014d80a3805361b3a014d86e4805360922014d82478052e0fc6071680a3c0724028f0e7700a3c3b64028f090d00a3c280c028f02e70519403e6071a00f9825a803e60d2200f9826c803e6105200f9836d803e60afa00f982c1803e604f200f981b2803e601f2014781948051e1376014785128051e1e2e014785108051e067a0147814a8051e012a014783b08051e1a2a014781fd8051e0a72014784c18051e167a0147845282be2027304d9009cc0e3402730829009cc0624027301a1009cc219c0273096f009cc03ac027307c5009cc1bac1b4d00eb81b2803ae01d601398194804e61046013987528128200d304870034c0c9c00d3013f0034c1b6c00d3057f0034c3a8c00d308290034c051400d305830034c0ccc00d301390034c01a4028f032f00a3c0ca4028f036500a3c0264028f049100a3c050c028f048f00a3c1f8c028f05e300a3c0b24028f090700a3c113c0cbd014585db830820287029100a1c26b4028709a900a1c20a40287057f00a1c15f40287027900a1c0cb40287033100a1c028c028700dd00a1c1814028705ad00a1c2544028701bf00a1c224c028707d500a1c1b940287073100a1c17ac0287017f00a1c09dc028706a100a1c008c0287047d00a1c1d14028704fd00a1c1bdc06dd) (ReplayFast.packedGroup 3 0x232804cc0cb401330331004cc1b04013304cf004cc26a401330af7004cc26b4013309ab004cc2f0c0133010506014023e0fc6008f82678023e0fba008f84738023e11d6008f83b88023e07c2008f84228023e17c6008f84c58023e074e008f81688023e058a008f81618056a00d3013f0034c15fc00d30ea30034c1b6c00d3057d0034c160c00d302790034c239400d304870034c0c9c00d308290034c01a4011f006d0047c0e34011f0cdb0047c12d4011f00a50047c028c011f03390047c1d1c011f04230047c2ef4011f06a10047c0614011f09c90047c0604011f03e50047c2154011f008f0259401b60db6006d82c1801b60afa006d8243801b6064e006d80c4801b60666006d84d4801b6191a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2387428008e0fba002380798008e0afa002382c18008e027e002382bf8008e0db6002387518008e0046006980348023e099e008f83608023e04b2008f812b8023e0666008f81978023e0652008f81b28023e029a008f804c8023e034e008f80438023e0482008f84118023e11d6008f83b88023e1c66008f81298023e046e008f8047803461a8a) (ReplayFast.packedGroup 1 0x23801c8008e00020023854d8008e001e002382438008e064e0023870a8008e065a002381988008e0312))))
def a14 : List (Nat × Nat) := [(3,0x3b59974ba05540b804702300fd072035016009104702000e206e030817806202d010007c03a019), (17,0x1fc0f007203801a80bb04e021010002e), (54,0xd605d007e03801760b00570278138098048821010007103701840bc02e), (76,0xcba5d0072038013808003f81f40c005e01f008003e019), (103,0x32e83f01c008003881b40c805001800b4040019), (117,0x35897e4aa817e07e839015c0a004202000fe07103701900c205e01800b804001f), (124,0x35897e4ba01780a7053023c11c08c03f41c80b0057027813809804202000fe07103701840bc02e), (156,0x1ac4aa817e0b803f41c80b1057024410808003f81c40dc06102f00b804001f), (162,0x32e97402c00fd070027813008003081780a0020), (163,0x76b07e83e41d00e406a02c012208e), (165,0xe805d82b4152091), (166,0x3581974bf00e005882000e206e0100074032010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6982fb801a60f8e00698660801a60fda057e801cc121c00730327001cc26940073038d001cc12d400730c25001cc0ce40073085f001cc26c400730329001cc0d940073031f001cc1a44007304cf001cc20a40073083f001cc213c00730be5001cc210400730843001cc06240073018f001cc202400730baf001cc0edc0073048f001cc0604007306cf001cc00e400d30cdf0034c3a3400d307c30034c2c5c00d30bd50034c019c00d305f70034c035400d3004b0236400e61012003985d7800e6091e003984d2800e602160039806e800e618ea003985ea800e6034e0039847781242004709a50011c0c7c004706910011c15f4004708290011c0e34004704b50011c13640047083f0011c213c00470abb0011c2f94004701af0011c23940047033d0011c008c00730583001cc173c00730b9b001cc09e400730753001cc0a5400730095001cc0294007300a3001cc02c4007300ef001cc1d8400730539001cc152c00730d15001cc0634007302af001cc0c5400730c4f001cc14f4007308a1001cc181400730a8b02474008e134a002381c68008e096a0023819e8008e1052002384278008e107e002381968008e0662002380c48008e1012002385d78008e16f2002382478008e00460039806e800e61912003982d7800e60f8600398048800e61a820c4e8011c269400470b930011c16b400470bd50011c0684004701bf0011c1b940921000780078001e090e000781938001e1c2a000780008001e0312000787428001e15360007801c8001e00460007803b8001e0afa000782c18001e00d2000780038023e011e009982678026604b2009981238026604ae0099819980266135e0099814c80266065e009981948026606ca009980a680266013200b38109802ce0fda00b38715802ce13ce00b38724802ce046e00b380c2836b2013304cf004cc26b40133032d004cc0cc40133094b004cc020c0131008f854d8023e00ee008f80348023e000e008f82be8023e0b06008f813c8023e11ca008f82438023e064e008f84148023e011e00b381c6802ce0d2200b3866d802ce096a00b38052802ce014600b380598034601fa00d1819d80346067200d1846f80346111600d1864e80346054200d1804e8034609da00d1830880346067a00d1821380346030a00d180c88034610be00d181a180346139200d1815d8034601a200e983f6803a6117e00e98578803a615e600e9858a803a6123e00e984f3803a6072200e9821b803a605d200e98432803a60fd200e9817580f4a01a306910068c15f401a308df0068c09e401a302a10068c027401a304270068c0e1401a306110068c222c01a308290068c0c9c01a3057f0068c03ec01a30a210068c2ef401a3035d0068c34ac01a305df04c14023e04f2008f82438023e064e008f81968023e0662008f81998023e1352008f84d68023e011e00d1819780346182200d183f68034606ba00d18646803460afe00d1805280346014e00d18012803460c2200d18130803460a060f0a8034c121c00d303270034c0cb400d303310034c0dd400d30b9d0034c1b6c00d305cf0034c08dc00d30af10034c2bcc00d304cf0034c17cc00d306c10034c0d6c00d302470034c0a5c00d302410034c08cc00d306690034c019c00d307ad04f14001e00ee000782c18001e0afa000782438001e064e000780c48001e000e00698267801a604b200698123801a6066600698197801a60652006981b2801a6029a00698034803460fda00d187158034615e200d18724803461cee00d1811b803460eea00d18033836f200d304cf0034c0ccc00d3032f0034c0ca400d304870034c0c9c00d309ad0034c0cb400d303310034c252c00d309a90034c1b0400d3057f0034c2d8400d300830034c187400d30e930034c06d400d300a70034c041400d30bed0034c103c00d302550034c071c11850007803b8001e0b06000782be8001e090e000781938001e0312000784148001e000e006983f6801a6011e006981c6801a619b60069825a801a601ba0069819d801a6111600698034803461c9200d185ea803460f8a00d185468124200d303650034c01a4092d008f82438023e064e008f80c48023e0666008f81978023e0652008f81b28023e029a008f87248023e151a008f876e81242000f08290003c01dc000f05830003c15f4000f0a9b0003c2394000f04870003c0c9c000f057f0003c3a8c000f01450003c0294000f00a30003c029c000f010b0003c0374000f00b10003c02cc000f00ef0003c023c000f038d0003c1364000f06910003c12d4000f033b0003c03ec000f01390003c0d74000f00f90003c3c5c000f09bb0003c3a94000f02490003c08ec000f0ef90003c0254000f05390003c001c01a30f090068c124401a30d0301184023e0afe008f82be8023e04f2008f82438023e064e008f80c48023e0666008f84d48023e01d2008f81978023e0652008f81ae8023e06ca008f83008023e0d4a008f81d18023e12a2008f80c28023e0c0a008f80498023e178a008f82478023e0302008f84918023e07ca008f80c182efa00ef0a9b003bc121c00ef0327003bc0cb400ef0331003bc0c7c00ef0365003bc0ca400ef0497003bc0cbc00ef09f5003bc291400ef0333003bc304400ef038d003bc133c00ef04b5003bc0cec00ef008f003bc04f400ef00a5003bc042c00ef00fd003bc01a400ef0cd1003bc296400ef0339003bc01dc01a3007f0068c128401a30af10068c07dc01a30d2702db4023e063e008f81b28023e0652008f81978023e0666008f826c8023e071a008f85228023e0932008f81908023e173a008f82ce8023e0dbe008f81b18023e15e2008f85798023e052e008f82508023e06c2008f80338023e0f5a0bd48034c21ac00d301c90034c0d9400d303290034c0cbc00d303330034c0e3400d304b50034c27d400d300a50034c042c00d30cd10034c296400d30f010034c01dc00d3007f0034c108400d304a10034c208c00d30af10034c23ac00d301eb0034c07dc00d309010034c03840de5) (ReplayFast.packedGroup 3 0x3290025c0d940097031f0025c1a440097038d0025c12d40097083f0025c213c00970be50025c2104009708430025c201c00970baf0025c0edc00970b190025c123c009706cf0025c17dc0097004b03414008e090e002381938008e134a002384d88008e0652002381b28008e063e002383488008e0afa002381c68008e096a0023819d8008e099e002384148008e09b20023841f8008e109e0023855d8008e17ca002381968008e0662002380d78008e18220023816f8008e11ca002383ee8008e00460069842f801a6184a0069819c801a60072006982c1801a60b9e0069813c801a60ea6006983a3801a6014e00698085801a601ba006980c8801a618ea00698606801a6153a006980d3801a60342))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69819d801a6136200698194801a606ca0069818f801a610520069826c801a6107e00698427801a61576006980d7801a610d600698612801a6067a00698025801a60b06006982e7801a61736006983a9801a6012a006980d0801a6021600698077801a60a72006985c7801a6097e05f68025c1fb4009704870025c0c9c009709a50025c26c40097) (ReplayFast.packedGroup 0 0x6983f6801a6090e00698193801a6134a006981c6801a6096a))))
def a15 : List (Nat × Nat) := [(3,0xfe07803901c00d404e021010002e), (17,0xfe07203801aa0bb057027012208404001c40dc02e), (28,0xf9070035415c099048823810007f03881b805c01d), (37,0xfe07c035415c09f04c824411c06e030817807602e), (52,0x7f03f41c80d5057027c13809104702000e206e030817807602e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f838a800fe1b5a003f80ce800fe04ea003f80c2800fe0cba003f81de800fe0b8a003f809081e3a003f031f000fc0e34003f04b5000fc0cec003f0499000fc0d84003f0829000fc0d8c003f0bd5000fc0434003f0f01000fc0d94003f0329000fc27d4003f00f1000fc0374003f05a7000fc0264003f0d3b000fc3bbc003f0983000fc1254003f003f000fc007c016306af0058c3b64016302150058c03840d65009981b2802660652009981c680266096a0099819d80266093200998190802660a160099804c802c6104600b1842f802c603e200b1804383bea01330365004cc0ca4013309f5004cc0e34013304b5004cc20a40133080b004cc240401330723004cc0a4c013300b9004cc128401330517004cc165c01330483004cc0664005d0091841480246090e0091819380246065a00918198802460666009184d680246065e00918608802460652009181b280246063e00918724802460922009182c18024604f60091869d8024612a2009180638024611fa0091806e802460aba00918448802460a6e0091814b8024606ba009185b6802460db2009180a28323200330001000cc001c0033087f000cc21a40033000f000cc121c00330327000cc385400330e85000cc063c00330807000cc2a8c00330b21000cc0684003300190048c17241bcd0019843480066100e001985518006616360019843f800661642001983f28006613b6001980d08006615360019816380066031e00198472800660312001984148006600d2001981c68006609b20019825a800660676001984458006600ee001980478006600320091819c8024601220099872480266092200998375802661ba20099814f80266018a0099807f802661cca009986d6802660ce2009980c28026605b6009984bd802660382009980da80df2012303650048c0ca4012304970048c28fc0123010d0048c334401230f01058640066071a0019825a8006609b20019843480066100e001985518006616360019843f800661642001983f28006613b6001980d0800661536001981638006611ca001980c4800660bf6001986f280066108a0019819e80066024a0019849880066189200198310800660362001982bf800660ce20019816d8006603820019800c802461c9200918248802460dd600918149802460172009180788105a0033038d000cc12d40033033b000cc0d94003300190048c3bec0651008f806f8040a00ef038d003bc12d400ef04d9003bc21fc00ef0807003bc21a400ef0aa3003bc2c8400ef01a1003bc2a6c00ef02c7003bc239400ef044b003bc1b8400ef05c5003bc235400ef08b1003bc272400ef01b1003bc04c400ef012b003bc199400ef0845003bc280400ef0137003bc399c00ef0339003bc137400ef033d003bc166c00ef00dd0689401a610520069843f801a6100e00698434801a6154600698590801a603420069854d801a6160a0069858d801a6090e00698193801a6065a006980c4801a6066600698197801a60652006981b2801a6063e00698724801a609220069813d801a60072006981ae801a6052e00698025801a6035600698320801a6130a006984c7801a60256006983dd801a60afe00698332801a614be006984bd801a60176006980c0801a6036a00698200801a601aa0069806e801a6083600698351801a60516006980d8801a6093e00698099829da00970a9b0025c2394009708450025c0d24009701250025c15b40097018504e4400e6105200398163800e6100e00398434800e6154600398472800e610fe003980c9800e60896003985b8800e60dc2003982e2800e611aa00398458800e61392003980d8800e6026200398095800e60cca003981a4800e6026e0039847e800e609ba0039806e800e6036a06a28003c003c000f04870003c0c9c000f0e150003c0cb4000f03310003c0004000f0e850003c001c007309bd001cc24cc00730935001cc269c00730ecf001cc2b6c00730329001cc2df40073038d001cc1364007304cf001cc0d9400730c11001cc12d40073031f001cc0cec0073057d001cc008c00730583001cc173c0073004b001cc1fb400730867001cc00e400d300fb01ae400e6137a00398194800e6090e00398193800e6134e00398767800e6169a003981b2800e6063e003982be800e619b600398053800e60d22003982e7800e602fa0039849a800e61266003985be800e616c2003982bf800e609f600398043800e6093e00398411800e6034e00398051800e60b06003981c6800e6096a003983f3800e6113e00398438800e60fba0039801c801a60672006983bb801a60ef20069819e801a6091e00698464801a60f0e006980b7823aa00970b4d0025c062400970b1f0025c3924009701a10771400e60392003983ee800e6090e00398193800e6134e00398767800e6169a003984de800e60652003981b2800e6063e003982be800e619b600398077800e6016200398053800e6014600398052800e60b9e003982c1800e60d22003981c6800e6096a0039849a800e61266003985be800e6113e00398438800e602fa003982bf800e616c20039827d800e6010e003980d3800e6093e00398411800e6059600398464800e611d6003982cf800e6038200398480800e61e4e0039823a800e61a2a0a868011c2d34004701890011c201c00470e0b0011c2024004708f70011c36ac004701a10011c1f14004701b10011c2eec004700dd02d74001e001e000782438001e064e0007870a8001e065a000781988001e0002000787428001e11ca000780038008e035e002384d88008e107e002384278008e134a002386088008e0652002381c68008e099e002381b28008e096a002384148008e063e0023819d8008e0afa00238011800e606ba0039807d800e600d20039819c800e601ee0039801c8012e0b06004b82e78012e0ea6004b82db8012e014a004b807e8349a00730487001cc0c9c007309a5001cc0e34007304b5001cc0cec007304cf001cc0cb400730331001cc06bc00730c11001cc00e40095) (ReplayFast.packedGroup 3 0x1f826c8007e10fe001f85908007e0f9a001f80d08007e1052001f84728007e0326001f82438007e064e001f80c48007e027e001f800f802660d22009982c18026616de0099836c80266007e009987248026609220099837580266199e0099806e83c52007f088b001fc0e34007f04b5001fc20a4007f0365001fc0ca4007f09bb001fc2904007f010b001fc0374007f00eb001fc28fc0671001f809f8007e11ce001f81c68007e096a001f819d8007e10fe001f85908007e0fca001f83e68007e0342001f854d8007e1052001f84728007e10d2001f824c8007e0642001f818f8007e06c6001f81b08007e06ca001f85ea8007e0652001f80868007e01ae001f85128007e1e02001f800f800fe053e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f5001fc00fc011f0af10047c245c011f06410047c1284011f01a70047c3c04011f04930047c09f4011f0e950047c042c0d5d003f82c1800fe0d22003f836c800fe007e057e803fc0e3400ff04b5003fc0cec00ff031f003fc023c00ff0365003fc208c00ff085f003fc0ca400ff0497003fc128400ff007f077d4007e071a001f825a8007e0676) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x583001fc1364007f038d001fc21fc007f0b21001fc0684007f0829001fc121c007f0327001fc0cb4007f0331001fc0d94007f0329001fc125c007f032f001fc26ec007f) (ReplayFast.packedGroup 0 0x7f))))))
def a16 : List (Nat × Nat) := [(3,0x3f81e00e4070027010002e), (12,0x7f03c01c80e004c821010002e), (15,0x1ac41fc0e406a02ec15c09d04c024410808003881b80c202e), (17,0xeac7032fc039013209104282000e206403081780a001d), (28,0x3581a1cba00de06802ec13a0990488210100071037018406002d), (31,0xd625f92e803901c00d405d02b813a098048821010007f03881b80c202e), (37,0x3581a1c1c80d4066026412208404001c40dc05001e00c005a024), (52,0x358039015c09d04c824410808003881b80c202e), (59,0x1ac41c80bb04e826412208404001c40bc050), (63,0x1ac4ba20fe07203801a80d005d02b81580a8050024411c08003881b806002e), (72,0xd600fe07203801a80ae056028013a09804702000e206e03080c005c010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb670025c0cf400970d130025c037400970c9b0025c1b74009703630025c374406c1001f80038007e160e001f83fa8007e0002001f854d8007e1cd6001f85b48007e0fee001f84728007e1c02001f80d08007e1ab6001f84048007e1d0a001f84148007e001e001f82438007e064e001f81968007e0662001f80c48007e0666001f84d58007e135a001f86cd8007e065e001f85cb8007e0652001f81b28007e063e001f86d58007e0922001f82be8007e0dba001f87318007e04f6001f814e8007e1a82001f825a8007e129a001f86188007e0096001f84a88007e01ba001f84628007e0e66001f84a280972000f000f0003c121c000f03270003c0cb4000f03310003c0dd4000f00010003c3a14000f0007000fc0734003f0ee7000fc00c4003f0c25000fc00dc003f09a7000fc2394003f001f001fc39cc007f0e6d001fc2ba41089003781c6800de099e0037825a800de022e033a800fc3a14003f000f000fc121c003f0327000fc0cb4003f0331000fc0dd4003f0007000fc3b9c003f085f000fc0734003f0031000fc3094003f086b000fc19f4003f0001000fc2bf4003f08eb000fc0c0c003f08e5000fc2a6c003f0e6d000fc2114003f091b000fc2ba4003f0019000fc007c006f04cf001bc0d6c006f016d001bc07f4006f024f001bc26ac006f0353001bc00dc007f003f002bc26dc00af04cd002bc1ea400af02e5002bc0b8400af085b002bc21b40879003f8267800fe0666003f8197800fe090e003f81ae800fe0652003f8193800fe135a003f8196800fe0662003f812c800fe1296003f82f9800fe0cd2003f84d4800fe0b92003f8181800fe032e003f83f6800fe10ce003f8109800fe16c2003f869b800fe004a003f830e800fe152e003f811b800fe036a003f803c800fe1456003f829580d1a006f04cf001bc0ccc006f032f001bc0ca4006f0365001bc0c7c006f0487001bc0c9c006f032d001bc0cc4006f09ad001bc0d2c006f01fd001bc05b4006f0279001bc04fc006f07df001bc05dc006f06db001bc084c006f0241001bc1204006f06a104fc4007e039a001f84728007e184a001f854d8007e1cda001f84228007e0032001f842f8007e10d6001f857e8007e11d6001f82438007e064e001f81968007e0662001f81ba8007e0312001f808b8007e0676001f80ff8007e04a2001f825a8007e10b2001f84268007e10a2001f81c68007e1282001f81a88007e0666001f81978007e0652001f81b28007e063e001f80f98007e0b9e001f80498007e003e0037801b800fe1cee003f8724800fe1dba07c4801bc092c006f01f3001bc0cec006f04b5001bc0e34006f0333001bc0cbc006f0329001bc0d94006f031f001bc121c006f0327001bc0cb4006f0331001bc18ec006f0501001bc0c0c006f086b001bc246c006f01c7001bc1fb4006f0867001bc15fc006f0b61001bc307c006f0d37001bc0094006f061d001bc01e4006f0239001bc06d4006f038f001bc28ac006f005701a24007e096a001f81c68007e0666001f81978007e0652001f81b28007e063e001f82438007e064e001f81968007e0662001f809f8007e0fbe001f82bf8007e183e001f824f8007e006e0514800cc2ba400330303000cc21ac0033091b000cc309400330db906da4001e001e000782438001e064e0007870a8001e065a000781988001e0002000787428001e000e001984348006610fe0019800c8007e137a001f84998007e126a001f85a68007e113e001f83f38007e134e001f87678007e0f2a001f86ed8007e163e001f81948007e16fa001f81c68007e09b2001f82678007e036a001f85b28007e0342001f83e68007e0fca001f81b28007e1822001f82478007e063e001f82488007e0dd6001f82c18007e01ba055c800cc000400330007000cc21fc00330193000cc003c00330487000cc0c9c00330e15000cc0cb400330331000cc0dd400330e85000cc239400330019000fc007c007f04cf001fc17cc007f035b001fc0964007f05c9001fc05b4007f0333001fc2694007f09af001fc19a4007f04b5001fc0cbc007f0a9b001fc2c84007f0329001fc0684007f07cd001fc1f94007f0365001fc08dc007f048f001fc0c7c007f09e3001fc0a44007f027b001fc34ec007f00f1001fc093c007f0951001fc031c007f0d3f001fc1ebc007f0ed9001fc091c007f0255001fc36f4007f0b6f001fc02e4007f0d3d001fc021c007f0597001fc0a14007f0241001fc0664007f0415001fc070c17cd001f843f8007e10d2001f82438007e064e001f80c48007e1052001f800f800fe1362003f841c800fe1082003f841f800fe109e003f84d2800fe148e003f848a800fe124e003f8194800fe1542003f85f2800fe071a003f826c800fe030a003f8094800fe0322003f81b2800fe096a003f818f800fe0922003f819d800fe0d22003f81a1800fe007e008f85c48023e06ba008f814b8023e00aa008f804780246171e009180d08024600fe0da68047c26c4011f04870047c0d74011f03270047c20fc011f084f0047c2aec011f03290047c2694011f01af0047c17dc011f06530047c1dd4011f05c30047c04241569007f8375801fe04f6007f806b81072007f031f001fc160c007f0841001fc20e4007f0aa1001fc1244007f083f001fc213c007f0be5001fc2694007f0829001fc2394007f087f001fc064c007f09d7001fc2dbc007f06d9001fc2884007f0cd5001fc3b4c007f048f001fc069c11d9001f84148007e11ca001f843f8007e090e001f81938007e0312001f854d8007e1642001f80d08007e0f9a001f83f28007e0122001f81c68007e09b2001f825a8007e0676001f84458007e003e003f803f800fe0b06003f801f8023e1c92008f82488023e0dd6008f813d8023e021a008f806b8023e01ba008f82ae8023e10a6008f80478026615e20099848b802660c82009980d380266082200998207802660556009982598026614ae0099807380266047600998594808fa011f05830047c20a4011f06d90047c3c54199d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b83f28012e13b6004b80d08012e1012004b84038012e1d0a004b84148012e1cd6004b84718012e11b2004b80078012e090e004b81938012e065a004b81988012e0312004b81998012e1356004b84d68012e1b36004b81978012e172e004b81948012e06ba004b81b28012e063e004b86d58012e0922004b82be8012e0dba004b813d8012e052e004b86a18012e06be004b81b48012e0692004b84a88012e062e004b84628012e14c6004b805d8012e10b6004b80258015e00ae008f83fa8023e11d2008f850d8023e0626008f84308023e0ce2008f83298023e093e008f818d8023e0516008f81b58023e06da008f818c8023e1a8e008f817b80eb200af0e85002bc20a400af0487002bc0c9c00af032d002bc0cc400af0001002bc374400af04b5002bc253400af0c31002bc1ccc00af00dd002bc251404b9004b84628012e090e004b81ae8012e0002004b86ad8012e0652004b81b28012e0922004b814b8012e0312004b84048012e1b56004b84038012e11c6004b846c8012e10d6004b84018012e1382004b84058012e0626004b83388012e0ca6004b824f8012e0cde004b818d8012e0516004b81d78012e1a8e004b81b58012e0632036c800fc0004003f0a9b000fc2394003f0e01000fc1f94003f01a1000fc001c003f0d5b000fc2024003f0e85000fc20a4003f0e6b000fc072c003f000f000fc1264003f0b07000fc1fdc003f0b69000fc1fd4003f001f0025c0e34009704d90025c12d40097) (ReplayFast.packedGroup 0 0x12e003e004b80038012e0002004b86ad8012e1536004b84728012e1c02))))
def a17 : List (Nat × Nat) := [(3,0xfe07803901c002e), (12,0x10007f03f41f20e4068033413208e), (15,0x3c01c80e006a02ec13809904202000c202e), (27,0x6b107f0380102071), (31,0x10007e83e41c80e006a027411c084), (37,0x1ac01e00e4070035013809904202000c202e), (63,0x7563818390100071037014007803001680a805200c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bd000fc0954003f0237000fc1ecc003f0349000fc2544003f0e25000fc18640465000d8003800360002000d854d800361cd6000d847180036001e000d824380036064e000d824c800360642000d8742800361052000d800f800360b3a000d80258003600da000d81c680036096a000d8006801360672004d80268013e0afa004f82c18013e0afe004f866d8013e193a004f804e8013e04f2004f85cc8013e014a004f819e8013e0e8e004f83038013e1436004f83508013e0ea2023a8026c1264009b03210026c135c009b05790026c0e34009b04b50026c1364009b0a9b0026c39ac009b059d0026c20a4009b08e30026c2364009b031f0026c0d94009b03290026c125c009b032f0026c26ec009b09f50026c23fc009b09090026c325c009b00a70026c0374009b0bcd0026c024c009b033d0026c23a4009b0a1b0026c069c009b04a10026c0134009f03890027c1a2c009f0cfd00fb40136034e004d80d08013601fa004d80558013601ba004d80528013609b2004d81c6801361052004d847280136013a004d8298801360e86004d825980136115e004d807680136009a004f81b08013e140a004f84468013e009e00958062802560186009581b1802561a5204928027c0a6c009f04030027c0df4009f02b30027c0a0c0aad004d802780136009a045e8049c20a4012709f50049c242401270c970049c03f4012700ef0049c13640127038d0049c26ec012708ff0049c0a6c012702b50049c1e7c01270cf70049c1c7401270c850049c13ac01270a370049c1a4c012703890049c1524012700e50049c260c012708a70049c16fc08bd000d854d800361cd6000d80258003600da000d81c680036096a000d824c800360642000d82ce80036086a000d84148003611ca000d824380036064e000d80e4800361006000d86ea8003615ca000d80d3800360ce2000d804780036067a000d80068024e0afa009383488024e0b06009382bf8024e18420093813c8024e012a009387448024e01460093828f808ea011f08030047c21ac011f08e30047c2394011f08d90047c217c011f03030047c39b4011f02db0047c2114011f091b0047c05c4011f01730047c198c011f06650047c2a3c011f0a0d0047c348c13b5000d87358003600da000d818f8003606ca000d81948003613ea000d8484800361376000d824b800361006000d8572800360942000d833880036071a000d825a800360392000d86ea80036034e000d824c800360642000d826b800360af2000d82ce80036067a000d877c80036011e000d866e80036014a000d806e80036015a000d8077800360126000d81b0800360fc6000d84fa8003619ba000d8077800361df2000d80d0800361376000d84018003615ca000d826c80036071a000d8006802660bc6009981648026617620099848380266089e009980e080266073e053c8049c0a640127038d0049c12d40127033d0049c1364012708ff0049c09f4012708290049c013c012705ad0049c1b34012706d70049c13a4012702890325400361df2000d81b18003600ce000d800680d82011f0a250047c1264011f03210047c1674011f04870047c0c9c011f032d0047c0cc4011f03890047c1a2c011f01f70047c0254011f0af7065040036052e000d877c8003600b6000d80d08003609b2000d81c6800361376000d847f8003613ea000d8414800361cd6000d866e8003601ba000d8054800360e4a000d820180036092a000d84c180036016a000d834980036184e000d80068023e0d5605b48036c126400db03210036c167400db08290036c238c00db04870036c0c9c00db032d0036c0cc400db03750036c130400db06610036c0ccc00db032f0036c0ca400db035d0036c0d9400db031f0036c15f400db05830036c15fc00db02990036c009400db02790036c310400db0b990036c16a400db07470036c159400db049f0036c026c00db07ff0036c2b9400db09730036c254400db0dd50036c200c00db0c210036c0cfc00db00b70036c024c00db04b50036c03bc00db02950036c1d8400db03c70036c0aa414fd004b824c8012e0642004b854d8012e1cd6004b82ce8012e0396004b85838012e16d2004b83fa8012e0096006d81c6801b6096a006d8554801b6067a006d80368023e193a057c8036c20a400db0b070036c1fd400db01cb0036c0e3400db04b50036c2aa400db0c9b0036c03f400db00ef0036c028c00db033d0036c0ad400db04d90036c1fdc00db04990036c0c7c00db03650036c0ca400db032f0036c26ec00db09f50036c325400db03530036c242400db01e50036c0a8400db009d0036c16c400db07390036c0df400db04930036c0d8c00db00bf0036c23cc068d004b824c8012e0642004b82ce8012e1052004b82438012e064e004b80c48012e0666004b84d58012e065e004b81948012e06ca004b818f8012e0afa004b82c18012e0afe004b86108012e1732004b80538012e0096006d80a6801b2009705830025c0cb4009703310025c225c0097094d0025c2f0c00970aa90025c1ddc0679001f87428007e1052001f80038007e0002001f854d8007e1cd6001f84728007e001e001f84048007e1ab6001f87008007e0342001f83f28007e003e004b80258023e071a008f826c8023e096a008f804780266067200998048802660afa009982bf802661d1a0099815080266013a0099806e8026601fa009982cc8026619620099868880266018a022a8048c0e34012304b50048c238c012304990048c0d8c012303610048c015c01230dd10048c23ec12e5008f81c68023e096a008f84148023e11b2008f82438023e064e008f80e48023e1382008f86ea8023e034e008f802b8023e15be008f82be8023e0d22008f836e8023e1732008f87448023e1d0e008f81ae8023e046a008f806e8023e13760cbe802bc136400af038d002bc126400af031f002bc0d8c00af0361002bc169c00af0365002bc128400af0329002bc125c00af09bb002bc32fc00af00d5002bc035c00af0473002bc139406f5) (ReplayFast.packedGroup 3 0x3b83fa823aa003f083d000fc20e4003f099d000fc1f74003f0841000fc210c003f0001000fc3a14003f0807000fc2024003f0d5b000fc2ebc003f03b7000fc35dc003f0491000fc3944003f048f000fc04bc003f01a106e840036000e000d8007800360002000d854d800361cd6000d80068007e0b92001f80fe8007e0426001f87068007e003e003b8583800ee15ca003b8123800ee18820240800fc3a14003f0001000fc0624003f000f000fc121c003f0327000fc1724003f0e0d000fc00ec003f032d000fc0cc4003f05f3000fc19a4003f0375000fc0d6c003f04cf000fc26ac003f08ff000fc0ccc003f032f000fc0ca4003f0365000fc0534003f0279000fc072c003f07f5000fc38cc003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x807001dc202400770d5b001dc2ebc007703b7001dc124400770e51001dc123c00770181001dc0cf400770067001dc09ec00770bd5001dc0a4c007700b9001dc03540835001f818f8007e0afa001f81c68007e096a001f841e8007e1072001f80e58007e0002001f83ee8007e0fee001f85ad8007e003e003b82e7800ee193a003b819e800ee10be) (ReplayFast.packedGroup 0 0x77038d001dc12d400770841001dc210c00770001001dc3a140077))))
def a18 : List (Nat × Nat) := [(6,0x7803901c00d404e021010002e), (15,0x1ac4bf00ff078035417609c04702000c202e), (29,0xd625f807f83c01aa09904001b80a002e), (43,0x35897441c80ba05b02b81580a804001c406002e), (71,0x1fe0fd07c83901c00d40590250122084), (72,0xd625d107f83f01c80d406802e815c0ac054028012208e04001c406002e), (73,0x358997cb5009c04c02000fa0790388184076020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d808e80136009e004d825a80136071a004d8199801361352004d84d580136135a004d8197801361282004d81948013606ba004d81b280136063e004d8724801360922004d8542801360db2004c8027c0ce4009f003f019e40136093e004d803e8013604f6004d824380136064e004d8196801360662004d83de8013616c2004d831a8013600be004d83be8013609ca04bc800fc0004003f000d000fc21fc003f0869000fc001c003f000f000fc121c003f0327000fc3a14003f001f0026c26c4009b08390026c2104009b083f0026c213c009b09a50026c291c009b03290026c2a84009b0be50026c2aec009b038d0026c1364009b04cf0026c0614009b01290026c0d94009b08ff0026c20a4009b031f0026c1244009b06910026c0d0c009b004d0027c2e24009f035d0027c1ff4009f02970027c0154009f08ed0027c2464009f0067003f401361082004d841c801361542004d86eb801361362004d81948013606ca004d818f801360b06004d824880136090e004d819380136134a004d842780136107e004d843f801360fee004d86388013611ea004d836c8013619aa0918800fc0004003f000d000fc21fc003f0869000fc2394003f0007000fc2364003f01cb000fc003c003f0487000fc0c9c003f032d000fc0cc4003f0375000fc3a14003f08e3000fc2a6c003f0df7000fc0684003f07cd000fc1f94003f003b000fc007c009b016d0026c133c009b05f30026c0d6c009b05c90026c08dc009b02330026c26ac009b06690026c12d4009b0beb0026c0a44009b08ff0026c34ec009b09510026c031c009b0d3f0026c1ebc009b0b5901234007e0002001f80038007e11b2001f80068007e11c6001f801d8007e11ca001f86fb8007e0fca001f83e68007e0342001f854d8007e1626001f843f8007e0326001f80078007e090e001f81938007e0932001f80c48007e1d0a001f800f80136071a004d825a80136009a004f8027801b6150a006d8348801b60b06006d836c801b61732006d802b801b60fea006d8474801b6007e006d80d3801b60672006d8034801b606ca006d8194801b61376006d867e801b601a60bcc8034c1f9400d301a10034c239400d301890034c33340f890057836c8015e071a0057825a8015e0342005782438015e064e0057819e8015e199e0057877c8015e0f8a0057819480d92009f00570027c27040121004d81c680136096a004d826c801361052004d843f8013610d2004d846c801360396004d85838013616b2004d83fa80136067a004d86898013601ba004d864d801360db2004d81b1801361c6e0360801dc2a6c0077087f001dc21a4007708e5001dc0b1c00770e69001dc211400770931001dc2a7c0077088f001dc216c007702f1001dc0bb409b9001f87428007e1052001f80008007e11ca001f80068007e1bee001f80d08007e1536001f80038007e1626001f843f8007e11b2001f80078007e090e001f81938007e0312001f81998007e1352001f84d58007e065e001f81948007e06ca001f818f8007e1c92001f83e28007e150a001f85cc8007e003e003b81ae800ee052e003b801d801360b06004d836c801361a9e004d86d780136034e004d83fc801360ffe004d824f801360c9a004d802580136067a004d801f801360672004d864680136014e004d80548013618ee004d82188013600ea07148025c20a4009700b902ee400ee0312003b8472800ee1bee003b8199800ee065e003b8194800ee06ca003b83e2800ee10fe003b8724800ee090e003b8193800ee1356003b80d0800ee1536003b8196800ee0662003b86f0800ee00d2003b8734800ee129a003b81a4800ee067a003b8063834e2003f0001000fc0624003f08e5000fc0034003f0df7000fc003c003f0333000fc0cbc003f0329000fc0d94003f07c5000fc21fc003f0e49000fc0c7c003f0487000fc0c9c003f09ab000fc3a14003f0829000fc0684003f0a9b000fc001c003f0b13000fc238c003f08d9000fc0cb4003f0331000fc2c1c003f08d7000fc1fd4003f0dd1000fc2534003f0c31000fc01a4003f00dd000fc1b641841000d800380036001e000d824380036064e000d8000800361d0a000d80068007e003e003b84d2800ee071a003b8267800ee096a003b808d800ee023a003b819c800ee184a033c800fc0734003f0a9b000fc2c1c003f0ae5000fc39ac003f001f001dc1724007701fd001dc084c00770247001dc090400770c4107064007e039a001f85838007e15ca001f83388007e11c6001f84728007e11b2001f808d8007e023a001f800f800ee071a003b825a800ee16ae003b819c800ee067a003b8435800ee0606003b842f800ee1cda003b8047800ee15aa003b86ef810d2003f0829000fc2a6c003f0e6b000fc2b94003f0b07000fc238c003f08e5000fc2364003f0487000fc0c9c003f032d000fc0cc4003f0189000fc0ccc003f09a9000fc0cbc003f0329000fc0d74003f0653000fc0d94003f049f000fc0c7c003f057d000fc15fc003f06dd000fc2e64003f0c41000fc01f4003f0583000fc2024003f0d5b000fc358c003f0dab000fc1244003f01a1000fc09ec003f0d43000fc0d24003f0a63000fc216c003f0a6f000fc007c0077066f001dc140c00770229001dc31a40077057b001dc017c00770073001dc0c74007704e103d54007e04f6001f803e8007e067a001f81138007e0f7a001f82bd8007e18d2001f818e8007e00be001f80398007e09c207aa8006c0004001b08e50006c001c001b000f0006c121c001b03270006c3a14001b000d000fc06bc003f09b1000fc20fc003f084f000fc2694003f0329000fc2f94003f0abb000fc0e34003f04d9000fc133c003f0365000fc23fc003f04b5000fc20a4003f0927000fc0c7c003f057d000fc007c0077035d001dc00ec009705830025c173c009702790025c1d3c009705a90025c0294009700a70025c12cc00970cd30025c134c009707ed0025c1fcc009707fd0025c0ec4009705f70025c0644009709c10025c18440671) (ReplayFast.packedGroup 3 0xd800780036090e000d8193800360002000d874280036001a001f800f80136009a005f841c8017e1082005f84d28017e1542005f866b8133a009b087f0026c21a4009b01cd0026c26fc009b09d30026c2394009b08d90026c121c009b03270026c0cb4009b03310026c0dd4009b01890026c238c009b0b130026c37dc009b0b070026c00ec009b01a10026c1f34009b004d002fc133c00bf05f3002fc0d6c00bf05c9002fc084c00bf0237002fc08cc00bf0241002fc091c00bf09ab002fc19a400bf04b5002fc01f400bf0297002fc09f400bf08ff002fc1eb400bf0db3002fc36c4009d004d80e680136160e004d85898013610d2004d84df80136090e004d819380136065a004d8198801360236))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x23849a8008e1266002385be8008e134e002382678008e12120023826c8008e071a0023856d8008e1d9e002385a68008e0046004d82e78013619b6004d82c180136014a004d80518013604f2004d800f8013615ca004d858380136093e004d81ae80136085206f2800fc0e34003f04b5000fc072c003f07f5000fc2aa4003f0c9d019e40036000e) (ReplayFast.packedGroup 0 0x8e137a002381948008e06ca0023818f8008e0afa002382438008e064e))))
def a19 : List (Nat × Nat) := [(6,0xf0072038010802e), (15,0x6b12e804041fe098040018404001d), (17,0x1fe0e407002b813809104282000e202e), (29,0x7703901bc0d404e8264122084), (37,0x8003c81c40c205e0148080032016), (39,0xed610007203801a809d04702100f8078), (43,0x1ac4ba00f805882b813c098038818405c010), (52,0xd6265d2fc03f01dc0e406a02c413c09104201c40c201c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b5003fc0cec00ff0339003fc01fc010706910041c15f401070e470041c2c4401070e450041c0cf401070e410041c38fc01070e3d0041c36a40107032901b2401fe0932007f840a801fe1022007f818f801fe06c6007f81b0801fe06ca007f8033801fe0652007f83e08374200fb0487003ec0c9c00fb0333003ec0cbc00fb0329003ec0d9400fb031f003ec392400fb0491003ec015c0af900738585801ce0cc2007380e6801ce1622007383d3801ce0a220073808a80cfa00af027b002bc019c00af0bd7002bc34ec12a1004b84858012e0046004b82438012e064e004b840a8012e1022004b80db8012e0312004b80c78012e1aae004b86e68012e15ea004b86a98012e1c1a004b80d08012e0fca004b83de8012e0a02004b82e88012e0b96004b82818012e067a004b83db8012e1ba2004b814f8012e018a004b86d28012e11ca004b87728373a004708150011c2044004708270011c20c4004708cb0011c004c00470b1f0011c318c004705d30011c39fc00470abf0011c2fcc004709750011c069c004701af0011c26c40047083f0011c213c00470b890011c0734004708130011c21740047000d0011c269400470be50011c2aec0047038d0011c12d40047033b0011c0ce400470c010011c04140047010f0011c04440047000f0011c0c7c0047057d0011c1b6c1989000f81c68003e096a000f819e8003e056a000f81948003e0646000f81b38003e06ba000f83cf8192a001b03270006c0044001b03230006c0c7c0afd000780008001e0312000787428001e001e000782438001e064e0007800380036136a000d846680036119e000d844e800361132000d850b800361522000d81948003611ca000d81c680036099e000d81b280036096a000d848480036063e000d80068008e10d20023843f8008e0046004b85898012e00be004b82c18012e0db2004b80398012e093e004b83268012e00ea004b819e8012e00ae004b86bb8012e0fc6004b808e8012e00960918803ac1fd4180d00738411801ce137e007386bb801ce0fea0056802fc21fc00bf0869002fc227400bf08cf002fc233400bf02c7002fc036c00bf005f0039c19c400e706e30039c270400e70aa5059b4017e058e005f84038017e10fe005f84348017e0fee005f82258017e11d6005f83708017e0fea069c8011c26d4004703290011c0d940047031f0011c121c004703270011c2a4400470a170011c133c004709090011c20a4004701b90011c0e34004704d90011c23fc004704b50011c22640047089d0011c233c004708cd0011c0624004700370011c0cec00470023002fc160c00bf005f0039c0d7400e7006d0039c2bc400e707750039c127c00e705c30039c042c00e7010d0039c1d4c00e707c30039c2f5400e70da70039c123c00e707e30607401b60b06006d85f2801b60afe006d8510801b60db2006d804183b4a00bf09b5002fc0ca400bf0365002fc0c7c00bf0023002fc160c00bf0487002fc0c9c00bf0a17002fc0e3400bf04b5002fc0cec00bf0037002fc003400bf087f002fc21a400bf0193002fc133c00bf0829002fc06e400bf04d9002fc23fc00bf0899002fc239400bf08cd002fc233c00bf0be5002fc227400bf013f002fc2dbc00bf0a21002fc1b6400bf0ed3002fc069c00bf0087002fc23b400bf049f002fc246400bf0823002fc3bc400bf01a103e34008e090e002381938008e142e002381c68008e096a0023819d8008e006e002380068008e10fe002384348008e136a002381948008e06ca0023818f8008e1522002382678008e1212002384148008e03720023826c8008e11fe002382b78008e09ae0023826a8008e1132002384728008e113a002380c48008e031e0023858d8008e01b6002386d58008e09220023813d8008e17aa002380338008e021a0023806b8008e0046005f81ae8017e0ce2005f82728017e162e005f850c8017e0106005f84698017e06e60e528011c064c004703650011c0c7c00470b6f0011c2bbc0047049f0011c021c0b85000d84da800360652000d81b280036063e000d80dc80036090e000d819380036142e000d81c68003609b2000d847f80036096a000d8267800361132000d844e80036119e000d8466800360afa000d80068008e169e0023819c8008e0236002380118017e0b9e005f800f8017e1922005f859780cf2004704cf0011c0e34004704b50011c0ce40047011b0011c0c7c004708290011c0624004708090011c356c0047015f0011c36ac004704910011c15fc00470bd50011c03741d19000d84da800360652000d81b280036063e000d82be80036090e000d8193800361522000d850b80036099e000d8484800361052000d80dc80036071a000d826c8003611fe000d825a800361132000d844e800360312000d801b800360676000d80068008e06ba0023807d8008e0fda002385788008e0eea0023824f8008e0ca6002383a68008e020e002380848008e0216002382168008e19b6002382d78008e1b560023814582ada001b04870006c0c9c001b0a170006c0e34001b04b50006c0cec001b00370006c26d4001b03290006c0d94001b031f0006c15f4001b06910006c2a44001b04cf0006c2424001b08290006c06e4001b04d90006c23fc001b08cd0006c233c001b0be50006c2264001b089d0006c0624001b07dd0006c04fc001b057f0006c1b74001b0e870006c029c001b00dd0006c3304001b0cd90006c127c001b01a70006c208c001b02cb0006c2ee4001b08090006c23bc001b0dab0006c1244001b006707764001e001e000782438001e064e000780008001e1d0a0007800380036001a0023815c8008e12660023849a8008e169a0023844f8008e0fa2002384d38008e11c6002381c68008e099e0023825a8008e009a002380118017e10d2005f843f8017e1bb6005f84708017e159a005f84018017e15c2005f85138017e0ffa03708026c0734009b011b0026c0474009b0ae50026c2c1c009b03390026c0cf4009b06710026c21ac009b03030026c217c15a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b8025801f602da007d803e801fe02fa007f84de801fe1266007f849a801fe10e2007f8685801fe134e007f858f801fe11b6007f8194801fe16fa007f81c6801fe0342007f83e6801fe0fca007f80c3801fe06ca007f825a801fe1232007f818f801fe0922007f819d801fe0d22007f82be801fe0afe007f836d801fe04f6007f8558801fe0f02007f8605801fe1d5e007f8043801fe06ba007f86c48127a00fb0e85003ec000400fb0007003ec008c00fb01b7003ec121c00fb0327003ec385400fb004b003ec05b400fb090b003ec0cb400fb0331003ec0dd400fb04c1003ec205400fb0811003ec062400fb08e5003ec383c00fb0b0b003ec38ec00fb0073003ec01f400ff038d003fc135c00ff) (ReplayFast.packedGroup 2 0xfb0487003ec0c9c00fb0001003ec001c00fb0811003ec06dc00fb0b4d003ec26c400fb09cd003ec269400fb0329003ec391c00fb0365003ec0c7c0d21004b87428012e0002004b80038012e0046004b82438012e064e004b870a8012e102a004b84088012e036e))))
def a20 : List (Nat × Nat) := [(3,0x3c01c002e), (6,0xcb80ba05b0278138098), (7,0x3589978bf217c0bc03e01740b604001f40e2064), (17,0x1fc0e407082bc122071), (37,0x1fc0f0072035013802e), (38,0x76b07f83901a80cc06402040e2061), (43,0x6b032e82000e206e01680a403a019), (47,0x1fe0e50700274132091), (54,0xd6265d2e8033019009e04c021010007f03701840a003b), (57,0x73f07f03901c20d40500210102071), (58,0xff07c83941c0098), (62,0x78035415c02e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e7002ac3ac400ab0e0f002ac06c400ab0491002ac015400b70869002dc30f400b709d3002dc058c00b70339002dc246400b70667002dc3ae406790055824880156063e00558472801560312005582be801560052005584f38015619ca005581d38015610b60055815d8015605ca030e8015c1a440057057f0015c28840c5d002980d0800a61b4e0029813d800a61a76002985eb80932004309910010c06e4004309710010c26d4004303290010c0c94004308990010c23940043089d0010c242c004308730010c1f3c004308cf0010c2334004308150010c2044004308270010c0084005303bf0014c279c005301810014c06140053005b0014c064c005308690014c30f4005300cd0014c115400530a7b0014c1af400530ea70014c047c005300290015c0e34005704b50015c3ac4005703390015c0cf40057002b002ac015400cf0d830033c115c00cf0613037640156071a0055825a80156067a005582c180156052a0055819d801560afe0055843c80156056a0055832680156010e00558278801560b2a00558342801560222005583498015604fe05288015c0d8c0057061301b0400a610220029840a800a6113200298472800a6104e002981df800a614f60029815e800a6023e00298434800a61d4e002984f3800a602520029835e800a6019a0029844e800a612160029861e800a60326002980c2800a6004200298439800a60f9e00298467800a6132200298466800a6142e002985a9800a6157200298193800a6069600298191800a609120029818f800a60dda00298247800a60afe002982c1800a600ce0029813d800a61ba20029825a800a616760029857b800a6068600298015800a6091600298358800a600520055802a801ee052e007b813e801ee0bce007b803d81072005700670015c2054005708110015c209c005709e70015c0614005707e10015c368400570c3f0015c2414005702d50015c07340057019d0015c12ac00570d3b0015c0d3c005704850015c22a40057002b003ec0d2400fb0465047e4016e102a005b84088016e104e005b84f38016e1132005b84728016e077e005b844e8016e0042005b84858016e10e6005b83e78016e1136005b84678016e1322005b84668016e136a005b80dc8016e05ea005b80c48016e00fa005b850b8016e1522005b85f28016e071a005b825a8016e0676005b87588016e1562005b803f8016e086a005b802d8020e0d22008382be8020e0afe008385108020e0b060083836d8020e01060091804880256012a009982e280266074e0099831b80266057e009983e5802661c32009984f68026610b6009987538026602a20099819e80266116e0099805c80266104600998593833e2012b038d004ac12d4012b02bb004ac0b14012b08f9004ac0e44012b08b5004ac2924012b0b27004ac32ac0671009183f080246116600918464802460c1a0091837780e9a010700830048c0e9c012302bb0048c0b14012308f90048c0e44012308b50048c36841d05008381918020e0652008383e58020e16ea008386c18020e1882035c802dc233400b70991002dc233c00b7089d002dc226400b7089b002dc1f3c00b70873002dc01f400b70a17002dc2a4400b7038d002dc12d400b7033b002dc2ac400b70eb1002dc008400b70827002dc26d400b70329002dc0c9400b708e5002dc1f6400b702f3002dc205400b70811002dc0c7c00b70323002dc020c00b70361002dc1f8c00b70bfb002dc173400b708b3002dc2d0400b70a49002dc2c0400b70367002dc2c9c00b70363002dc0d7400b70199002dc0ce400b7033d002dc366400b7005b039a4020e063e008384668020e1322008384678020e113a0083844c8020e1136008383e78020e10e60083803e8020e142e0083803f8020e1522008381c68020e096a0083819d8020e1562008387588020e102a008384088020e104e008384f38020e11ca008381df8020e0042008380dc8020e12e2008384858020e136a008381948020e05ea008380cd8020e07220083815d8020e057e008381d38020e0c6e0083842d8020e033e008383e58020e16ea008384f68020e1aca008387538020e1b06008380a88020e164e0083819e8020e16f6008380718020e187e0083805c8020e1026063e803fc0e3400ff04b5003fc26d400ff0329003fc0c9400ff0899003fc239400ff0815003fc204400ff01b7003fc063c00ff0d57003fc367c00ff0dcd003fc2fe400ff0e0d003fc1a4400ff0363003fc0d8400ff006706e8401f6102a007d8408801f6104e007d84f3801f611ca007d81df801f60042007d8193801f60646007d803e801fe086a007f8740801fe001a007f8411801fe104a007f85ec801fe145e007f856580e4200fb031f003ec205400fb0811003ec06dc00fb0189003ec063c00fb0d9f003ec373400fb0dab003ec383400fb0d55003ec1a3c00fb006706e84008e0002002380038008e102a002380db8008e0046007d84ec801f6152a007d83fd801f6026a007d8735801f6090e007d86c6801f61b16007d800d801f602da007d8025801f6137a007d8194801f606ba007d81b2801f6093e007d818f801f60082057e8025c1fec00970a950025c239400970be906c74008e0002002380038008e1022002387428008e0046004b82438012e064e004b870a8012e00fa004b84858012e0096007f8434801fe1a02007f861e801fe0342007f83e6801fe0fca007f803f8020e056e008384de8020e12660083849a8020e1a16008384d38020e1d9e0083877a8020e0f2a008385ed8020e0652008385be8020e1232008381c68020e09b2008380da8020e0946008381b28020e096a008382488020e06760083819c8020e01ea008380898020e018a008382a08020e01fe03d0803fc000400ff0e85003fc001c00ff0023003fc01f400ff004b003fc340400ff07e5003fc1f3400ff01a1003fc21a400ff090b003fc30f400ff0815003fc204400ff01b7003fc239400ff0be9003fc391c00ff085d003fc1ef400ff05cb003fc37440ba1) (ReplayFast.packedGroup 3 0x298243800a6064e002985f2800a60312002980d0800a61b4e0029802a800a200b707fd05644015604f600558148801560afa0055813c801560d22005581c680156096a005581938015611ca005582bf8015614420055836d801561312005583c0801561986005587578015606ba005583ee8015614ea0055857e8015610be0dd08010c001c004300230010c22740043090b0010c26d4004303290010c2264004308cf0010c2644004308cd0010c06e4004302f50010c0bcc004300010010c2054004308110010c06dc00430e850010c25c400430021002ac121c00ab0365002ac0f8c00ab0327002ac0c7c00ab0a17002ac1a4400ab038d002ac383400ab0e47002ac12d400ab018f002ac0ee400ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57d0014c15fc005309890014c121c005303270014c2f940053029d0014c00a400ab09e7002ac207400ab0185002ac069c005500298194800a606ca0029818f800a60afa) (ReplayFast.packedGroup 0 0x5583e28015609220055840e801560fee0e088014c0ca4005303650014c0c7c0053))))
def a21 : List (Nat × Nat) := [(16,0x3f81e002e), (17,0x3c01c802e), (20,0x35899782000ff07a03b01a00cc06402b814009e04e026012208403881b80b805802a00b805a019), (21,0x358974013c08402f017007c03c00e8064018004), (37,0xff0720384122084), (42,0x2fc04001fe0e50570280058010), (45,0x3fc1ba0d906a028013e091)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2583bd8009610d60025800c8009606060025848d80096038e002586dc8009606ba00258040800960092002581b180096004a005380fc8014e03a6005382fa8014e1a660053803181cf200930a3d00b24009605320025853480096000200258029800960c56002580eb80096172a002580128012600f2030a8004c164c0013032d0004c0cc4001303750004c0d6c001304df0004c29b4001303370004c143c001307010004c26b400130a230004c2f7c00130a690004c000400130bdd0004c0024009300490030c07e400c301d30030c17d400c300890030c30a400c30d6b0030c395400c30bb702fc4012609be0049819980126065e0049819480126064a004981b1801260b2600498196801260662004981ba8012606b60049853680126066e00498287801260e02004985118012617be00498534801260002004985ee8012600520049803380126182e004981b08012614e200498085801260016004980118012617220049872a801260dfe02208011c0004004701a70011c0214004700810011c086c00470e2f010e4002e0216000b82c98002e065a000b81988002e06ea000b81ad8002e09be000b85368002e066e000b82878002e0e02000b84d68002e0002000b85ee8002e0112000b86148002e1722000b872a8002e0dfe05fc8003c0c9c000f032d0003c0cc4000f07010003c09cc000f05930003c0dd4000f035b0003c137c000f0a6d0003c0cdc000f050f0003c1924000f08070003c0ccc000f032f0003c0ca4000f03250003c0004000f0bdd0003c2114000f00070005c07340017055b0005c1dec0017086b0005c0584001703030005c2cfc001703d50005c2b5c0017090d0005c11740017058f0005c070c001703550005c06ec001703610005c0f14001700490005c06cc001702e10005c1d5c001702ef0005c29fc001704430005c1b1c001708af0005c2dcc001703630005c11840017035d0005c01840017005302034001e065a0007826f8001e0692000784228001e0b26000781988001e06ea000781ad8001e14da0007819b8001e0a1e000784d68001e1446000785ef8001e14d2000780008001e17ba000780038002e03f2000b82fa8002e0112000b86148002e1ad6000b85db82ce2000f04df0003c0ccc000f032f0003c0ca4000f03250003c0cb4000f03490003c001c001703630005c1f2c001705930005c0cc4001703750005c0d6c001709ad0005c000400170bdd0005c251c00170a6d0005c0cdc0017050f0005c192400170a230005c2f7c001708070005c29a40017009b0005c0084001700290005c0c14001701a10005c002c00470cb50011c0194004700a50011c042c004700fd0011c0604004703610011c0b240047044f0011c1e8c004704c70011c06fc004706790011c189c00470d690111400160b2600058196800160662000581ba8001606b60005826f8001614da0005819b800160a1e00058324800161446000585ef80016066600058197800160652000581928001614d2000580008001617ba0005841980016106a00058011800160356000584a88001600b6000580048001606c6000584b68001606c2000580338001603f2000580e9800160bea00058044800161a660005803280016000a09128033c137c00cf05930033c000400cf00290033c305c00cf00650033c02841965005b82ad8016e1b7e077a8004c000400130009002dc018c00b7002900e9400260b2600098196800260662000981ba8002606b60009826f8002614da0009819b800260a1e000985118002617be00098534800260002000985ee800260012005b80fc8016e03a6005b82fa8016e0112005b869981cf2001304df0004c164c001300290004c305c00130009002dc028408cd0029826f800a614da0029819b800a60a1e002984d6800a6066600298197800a6065200298192800a6064200298534800a60b2600298000800a617ba0029837d800a603ae00298044800a618520c328011c20d4004705930011c0cb4004703310011c0dd40047035b0011c137c00470a6d0011c0cdc0047050f0011c1924004709ad0011c288c00470bdf0011c0ccc0047032f0011c0ca4004703250011c0c8400470a690011c000400470bdd0011c2114004703490011c1f6c004708470011c006c004700070011c0d8c004709e10011c0d84004700230014c0194005306fb0014c075c005301d30014c022400530c2906194008e09be002381998008e065e002381948008e064a002381908008e065a002381988008e06ea002383808008e0986002382bc8008e0b26002380008008e0042002380fc8008e03a6002381ab8008e01120c868010c164c0043032d0010c0cc4004303750010c0d6c004304df0010c26b4004303330010c0cbc004303290010c0c94004303210010c29a4004300010010c026c004306990010c0c14004306fb0010c075c0043008906144006e039a001b82ad8006e1cda077a8003c137c000f0a6d0003c0cdc000f050f0003c26b4000f03330003c0cbc000f03290003c0c94000f03210003c29a4000f05930003c0004000f0bdd0003c001c00370063000dc1bec003701d7000dc074c00370089000dc30a41865000782c98001e065a000781988001e06ea000781ad8001e09be000785368001e066e000782878001e135a000781998001e065e000781948001e064a000781908001e14d2000780008001e17ba000784a38001e0ad20007837d8001e03ae000780e98001e011200078614830ca00030e850000c0004000f01890003c001c003701b7000dc204400370815000dc008c003701b9000dc26d4003708cd000dc233c0037089d000dc22640037089b000dc1f3c00370329000dc242c00370021000dc2764003707fb000dc04d4003709ff000dc2bec00370487000dc0d940037001b0014c0e34005304d90014c06c4005301b50014c0c9c0053016d0014c12d4005308ff0014c2a440053005b0014c0154005300290033c21a400cf0cbb0033c30f400cf09d30033c0cf400cf03390033c3ae41231) (ReplayFast.packedGroup 2 0xdd90003c0594000f035d0003c18a40691000582c980016064e00058196800160662000581ba8001606b60005826f8001614da0005819b800160a1e0005832480016135a000585118001617be0005819980016065e0005819480016064a00058534800160002000585ee80016000a00078003800960356002584a8800960012002580e6800960ab6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57d0003c255c000f0d790003c0224000f0c610003c0684000f00630003c0194000f0e550003c18b4000f05f90003c2404000f04ff0003c35d4000f0dbb0003c08bc000f) (ReplayFast.packedGroup 0 0xf))))
def a22 : List (Nat × Nat) := [(0,0x1e002e), (2,0x18d4ba20fe07803901c00d404f027013209004201c004000e), (3,0x3b59d00e7e7023581abcd0e65e32e98d4ba055407f03c01c80d405c02b814209c04c82100fe07003701900c205e02a014005e02000c004401c004), (4,0x32e97441fc0f007203801a809e04e0240108080038012404000e), (5,0xcba16107f03c01c80e006a02c015a0a904001c00bc050010007c02200e), (13,0x1dace7e0fe07803901a80c904702040fe061), (16,0x32e83c01c00d404f024010007f03801b80bc04d018008003a00e), (17,0x3c01a80b005682a413c08403f81c007e01e), (20,0x65d07f03c01c00d404f0240100070010007402000e), (36,0x2000fd07c83c01c80cd056826411e084), (45,0x76b39f83f81e00ee072035019a09904702040fe061)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1943 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1943 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1943 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1943 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1943 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1943 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1943 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1943 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1943 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1943 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1943 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1943 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1943 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1943 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1943 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1943 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1943 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1943 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1943 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1943 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1943 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1943 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1943 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1943 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1943 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1943 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1943 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1943 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1943 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1943 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1943 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1943 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1943 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1943 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1943 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1943 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1943 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1943 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1943 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1943 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1943 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1943 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1943 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1943 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1943 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1943 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1943 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1943 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1943 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1943 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1943 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1943 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1943 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1943 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1943 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1943 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1943 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1943 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1943 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1943 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1943 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1943 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1943 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1943 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1943 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1943 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1943 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1943 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1943 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1943 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1943 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1943 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1943 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1943 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1943 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1943 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1943 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1943 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1943 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1943 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1943 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1943 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1943 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1943 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 16, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1943 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5392) : outRef i%2≠0 → outRef i/2<1943 ∧ newAt (outRef i/2)=i := by
  by_cases he0_42 : i<2688
  · by_cases he0_21 : i<1344
    · by_cases he0_10 : i<640
      · by_cases he0_5 : i<320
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
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_7 : i<448
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
      · by_cases he10_15 : i<960
        · by_cases he10_12 : i<768
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
        · by_cases he15_18 : i<1152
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
          · by_cases he18_19 : i<1216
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
    · by_cases he21_31 : i<1984
      · by_cases he21_26 : i<1664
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
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
          · by_cases he28_29 : i<1856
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
      · by_cases he31_36 : i<2304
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
        · by_cases he36_39 : i<2496
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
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
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
  · by_cases he42_63 : i<4032
    · by_cases he42_52 : i<3328
      · by_cases he42_47 : i<3008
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
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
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
      · by_cases he52_57 : i<3648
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
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
        · by_cases he57_60 : i<3840
          · by_cases he57_58 : i<3712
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
    · by_cases he63_74 : i<4736
      · by_cases he63_68 : i<4352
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
        · by_cases he68_71 : i<4544
          · by_cases he68_69 : i<4416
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
      · by_cases he74_79 : i<5056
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
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_82 : i<5248
          · by_cases he79_80 : i<5120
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5392 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5392 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5392 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5392 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5392 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5392 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5392 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5392 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5392 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5392 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5392 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5392 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5392 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5392 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5392 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5392 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5392 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5392 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5392 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5392 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5392 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5392 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5392 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<5392 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<5392 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<5392 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<5392 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<5392 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<5392 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<5392 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 23, newAt (1920+i.val)<5392 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1943) : newAt i<5392 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
