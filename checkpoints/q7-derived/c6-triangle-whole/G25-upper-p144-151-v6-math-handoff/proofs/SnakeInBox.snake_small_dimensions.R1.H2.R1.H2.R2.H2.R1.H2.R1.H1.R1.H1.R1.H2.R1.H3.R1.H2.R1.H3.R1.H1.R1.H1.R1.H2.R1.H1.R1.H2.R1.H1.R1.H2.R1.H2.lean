import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9ce6717246902524c496045492521dca74c9ce26fe9caa7159bf434f0d391a40d2d1a39c526fc0b09050071d04707141c441127139bee7129be8b8d0cf4b889be42b725701b925401b725301b60a683ea14501980c5450413f04fb0c3c3f90fd83f00fbc3050c002b90aac2a50a90182 else 0x9e347ac1e7c79e61587a21e847a71e9594e9dae73e9c6e70465a84f713cc528103c40e5fc440d5fb97ed10317ec61c5870615d7e80b197e55f902c55f7013b04e97f65fc01365fa57e79dea7739da675e9d3e73b9cba7199c04e12594d3d6556564c531cdb24c614f25788b679d9e74d) else (if page < 3 then 0x9f367889d9271e6839505543d5116b1e7c39eba7879db67639d4e7409c7670650299ab66a59aa4cb532a4cf99764cad34065e132c4d09275499127245ad177619daa145cdac09eb67869db27629cfe71c9c1599e667cdc43708dd867e5a1f331ccb93300cb862d8b1c2cb4b1b2c9d9f6 else 0x8c1dd4c752a2fc75262fb85361e47f4a11888cdfe584d61ca83660dd8691ed38699e4279061a178fe19d78f9d38837dd3574d20d574cdd32834a0d174c5f677d69f467b55ec47759d056a017696c6e7d19f3e7c69ec678a9de67709d5a7439c827095acd6b4690678957fd60c6889610)) else (if page < 6 then (if page < 5 then 0x974207381ca61597d590b967659c9655d53754a5b05ffd7fe6019805600e2695ed17c15eb97c35ebd7be5f1d7b15f017c2893a40a8902246939e249901a47f56bd5c256d15b08e6a1aa922549552b549f526244d816235e80923c480ee3fd811e34c8ee1f64796a3977962393795a38f else 0x5afd664510d4214d3527746ed17941850003c60dde3320b9e2cc897223bc7b314d04130d6c2ce074e57a95ee57f95f2580960a57d960658396166889b0a6be93fa50094324ff942e50e99d66b9999a49b924a49a996e4168fc26b68dce37d8dea5dc887a20d85e6178975e17f974e06e) else (if page < 7 then 0x28d0a3028bca2d28b09fe27c89f127c09e427509c52710850213884c212c83b20cc82320108031fe47ea1fa462a1880615183860d18145e817985d517505a5169058c1508541962d7da6d89b606d71b4d6d25b356cc5b1f6bf1aeb6b85ad66b21a866919a326899a1368019b06319869 else 0x4869216484d21247891e047351c747150e243690ba42e10ae425cf823df8f7d3d84f4d353cd4a3524d48351cd463508d413500d3f34f8d3d34e4d3834dcd3634d4d343484d1f3454d133418d0433d8ce43388cd63354c3c30ccc3130a8c253078c093000bfe2fc4bef2f1cbab28f8a35))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x62018506040fd03c8347062e81363918d16341888621d8866215884608159a5661594563d58c5619585561158255f557c55e557855dd57655d147551c946b51a94685199465519144b51294474b452cc4b292c84b0d2c14afd2bb4ad92b34ac92ad4aa92a94a492914a3d2824899224 else 0x417581b6b08ffa5fe97f95fe1ac32e6da202e69a1e686897167e896f67d48e95fdd7f55fd08550358cb2572d55d2c4515a5310b0753048ed3ffc8e159808e73fe48e63fe15572394ff750fd43c04a0fec3d74f443cd811504508d520c07f11f907e30cf83170c4c3060c0c2fe066c195) else (if page < 11 then 0x96a26aa9a6e1b286d267299c20eb96ee0ee996a5ba995a65482b65a696965a4995e6449901c5f88063cd93824cc859a36791e60928b7e0a6933e0a98b6a46582a22d9918645e72e609e796de4678b9e2b7875e1a753dd1f7469d0b740dcbb7271c8271d5d1171d9c686cb9b2346ddadc else 0x6d1973695596d793755c991dd4bb6d7db57a04a80ca012803a0027ff9ffa7fd9ff27fb9fea7f89fce7f19fba7eb9faa7e89f9e7e60a3c03d6d8567675fe104576c364856df2c9419f2d983e5db7374d80972e09333f4ea75c489ad4ee20bb614a6cb8e763a18e826b78c422dc96aa5a9)) else (if page < 14 then (if page < 13 then 0x7a1124649b6806371808b7829e0c77f66521f1cf23003c7dc1f44015007186b667199b60296905a3d68e50c543050bd3ce4f353cc6818fad3eb0fe93fa0fe752d92e248a50ff3b0cec23b055c521b086d23448d36cada746510c53294c4f96af9a9d67598a96c65ad96b6005a6131b40 else 0x910a5469521f077bedf1673f5d908c7a5bf7e0de9e8e9de0699d9cd0690025d66bc5dc02068105434ab660f8fc35481d1b81dd334178a123497961e498159128484bc45d58c06a32809719d1083151cea6491f357ca5b8f00dc63f6de2613643415879a1e9c7f5db3d497654b3d71689) else (if page < 15 then 0x68e168a12e8ea43a88fa53f143c309b826a0f2d546078d6805a0846e12193c34ee93bb11904b2132c209078836708c02290e3c1ee72c9cb07215f378f2a44692cdd8d82160cb08d9e7e79e268b737dd9292fe549970a0fc75e5a047bfdf278baa4470f5e29376d1d57757a2959102444 else 0x2da502454c8419734d48a5f34b1f830024585b50172234fa1297d53a0d94894923a42c8db819c7a25ca793e5f3078c82447c45d780b8016f9192575760e47373d1e0491c9dfc99b1dfa8335c0998fa0e53844a5d221c6d221a096d550812406806420d2432d3f21cfe0e48149180554b)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x10a478009a47be05707f02b8cf9ca039e3672d0070020c38d0e314a96a298d421a40a100e8810325197401c80820dca0883e688636ca28111941a8766d99c5102d9592cac9088a5028273599c236f528a65158aa48ad1016519a19571d4b84b9184e66f9085622988b66d62bc0e652c4 else 0x81a4f9d116c92e3eec1de06848890df047c227d0e81280b06458489e0c08fcc54415c164420f64e3013187d47281c582001a54257040e0766c5939c92c5a8b373e80a3e6c8646aec88107d421d672105941611b518d19ba62311d569c82921b3595d8aed39902b5a930a4582e60bd970) else (if page < 19 then 0x35f5fdb3a0d9c65a644286a49f391a29a90680c46a38ec3c90d8512b1d541e12e3c6e621e92441d2113a1c986d65910fb23ec431e447c6440cc5321542953811fcb43823de4c8c994ab065dc785d388f467ee0b58439b546c44581842c59a15a89b929122e62ee099c8499b0e5202207 else 0x757e42b58a845c89d9b3b9700a8c4a2e27867a891e6abd9551eaa6a621f414356c9cd4114e2c68b162b819c47c565419e87ff41b22cb01022a813375ced1bc75d84e54ce04ae12da07f051664c4705e9b19c844f01b00907fa14274e4026138e92eb3a096ab6a45006418812d7cf55a9)) else (if page < 22 then (if page < 21 then 0x6c6222904f1f889a5a2cf702cdb76d4815b21d13a531722b5926047a1b6425a52666a410c43904ca19c03884dbc2fe19733a59f793890ac5160d6a0314589f18d4978489ca5566d0d6c3154f333cd0ccb6dd5af389ae3f57cf223888b9bd50f1881b083c44c145470a18f8dbf840cb24 else 0x6f387e26f49bcd6da574878a97ce8bc167a671e55e11c567e59e186856f539f07d84be1178202779e46b2275672130a63f6524b0c40450016b448df64c618f64dca3a92d9e7d3f553223f69d42111e0917c522bf56f8fa28dfcf6d59a087f84941df011470472f657e3e8ca59830e516) else (if page < 23 then 0x7cc83202a495f85409b445649b0955d4d637230d5d696da609a644833b2131e1b5dc3e75f1ea01e15f0b1cbdc848b61b567291f066bddaf595960b85f422ef2ef9e722e8a63b25555c301618a876dd0fd38dcd65015dfe22674bbd26ecd3b29252d068fd2c66f3df967c15bcc6f42531 else 0x11484793804a5a38fc1da2b20756106c67b19ae0fb12c073c5680371085027a108086b19201a71b1df9c0a0c15a2b3548b226254084c4abc2af4312523c89045923c68da5c490698a786eedc2a11043785eedbeb8880af757c08841d5d771562205f2caa2c087162127e360605ef1336))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x2a8d44800ed5bf2ef149e6f9deae1ca5b176c5464c2c8c8f919942278421e3c3a6a09838d8e354e75943021d9e71bd0b72714054912dc7917d0a0cf650813f73bc02b00f0b4f08edfcb5974b0565e5ab8a01da4e9a69c294aa2317072dab2199c539110c4c302500ba2ab514b02f8450 else 0x3b1a1741b09444a0506be29f5e348b0cd823a786b82ca4c625d90bbf7a8c8651b45b4352b144637541a90634ae410a9666455856d2b80a99192e0b61129c4d2bb51494d713976e58c5d2ed021c64217b838e1f04890d5aa0e1995663207a41e8d47184e13627c482cf1ea496c67b4362) else (if page < 27 then 0x42387953b257fb8501ff770da4a06ef1c2e9475c48711e5c763cd912706991f711a32592119136f18eb570fdbc86f11c43710a2538fddc52713a3eb70f22357a4a2c28ee9bc39aba13d81e663d90da41a9065f158225c2198620ec9891b216c81b009a62261994241385ba25b98e6697 else 0x69f65686d6896b11edf4110584156e29d285d513854e18f017cd959e7299bb98235bac4d2dc2c518d5ac70bd3317c39bb664e1c916ea1c067bbde6524bdc056ee007b87740896aa93491349a6e4d31bb26ed2257844d5ad54c56b60d7d48e7321f250231bc77c2524e6298f0f6a5821b)) else (if page < 30 then (if page < 29 then 0x1c31904957c5e160d871884484406471e7f1e0db3a63d0d1d4e2591b5ac5f2b6f156a35a58fd26ec591a4e2839f52f9654759565b50261b84f9dd74730d5c063a98eb7cc5c456371c447d85941934e4ed37299c39619acb9fdc5c069c59bc3fd8a912cbe7f63e7837f4750ff326dccaf else 0x83a810013d04f67145d3d0abcc523f055b608b25642cc06af4dc192b64b9b2a196d0a61a80c9326e866815588626d4c76691396623c488dc5371d5069f9ff94e0e3a519bdc354da537a7e3cdc58d4d7cb23e06560b7d94831f43c20e2d8e88f3e05b8f457445e2178193f19305e16431) else (if page < 31 then 0x928559c56e91de87691cf2651425264d02672ddfd987da1fe8f421fd598cbbb87fd661148ddc11aa442e8710ddb5684ac2109907310b14db56ae128514421156e4735470073687dd06f4c9cad141d24291de242a35dcb9f0a5037307e41d40b480500c2c31f649899f52a17b652d6192 else 0xa05c45a7f60d0e017d454108cd0d14884bd36c0afb7a415a52ee4d8c5155665)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x530851229295db4739540532e47357b53f371a82001ae1936190845d106989f2f319052b586a55e35bdd6c5c4ad785936f032cae370ee6421b68db1111975212655b77a45bf27d0c4c362960e20ac97533ff46600131f1459ec51c1240da1260441762749ba288c7a45a98b295d24194 else 0xa112844a1128441652844a11145c21fe8442f28bb42ee54726dae2664a1c599a112844a1128440644b3605555b31269383a111471a112291a1123748e186ef10c284458e1759a1109b4191c25b1a6684495c5250a1128445d3684486ea4230b5d587000021313c42d8285d36e5332424) else (if page < 3 then 0xa112844a112844192684412e2844a112844a112844a112844a112844a112844a112844a1128446f254516cd68447cd5b715ed1c63a1117b0a112844a112844a11284407ae844643a844788d45e89a9bd2a112844a11191ea11284419a05dba112844a112844a1117aca11144f2c513a9 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a11284431a1a0ba112844a112844548e844a112844a112844a112844a112844a112844)) else (if page < 6 then (if page < 5 then 0x7762844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a1128445766844a112844a112844a112844a112844a112844a1128442ef1522a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a1111c9) else (if page < 7 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a1128446e82844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 11 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844)) else (if page < 14 then (if page < 13 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 15 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844517e844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 19 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844)) else (if page < 22 then (if page < 21 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 23 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 27 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844)) else (if page < 30 then (if page < 29 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844) else (if page < 31 then 0xa112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844a112844 else 0xa110bbaa112844a112844a112844a112844a112844a112844a112844a112844a112844)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9b847e6e1199b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016ee037013805f88104062029e204101880b6080c405e0119784a65e11f9784465a11d9684665a111d602f015802fb01780ac017ac05e02d015de02d015802fb01780b40572908cca4223a4052027004e701b80bc04fb80bc04e007ce037014809f7014809c00f780a404e007dc05e029013c7c2331f088c742331d088db01d807c0376c03e01b005db01d807403719088d900c805c0135c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805fe01900b801e8804401a009a20110078036780bc03e00fbc03e00f003de01f007802e780bc02200f9e01f008803ef00f804401ff008803c0174409a011006cd016804401b3403a011006da01d00880366807401a00bb402200d005c9014806401324052011004c900c804401348064022009c8044012007,0xaa40a8e0a780a1409b0094c091e08f008c20894087e08680852083c0826081007e207b50787075a072d0717070106d306a50678064a061d05f005c305ad05970581056b053d050f04e104cb049d046f0442041403e703ba038e03600332030402d702aa027c024e022101f501c70199016b013e011000e300b500870059002c0000) else (0x54428bc40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40a204f008e1028813c023c40c2051027d3c25f4f08fd3c2334f088ff037817c09f4e06701b80bc050027812801d4e06701b80bc050027811801d3c096047007ed026811401b7409a045006ed02e813408b4409a045006ed028813408b740a204d022cd025811401bb409a04b022eb02781340976c09e04d025f10348144093a40b2049022d10248114013a40a2049022d9028812408b2408e045004d9024811c08b8a0650228017140aa045002e281940aa045c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be8212da084a68211fa0847682119a084468008002080f807803801800830410204101ee0810407a031c102080fc0738204101f80f7f80fc076037fe04101f807ff810407e02ffe04101f80dff810407e03b9d02e80f403e01e00ec06401a9b84be6e129,0xae30acd0a9f0a710a430a1509e709b9098b095d092f0919090308ed08d708a9084507e107b307850757072906fb06cd069f06710643061505e705b9058b055d052f050104d304a504760447041803e903ba038b035c03460330031a030402ee02d802c202ac02960232020301d401a501760148011a00ec00be0090002c00160000)) else (if page < 3 then (0x1790b8de428379096de4233e40ee06902cff03b815c06ffc0ee06701bff03c81dc06ffc0f2077033dc42c3710a7dc428371097dc425b71094dc423f7108cdc4223c40d2051018c081c40d2051e206d0348147881bc0d2051fe06f02780bf7819c09e02ffe06f03380bff81bc0ce04fde06b02780bff81bc0d602ffe06f035813f881bc09e02ffe07103780bfe81c40da02dda06b02680b7881b40d602de206902480a7c81c40d2029f20710348127c81c40d2065f206903380a7c81c40d2067b0853ec2141b084bec212db0847ec2119b08447081740b2051c205f02c8147f817c09e01fbe05b027807ff81840be01ffe06102f815ff81840be05bfa06102e80770817409a01dc205d02a8076e816c09a01dc205d02d8137c8164092019f206102c806708164092019c205902b8067c81840b2057,0x9a1098b0975095f0949091b08ed08bf08910863084d08370821080b07f507df07c907b3079d076f0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04600432040403d603a80392037c03660350033a0324030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0x1ce0b7057829edc15e0a7043db82a414e087e705782a414f5e0a9053821edc15e0a9053f08304142099e1060828413b820a104e82470414209d04cf0830414209fc1050827c123820a104f82670414209f04eef827c136097df050827c12fbe0a104f826f7413a09b046ed82ec13e09bdb04f826c1177609f04d822f6c17609d04ddd827413608bbb04f82741373e09d04d822f5c16e097043eb82dc13e097d704f825c10f6e09f04b821f5c16e09904beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087ef06782bc11f9e0af04f823f3c13e091047e682b413a08dad04e824411b920a904c822664122089043c081f40f20618103f81c40830207f03c81c6fe179bf85c6fe161bf853efe141bf84defe12fbf84a6fe11fbf8466fe111fe06f02f80fff81dc0be03ffe077037817efa141fe07b02d80eff81ec0d603bfe07b035816ff81f40f603b,0xa8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a80279024a0234021e020801f201dc01c601b0019a0184016e0158012a00fc00ce00b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xf10708344193e20d10678247841a20cf048f883841a20cfe1068833c19bdc0de067832818c08e02776834419a0c5dd068833418bb20d106483179c1920c7043eb832418e087e706b832418fca0c504281175418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820a1020c041820b1020e082c4142041808304172041c105c8284083820b90588106020c105f81070417e0a1020e082fc162041c105f82e4083fe0c105f827ffc1820bf057e082fc15e09fc105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f01760b20550268075f60bb05982aeec1660ab04dff83dc17e0b7be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c0368083c41820b1f106082c4123e20c105882a7041620a9048f883041620adc105882b4123e20c105882bf041620af048e082c415e0a9c105882bc15bde0af055823fac1760ab045f582ec15e0abbb05782ac117d60bb05682aeec15a0ab045dd82bc15a0ab,0xd4c0d1d0cee0cbf0c900c610c0b0bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609af097f094f092008f008c1089208620833080407d507a607770748071906ea06bb068c065d060705b1055b050504d604a70478042203cc0376032002f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2fc07f7a03db3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200987003c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f9060c041fe0fd060ff83ec1ee0df8083fc1f60ef8083f41f60edfb075836c177fe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60ebf907a83a41b3fe0f707382dfe41ee0d705bfc83dc1ce0b7f907b839c1afe20ef06782bff41e20ed056fe83c41da0ebf90748324153f20f107482a7c41d20e7054f883a41ce0c9fd070837413bc20dd0668277e41b20c904cf08364192099f90708364193c20d906b8267841b20d7064f88344192091,0x9760961094c09370922090d08f808e308ce08b908a4088f087a08650850083b0826081107fc07e707d207bd07a8079307630733070306d306a306730643061305e305b305840554052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xe006702600c004e00c7c033013007802600633013007302600638019809803001300319c0cc04c0138098018cc05b026009803600c6702b813004e01700633015c09802600b8031900ae04c012005c018ce056026009c02c00c6702a013004e01400633813004e01180633013004c0118063e019c078027004f8019c060027004f80198060026004f3819804e026004ff017407c01d004f3816c04e01b004fc0158070016004f3813c04e00f004f3013c04c00f004f3813804e00e004f3813004e00c004f3013004c00c004ff81e009003f01c0021f00e004801e00c0010e006702400c004e00870033012006002600433819809002701300219c0c80480138090010ce05d024009c03a0086402e812004801d00433815c09002700b8021980ae048013005c010ce0480138046010cc0480130046010ae04f024005c01e00867024009c013008660240098013008714189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be881473409b92049,0xc6c0c230bda0b9e0b550b0c0ac30a7a0a3109e8099f0956091a08de08a20866082a07ee07b20776073a06fe06c20686064a060e05c5057c053304ea04a10458040f03c6037d033402f802bc0273023701fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1fc0e005601f80c002cf007002b00e00600167f033815807e02700b3f019c0ac03e01380599c0b6056013806c02cc805b02b00900360167f02b815807e01700b33815c0ac02700b8059900ae056012005c02ce006702a00c004e01467033015004e02600a3381740a802700e8051900ba0540120074028ce05b02a009c0360146702b815004e01700a38019c060027008f80198060026008f3819804e026008f3816c04e01b008fc0158070016008fc01c009e038018003df80ce04f01f009c01ef806702780f004e00f6702780e604e00f78033813c070027007b8019c09e030013803df80cc04f01f009801ef806602780f004c00f6602780e604c00f78033013c070026007b8019809e030013003d9c0cc04f013809801efc06402780f804800f7c032013c078024007bc019009e038012003dc00c804f018009001ece064027809c04800f66032013c04c024007b3817409e02700e803d900ba04f012007401ece05b027809c03600f6402d813c04801b007b3815c09e02700b803d900ae04f012005c01ece056027809c02c00f6702a013c04e014007b2015009e02400a003d9c09e027008c03d9809e026008c03de00e004e01c00c001cce04e01cc09c01ce006702700c004e00e70033013806002600733819809c02701300399c0c804e013809001cc805d027009003a00e6702d813804e01b00732016c09c02400d80399c0ae04e013805c01cc8057027009002e00e67027009c02300e67027813804e00f0073c01c00980380180031e00ce04c01c009c018,0x11b11168111f10d6108d10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d2e0cf20cb60c7a0c3e0bf50bac0b630b270ade0a950a4c0a0309c7097e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a50469042d03e403a8035f031602cd0284023b01f201a90160011700db009200490000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x13802400f7004801fc0120078a00d002c500480163005d801fa01cb7f81f80ce03f01f009df80e006701f00c004ef807003380f00600277e033819807c0270133e019c0cc03c01380999c0cc0398138099e00ce06601c009c04ce006703300c004e02667033019004e0260123f01f00ba03e01e0075f80ba03e01cc075e00ba03981c0075f80e005d01f00c003af007002e80e006001d7e033817407c02700ebe019c0ba03c01380759c0ba0398138075c00ce05d018009c03ae006602e80c004c01d67033017404e02600ebe01900ba03c0120075e00c805d01c009003ae006402e80c004801d67032017404e02400eb301900ba0260120075f00ce05b01e009c036e006702d80c004e01b70033016c06002600db381980b6027013006df00c805b01e0090036e006402d80c004801b67032016c04e02400db301900b6026012006dc00ba05b0180074036ce05d02d809c03a01b6402e816c04801d00dbc015c07303800bbe01c00ae03c018005dc00ae039818005de00e005701c00c002efe06702b80fc04e0177c033815c07802700bbc019c0ae038013805dc00ce057018009c02ef806602b80f004c01770033015c06002600bb381980ae027013005de00c805701c009002ece06402b809c04801766032015c04c02400bb801740ae03000e805d9c0ba057013807402ec805d02b809003a0176702d815c04e01b00bbf81f80ac03f01f0059f80f805601f00f002c,0x108510651046102810070fe60fd30fc20faa0f610f180ecf0e860e3d0e010db80d6f0d260cdd0ca10c650c1c0bd30b8a0b410b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a055e051504d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x69033809f4819c08fdc0d2067ca045012f503281176819408ba40ca045d6067be05b00dfb02f816ee816c037ec0ba05bbe05d02df702b805fb817c0af640ae017be05902bd50228057a815408b740aa045b2055022db009d100c8054026012008a0048203d00ec101e80efc81040730407201982039014f901c80df901b8066080e406fd402bd404b28057a80f7d00afa025e402bc8097d01ce6015cc04be80cfb01b80ce90128016d01480973011d60239c047d00a80172015002f4032015cc027b009dc0275009d601b005d600f005ec01e00bac01a00bd8034017e00d005ce00f003dc01e007,0x73b071a06f906d806b70696067506540640061f05fe05dd05bc059b057a05590538051704f604d504b40493047f0428040703e603c503a40383036203420321030d02f902e602d202bf02ac0299028602730260024d023a021a01fa01da01c701b401a10182016301440131011f010d00fb00db00bb009c007c005d003f001f0000)) else (if page < 11 then (0xe90728317ac1cfce0e5db065826f7c1b609bfb06f836fec1ba0dbd7063825fdc1ae0c7df06b825fdc1be0d7df06b831fdc1b20d7df06c835f5418a095f506a8317741aa0c5d906a83176c1afb60d5d706af203501980c806282130417a09dc105e82b70417a0bbf906082e704172099c105c82a7041720b7f405e02e01640a404a7a82969412bea0b9b904adc8297d416766095b3052dc82ceec16e0b3a9052821674132095cb055822f2c13608bab047822e6c11e08bab046822e6c11a08bc7053821e9c11e08797047821e9c1120878f044821f1414a085c504a82171411a085c504482162c10f1608587042fd03c81d7b81cf5812c057ec0da06b,0x7e007be07a9079407720750072e070c06ea06c806a6068406620640061e05fc05da05b805960581056c0557050e04ec04ca04a8048604640442042003d703c203ad03980383036e03590344032f031a02f802d602b402920270024e022c020a01e801c601a401820160013e011c00fa00d800b600a1008c00770056004200210000) else (0xed60f803c71419c040e28338181c50270103880bae200eb880b6e200dbb583f80fddac1f807ce7c717e046dbd60689d5c687d0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57f98049993045d8b84358683f98643f7fe07a3fb0f3ff41e6da4088004554043021000c0049d61000405f810007f03d01d809e03eb804f82741320960446e030413a09a04cdf810007f03e81b80bc03e01dc400e204d017808002200e0064001c20c105f02f0160099ee05d82c015e0a60474001fa0fa07c8370177dc0be05802bc14c08ee2839419bc507283273813c090047822810d6004001840b804f026808003fc50668327d01820bb05b8290129c5056027810a02c00f58010006102f01700a00208003841820be05e02e013e040f0064030414207002400780317004001c40d806802800c37817c0a004f826812dc50268127f41f20f5eb06582afec1d60abef07582afec1da0ebef073829f9418a0a5f50728317b41ca0c5,0xb280b030ae00abd0a9a0a840a6e0a580a420a1d09f809e009c809b0099809800968095009380920090808f008d808c008a808900878086008490832081b07f707b80793073c06f306b7065305ef0598054f050504bc04990476042d03c903a6035d031302bc025801f5019e01550132011000ee00cc00aa00880066004400220000))) else (if page < 14 then (if page < 13 then (0x18209d04d0264119d58e0617007202000e206e028012406002deac70307201c40da066016eec357eec361817c09e01faa8084027807c01e004da067033019608aea06d033019608ada05d027813608afe07c03dc1cc0d6e406a03301900b405602a00880251b03901a80cc0640117202d01580a8022009002800c004b481c80b405602a004a4e07202d01580a801287808802400a00300128a022009002800c0048683f506803280a004a8683f70680142190fd41a0050fd879a0c60237a03a705f00fbce1d282f807de60e8c17c03ee986fa0b201974837b05900cba21bc82c8065be0d4c160030de86a20b00186f034f05800c22e10cc1b0058d4864e0a60520098049a80c9414c0a40130093521948290049a80c9c148024d3864a0a40126362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146502ff05000832617e8280041920bec140020cbc63505d00eafe169825812801600a5f809604a00580297e0b4c128014be81280149d44c107a01d3811bb41c0060d60687067013ad415fc13801cb5057f04c0062d2047003b961c5c1cc066e5870307201936d1ac41a8054d606870660133ab1d041e0070eac72d07501aba01c5c1d406aaa808a0420028009a20cba0c802476907e03e00f8078,0xe910e550dc80d6f0d570d180ccc0c900c540c180bdc0b6d0b230ab40a6a0a2009d6098c0940090e08dc08ab087a0849081807e707b607850754072306f206c00675062a05f905c8059705650533050104cf049e046d043c040a03bf03810350032c02fa02c8029602640232020e01dc01aa01780146011400e200b00071003f0000) else (0x8003c41dc0e806802c2000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede05f028013e09a04763029812c08e044021ee01600a90530290111f00e907303901900a8f0070034419c0cc06470034419c0cc0640243b01780ad0550290119e00ed07503901980acea05d02b015608a8003f41f40ec06e714192085d620d503f81840bf1803a81600400190047141e00e006a82400a3c506a82b812002e00855400f804401e004e80703bc02000f2074038819c06ffc0f206102800dc03e019b401e00e006903301900912c02680f006002d01500938a0b701bdc028013a099047821f601700a004c8258129d00dda071037819005f6c09001b0042000c105f02c013a099eac7030b803901000710370140092041016f1417603beac70303881b40cc045016f003301900ba03000eb301900ba04c00e80312e01f00dc06002f01500a401dd58e060e403c81a80d2029e2819409bd00dda06a0330193811ac7c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e6b02781300970436082f414204eee05f02c015e0aa0477702f815e0aa053023b3013809004682281095500140060024600c204901c0064028011d006602801380910470228110084fe070037c1b40d606777037819e0cd063023809d55010a00a0036482c01400910470232f01600ad0550290119720b005682a813a091ed610106081f00f19c03d016f101820bf9701b807c030017808efc08003f81cc0dc03e,0x1150110610bc107210290fe00f970f4e0f050ebc0e730e2a0de10d980d5c0d1f0cfc0cbd0c730c290bdf0ba00b880b310adc0a850a2e0a0b09c20979092d08fe08b40827080407ab0762071906b5065c063905fa05e2058c0528050304c70498044f040603bd038b033402c4027b022501f301aa0161011800d900b70094004a0000)) else (if page < 15 then (0x2fc08003f81e80ec06e02f5f810007f03d01d80dc03e9701b807c030017809801d6004001840bc0580280082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0075c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c016007002000c80500111801c008003201600a00223805c01e008003a0140064400a00300100044018008dc06282f013a09a042e282f014009d04d02174018a0a0048823810bdc0c105d82bc15a08e8003f41e80eb05d82b6000f707883b01ce0b08003e41ec0f406482e3601820b704f8264111b80bc0500274134094f606f03601ae0c604b4600b002000c8058011b80bc050027412808cbc05002741340940464041fc0fc07c03c01c19c0ae04f023c114086e805c02a414c0a40444001f20f607a03601710007f83e81ec0ee05f7c03801b20d606a0323801b20d606a0320131700a004c8258128088bc02000f207603401637817c09f04d025811d7c0b005782a814c08eee05f02c015e0aa0534001e20ee07603a01612c03600c005a02a0064001c20dc06c0340141d00d8068032418c088b0050024411c08c0446802c01400910460222000e106f03601a00a08003c41d80e806802c2000f107703b01a00b0,0x13f2139b134412ed1296123f11e81191113a10e3108c10350fde0f870f300ed90e820e2b0dd40d7d0d260ccf0c780c210bca0b730b1c0ac50a6e0a1709c00977092e08e5089c0852080807be0775072c06e306990650060705bd0574052b04e10497044e040503bc0372032902e00297024d020301b90170012700de0094004a0000) else (0x38a13a03d00f807803b01b806ad810007f03d01d80dc03e01c00dc064026bc02000f207602a81140711e01f00dc03e01a00c804401dc50668216f81700b205702a014e09604300db880c1020de010007903a01c4092019e2830416e0b2057829812d1803c818408201d00c8022000e106f03401920c104ccb809e03e01800bc0540268e013407802000e80680292802480e006002901300923c04f02080dc03e01a00cde010007903b01d009203888012406002000880380191c02e00ec04001f00e8053fc1f40f9077030416f00078839419e0c50584001f20f406c03241532803400c005200f003f0833417809d04c82336018a0b8050026410b0007e83e81f20cd05df702f815e0aa054823aec14009d04a02441171802c010403a0190046f030416e09f04c823b0413e09904b02501111a01d007803801b0054980cc036017009c00df20e706b8324167fa0f907403601838209d04c8258111fc0f7073035816dcc0b6054029c10dd40ae05602ac115f00f7073035816db40ba04e026c115fc0fc07d83a81b5b409e04e026c115ac0b604f026012fa809c04c0254109f80f807a83901a9900c7053825e000fe07a037017808203e01e00e00600208f017807c037010007c0340198c01a409204501c008003201496010405a02a01200740231802480e004001900b0052f008003c81d00ae03800bde010007903a017c0ae0388e01f40c2045010007400b1801b8080032014008801e380610268074034014008cb80dc03e01800bc04c00b8e017007802000e80500172c03881b007602f01680933c1920a604b02381100878e01f40c202000e80500190e02700b803c00f005001aa006002881380980480085e010007903b01d00b0038,0x13c6136212d81281121d11fa118a1167111010b91062100b0fb40f5d0f060eaf0e580e010daa0d610d170ccd0c830c3a0bf10ba70b5e0b150acb0a820a3909ef09a50969092d08f108b50879083d080107c50789074d071106d50699066a05e0057c051804c1046a041303bc0365030e02b70260020901b2015c010500ae00570000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0xaa8110028013406002000c804401d7004001fc0e206b02680c00232801c00c005202300472030017c0b405602a013803c012aa804d008803400d1802c00e0040019009d8010007f030815c0a002000cf40376808f9f1bb6ec15a0a004e8250117760ad050027c13a085eac7032aa04b80dc06401f00c005e0290070012aa013c02200f0024700c204d01e008003a0140064001840bc05002680f004001d00a0033d81760b805b829813e036ed46af03501980c9f80ce03e01a80cc0640274001840bc05802800e004001900b0052aa044009e04d02280c00520200088012aa044009e04d02280c004001100300126c0b601f00e006e026009d8010007f030816c0b002000ef4037681fc0de064027f56381955025c06e03200f806002f016803800955005e0110078012c013c06002901000640280110066682ec14009f04e8253b51abc047c08d5e013e046af039f6a381c780bc04f01f008003e016008f6a35781c80d40660326b102d01580a9ac40fe06102f8152f808003e81d009a04501e0037811abc0c205f02a013f811abc0f205a02c80663c05e01f00ec04001f00e805bf41c20de06c0340141280388194070030014802357071410bac41ae05a02a6af07003500be054027807f1b02d815c036017689067013b4483300997e015802cbf00a80146ae067013b6d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c014687067033009c04cd600ce0660138099c08d5e05a02b0153f01e00ea07202f01600ad05502923803c01000740340190066b006702b809c02e,0x125011dd1179112f10c0108110370fd30fae0f960f4d0f040e6a0e2b0dc70d4a0cf40cb50c5f0be20b620ae20a8b0a2709db094109020893084a0825080007db07c3075f071306e106a2063e05f205a6054204f904a2047d044b03f203b3038e03690344031f02fa02d502b0028b02660241020201c30184014501060096003f0000) else (0x388100060824781808e3e0ce04001fc0e406e03201780a8050027813407c022009003ad810007f03b01b80bc03e01c00dc0640169782000e206e02481140700300148093801800a404c024010004401c00c0045b02680e003a01a00c80580220078003c81d00a20490228080032014e204901c00a404802000880323c05702780f804001f00c803a000fa07402d80ec04001d00a72038015006a03301900c00289701b806e03001780a403e00efa07903881b80a00490180066e008003881b80a004902080a63806102d80ec04001d00a47807c02000f805801a00b9601c40d603b01800b40497804001fc0f207403400df6c17c0bc05d82c815403ae706f034019e0ca047013b8a0f9073835817c0b805b82c813c098b802000e206e036012408a0309601b008a03c01800b400b00070830417c0b80580277f81f40c204d01d80c005a024008d8010006102f0160092020008ee02800f806002f013008002200e00444009e04901800bc040019008c600c205501c00800320088c00e004001900b004400bc407c82475883c00e17004001c40dc0670308124061fa0f907403841920b8d6206a03301935881fc0be05400ff57358eb1011eb1009f5638181f40e206d0334001840bc05702800dc04001900a5001c00c004001900b005002200e004554088014006002f0100074022008e0468706701fc0be054c680ae05400dc04f8d8ba20ae05400dc04f8d015c0ac01d80aebf0240021b68d5e0e106c82640ac054d0e0f1070834409c04cc680c105880b8059ac41c0060aa802900880280130007d03881b809a0300100074023abc1c007f02f815009f9a0bc05802b41540a4eac7030b801fc0fa0710320140092030e406402d01580a804c0240114024004eac70303f81c40de064aa80190088028013ac0cba1c50260123570714098048ed46af03881bc0c804f,0x154a151a1502143613ac132e12b3124411d41172110e10ab10480fe40f820f1e0ec70e700e190dc20d6c0d160c980c340bdd0b860b170ab30a3709d3097c0925090208dd0879083007fe07bf07a7078f0777072b06bb063f05cc0580054104f504b60491043803ec03ad0388034902d9028d024401c4014800fc00bd007e004c0000)) else (if page < 19 then (0x702357858010006102c014008a02000fc001820be05c02bc13a091e046af0b002000fe06102c014008a020dd807f030817c0a98d816c0ae03f810407f10038812406002000c804401dda8d5e07f03881bc0c9dc0eb06082f815e0ad0477102680f005a0290100064023d58e060e607201980c9d58e0617807201fc0f207103501900b1b80bc03e01800bc04c02000f805801d4104001c40dc06102f013408a0300104001c40dc06c02800f006002d0120032480f006002d01500900400110070032aa02000e206502800f007002d014f6a35785c010007f0388134052011e284400c202d010004401c00c0046b10e205f810007f02a007c037100278124060029010007c0230006102b814006e01f00c8052f812c04001f40d603b01800b65c06e02780f806e02f0148046ec0fe07903880ec06e02f014ca00e204901c00a40480119601b006002d01200740237c03f81f40e807103580f25006801b80c005e0290124a009203701800bc0520248e00ec04001d00a0044017c403e81e40e202f01680a63807d026808003a014008c7009a03b010007403200bb801fc0e206c034010405f7804001fc0f207402c00def007903a01c40c204901c4780bc04101b807c03200e8f01fc09e02f010007c035c20cd06082b413a094bb05802b414809d045e7830416e0af05502a7e41ae0bb05b827c06d18012808003200f003dd828013e09d0460216f007d03c81d80b00418c016008201d00c805af007f03c81a00c2057c9062830413a09904b6682ec13e09d04cf3f07f03f00fc07ce7e0fe07801f80e174813809000e00432416e09f04e8266e9027812001e0085d204c0240030010ba409e04c00780315541c00980300063e41ca0b0054829ae9027813801e00e5d204e0260038018e106d82ec13a099e7e0fc07801f00e1c00b6042818006dc4080038418209d,0x153714b7146013e013a1135512f112a5124f11ed11a1112110a510270faa0f2e0ebb0e480dd70d710d0d0caa0c460be20b7f0b280ad10a7a0a2309cc0975091e08c70870081907c2076b071406bd0674062b05e20599054f050604bc0472042803df03a30364032502e602aa026b022c01ed01ae0172013300f400b80079003d0000) else (0x3c41a00c105002441180888003c41dc0ec06483141617c04001f40ca05c02280f23c03e010007c02600ee204001820a0ed60ec06e03040f8078d6065d0e283301910006102f014009a02d00e80671a030417e0360174001c20de06e032418a0a0d5c1c502acd816c07601f00dc04c016d6065d0e2819758197438a071028813f58197438a05102780475707141cb1802c012405202000c805358197438a005fa05f02ec15409a01d6b032e871410b780a004e826812808003081780a0030010004401da20cd06282f01600ad05266832c18a0bc05802b4149a20c906282e01600a90524001840bc04d01e0074032011e0617e0be05e01c807f03e81e40e406402f015008203e011004b58197438a061028813f58197438a0558003841b80d806482801231802c00e004001900a001f5881e40b405900cf803801800b405402000c80580220058c01e40aa037010007c033a1c19c07f037819005f900c104f824411e04c020e5c05d02b815802be806082a41480910446b109701ec0ee06e03200f806002f0076b103f81bc0c802fd003e01b80c005e02a014809001d2e01f00ec06002f016809801dae0c905c02dc14009904a6ae0e2801758197438a0d5cb80be05c826807402e0165d82c015a0aa052023230058024810403a019008e702000dc06102f013c092045018008002200edd855408f01780a803e01b808003e00e00255402780bc01e00480030417c0b8056827c1233605b01bc0ce03e01c00dc0657004001c40ca05002280c2000d004101f00f006002901300800117f04001c40dc06102f012408a0300106af0b803f8100071036014008a030017d8010006102a814008a020c680b6057010407fa1c19c07f03881bc0c9280328114070030014809b1a02d815c0a8013ca008a03801800a404c005f707382f81600af0477a836c17c0bb050027c11c03a,0x155214fc14a5144e140413d41388134912e612a71250122b11d411a21156110a10e5108e105c10130fe10f3d0ee70e910e3b0dd80d0a0cbe0c8c0c350bde0b9f0b240acd0a810a2b09ec09a3092308e40875081107bb07960764070b06c2066b05d40547050804b1044d03f6037902fb027b022401e501990142010300ac00630000))) else (if page < 22 then (if page < 21 then (0xe060f00387f03801be0ce04f71409a005e283c01c00d106702435887101fe0fd070f203141580a8052f2035018a0c104e826813209604271007e01fe7e10107083040fc07caa804500e804401a0068c012406e02000f8064029d58e061c50b802000fe07103401340611c02a811407602000f8077a01820b705782a41490007f83e81dc0de05bc780bc037017808003e0190074b008202d01500a403a0118882000f20710248080032008f605f02dc14c09601b6b032e87141cb100308124060019008803a3805c020808003a01400676a35781bc0c804f017eb107c01840b405902a7903081780b005002080f80780300105f810007f03d01b809e04100fe3406f033c17c09f04b00b8039d58d5e0f003f81bc0c804fd6065d0e2858010006102f016009e020e283541820ac05002741214003c818408203e01e00c004174012006e028013c07c03701780a4040019ba010006082f81700ad00e00431a02b813c04101fd5507f02700fc01caaa0f006601c0099740120010ba40c10508078038018aaa0fc05601f0059740130018ed45a702d01580a974013c01eba009c00e5d02d3808ae916a4045748b4e09e011007aec13e09b043021358033815c07f03881bfe41c20c105f02f01600a0fe07803bc19c0aefe07c03dc1ac0be05802bc11de20e106082ec15209f8003041760b8058028013fb00c806082a014009904a024010900071037014009a03c01800b404800c9d02e807c03c01d80a80277807c038010007c03201600a003801110030813406002d010004401d8d816c0ae04800d803e00fa001fc0e204101f00f0070020008c001840bc04901c0064028011e046af02f815009e01fcd062830413a09a04cd8010006102f01700a0019,0x13e013bb137f135c131212d312971227120411b8116c11151095103e0ff50fab0f470ef00e8c0e430e110dba0d630d170ccb0c4f0beb0b850b2c0aac0a5509f1096408fe08bf08800841081c07d00791076c072d070806e306be0699065a061e05d2057c054004dd0494043d03cd035002f9027d021901c0014f00ec00a000570000) else (0x33c12208f04257e2aa804b3c15e08f04257824411e0848a04302135885040fa07903601a00a8041bc050027412808f045e5f06081078a0f605f02e016e0b20536b10bf02000fe07d03701900bc05401f6b10e283e40c205f02a7e83e41a20c906283063c06102f010407c01f00b003afc08003f81e80dc05701f6b10bf035010007f03c81b80c805e02a00fbb583f41ec0c103881a4093fa0db05f02ec16409f01d5c0100071035813c09a030b005001c00c004001900a004401c0089701b807c02f01500a401d78092037017808003e01900a003a2005001780a40400110070022f01740b005702b414808c0454001fe0fa07c03781ac0be05b4001840bc05b02800ec04001d00a5f810007f03d01ac0bc04f01f4b80ce04f01f00c005e0290076c20e283538a0ff07c813af008003c81d00c205701b8066e208003c81d80d0030014809afd17441580a8012e8604882240f2071034dd204f027013001e00aff83e418204ee283e817c0bc05d82a813597438a0ce066032009dc506703301900980270062000ff07c83d01be0d705c6d82f014009d04a02331b17442500b605401a006002f0127030b803f81e006c034010405f970c6812c05d02b815806c02080f0049bc0be050027c134087880140092041014808002200efd07c82ec1700b205202537816e0a004f826811dd80c105802b41540a4cbc63507d02f81540a501d4001c40dc06802680e006002901300939418a0bc05802b41553a05d01e807c03c01d808efc07f03d01e40ec06e02080fafa0b704001e40e805801e00dc06402000c8053f41b60c105d8274133a007003001480900400110070030011550220050018008002e0110040013581974aa81c5088013c0600290100047141700b0054829810bfa0f907b03a01830007103701a00a003801800a404c0248e013407602000e8068033c507b02e016e0b2053025a000fd072837018a0bc,0x15d615a71582155315241502149c1453142e13d71357130b12c2125e1207117a112110cb10740ff80fa10f320ece0e6b0e070d970d330ccf0caa0c7a0c160bb20b730b270adb0aac0a550a0909b2095b0912089f083907b90770070c06b6066d062405cb054e050504ae044a03b2036902ed027a01fa01b1017500f800a1004a0000)) else (if page < 23 then (0xee06082dc15e0a904747007601d00c80440171c030816c07601d00cdf00fe07d03081540777803e81e40c205701bf3f07f03e00fc078cc06402e80ca03ae7e0f807801e00e1aa0ba0260120075d041f009e03c007adc13e0990488216aa83c013c07000f55507803800e0060d5e0e00398183ec1ee0ef0724780bc037010007c03400eed61c407f03f0041c401f80bf1a04b015c0ac01d80c004801d008f8833c17c0b00578298109820b704f8264128088bb05802bc15a0a40465c010007103601a00c2030008f0833c1820be04f825811d55025812801d80e005a0290130047401600a0048823810bc80c506082c415e0a5ed60f906082f81600a003e6b03141700b60500278132085db05f028013e0960476b032e87141fc0ce03881bf2e87141fc0cc06402100e206fff07c83a01ae0c9060ec035416e0a004c825b2f8714083c507c839c17c0b805b82c814d7402000c105f02e016001e00e68033c18a0b005002441199782000c105f02e01600ae01d00b803c01cfb06f83581a97401820a104f00dc038017ee06282f81760b005782b4075740130037011005c014004d121c5067830417c0af05481332412208a044d5507e02a00f8028fc07c83c01820410180082aa83f013c07c00f57e01b806402e00a0027883341520a004f8246e8030414201c00c5d0060828403c01cba00c1050807803155419009e024007ae915541e00980380062aa838015c0600176b006702780fe06102fd702780fe06102f815005d5e09f04782135019e0c105f027c12c091f7070035017c0a004f825811d3e09104782133c13e08f0427f83e41dc0e406f03501820be,0x12d01287123d11f311a9115f112010e410a51069102a0fee0faf0f700f3e0f0f0eb80e790e560de30d8d0d440cfb0c970c410bce0b850b3c0ae30a800a3709de0978092f08e608c1085d07f707a1071406e5068c062905d0056a053b04fc04a60467041b03d203930354031502d6028a024b01ff01a9017a012400c1009200630000) else (0x8003881b80ba04d02280c00400110076e02f00dc06002f014808003e0190074001c40dc050026810407c0380168082000b804101f00f006001d00d0067c81c40dc06102f014009203001046407c030010007c02c011005802250118028812408a03001480800330007903a01c40dc05802800a4023a00a0030014809003e019008803a5011801b80c005202600f8064023600a004902080c005a01d00c8047e01c20de06d834019a0c80608263881b80d004101b80bc0520240074001c40d004d01e00c005a029008f702f81760b005782b411e08401d554088014008a02f010004401e00ca004f01b80c003e01900a0044011e007d038814009204101680a4011a00a00300148090040019008803a000f207603a016004001900b00525011801800a404c02000c80580231e02f013c08203700f804400f5502c205e01f00ec03e01d008f141ba0cd05802a0140098048d0410007902c012406002900455409601b0076030016803000d5008003c812406002901000675016e0af050027c11c08701b7d03c813408202d01000740290007f83f41dc0e406f035017dfc0f9070833c18a0c104f026758955038817f03f818403e0198003c812406002901200800331c01d808003a014007802ef816e0b2054826410e0368e01f40c202000e80680297003c81c40dc05002080a78a0ff07582f81760b2056ff83e41e20e40668304153e20cf06082f815e0aa0424400c204d01800740220078e018409a02d0100074033bc0bb05b828013e08e0426f033c1760b7050027c10910030813406001d008803a2005002080a40320110066d830417c0bb05902a8083920c105782b413a0910424001fc0e106a831414009e9401c409203001680a40337c04001fc0fa06502280ee3005f02b80dc04001900a5c00f20710360184052011fd066830415a09d03e0107381980c805d0138075f20e106f0324182091d5e0e003c81680b2019ec05d82c015e0ad0526a83141760a004f8276000fd07a03c419a09ddc056828013a094048fe83841bc0c90608247e81820bb05b82a8083e00ce03f81bc0c802f,0x180017831707168a161a15ab153a14c9145913ea1379130a129a122b11bb114b10d810690ff90f8a0f1a0ea90e450ddf0d7b0d170cb10c4e0beb0b890b250ac20a5c09f909a2094c08f5089e084707f1079b074406ed0697064105ea0593053d04e70490043903e2038b033402de0295024c020001b7016e012400db009200490000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x71010007f030815c0a002000f8067e819c0cc05f02f013404e02600e806d55023c08402d813c06e02000f8018009f40c105d82c815e0aa01d5d208003841820be05c02c014201e00e7382f81700b7059025806dc506e83341780b0054028013a0910427283141780b00568232000e206e02801340780300168090023da8dda0f003876a35783c00e1740aa81c40b0830414205800e00580237403880c105081e40e206102d81400330006102f01540a0038010006402d55010006102a81400780370100074032011ba0554088030414207102800b4022008d6065d06d03501980a004f8274133c507d02f81760af04d022f58197438a16004001e40c205e02d813c041ca0c505e02e0164094ed60f907803941a80c5060827408203001076b07c83d01e00ec07003501980c104e0104060020b801e40e206e0308124061ac038a0e5067013ae9030414204f017808803c01200780132e87141ca0559701b808203e017809803e011ba011c070830414205c020806b9019e0be05b82c015e084ba409c04c024002a010b603b01b807c03801b80c806002f013003b1b174416c0ae05401fc0ec04f01f00e006e032008e702b81560a7048023f5816c0a704c025f2e87141ca0ce02765d0e2833809c005e2839c1ac0c705c02dc1640980435a02b01500660120050018009abc2fc12e04001fc0cc06402f013c07c030017809800c004ba009c04c02000c205e02d814007802000d5d008c027013003801000580119a09f04e82472f02e815804101ed0010006102080f807803000cf3f07f03c00de06b027f3e0e281a80cdda8e826afcba1c507001a80cc060e2c6b032e87141c9a80cf05d82dc14009f04271415c085026012005dfa0f907b03c01de0c506082e01512e037013c07c03001780a400f97438a0f003801a80cd1c02e013407602000e80640236a0aaa09000900423c110060827413205e01f00c004001f008803ba01bb4100071032014009a03e01b80bc05200eaa812e037010407c030017806c02e01100255408881b80bc03e01800bc04001f00c8012d810004101f00f006e032018009803e019eac703358197438a17004001c409e030014f02357955023c06102a00dc05e02000f8013380dc06902f013c092045018008002200e,0x19df196e18f11871181b179b174516c7167e160115cf159d151d149d142d13a0132012ad125611c9118010f3104c0ff50fb60f360f040ea00e3a0de40d980d0e0c670c1e0be20ba30b640af30a9109d0094308dd08ae086f080b07bf078d0768071c06dd0687063d05cd0569051d04b9047a03e2034802bb022e01a40117008a0000) else (0x3b587101fa0fb07c8360182020e204001c20c104cdd02aa071013002000f8074023c4019f6839feb12aa03e010006102f014007c03b010007c03a011d621c40bc02000f2068030815004001d00cdd82c015a0a004e8244117fa0e607202ec1600ad0526b10e2040418208003e81e40e2061028008003fac438810106082000fa07903881840b405602800835897403880c105082000fa07903881840a001f00e0047b5169c0c205a02c806758871010007d03c81840a002000f8077ab1c0c2f808003e81e80f20710330106e807101980c100f0073b01820b00568290119bb00272c01e00c005a02300e8047b5871018207e03c7141ae0be05c02dc1640a601b65e2fc831415e0ab0538114074036d621c40bc03fc0f807903b017c0b001f88014009a03001680800220078800c0040017008803000fac42c008003f81840bc05a028008003355022007102680c0040019008803b8803dbc01fc0f207101e80dc0537481820a10480078038010e046af0b002000fe0610280134040019f207103080f406e029010007c0330007c83d017007f03d01c40c203e010007c034016008ec030413a09904b44009e04d01800b404001100772033c1820bb05782b410974038806101080675785c01f008003881b809e04d01800a71a050416c0ae05402100dc04f01f00e00617004001e40e206e0278124061bc0cf05f02dc13e09a0450212000f206102e01540a003b010007c03b7401a80cf05f028010801e00e4400a0030016808003a0110047703901ba0d4067833418a08e0276082b41520418083e41e00c102080c0041820bb04f827412c08e8003841820bb05c02c013fc80c105d82c015e0ad04700ea000f2061028013407802000e806402800ce283c01c00cc048014409fe00e0067033012005102778038019c0cc0288138023c00ce06601c40a204e008f141fc0e0067033016c05f02700da000c105d82e016009f04cdd004f027013008002e010407c03c01d80c3841820b704f826411d74025c11001f00c005e02000c804802200e006002b2e87141e00510278046e8027813003700bf0232e87140b4056a003e01800bc054026010004401c00c,0x18be1858181b17b5179f178716e0165315fd15a7150d146613b2136612e61266121a11d111b91162112310bf104c0fcc0f680f110e910e1e0e080db10d580cd80c690bb70b7b0b170ac10a820a020975091108ae083107cb076706f706c80671062805d1056e04e4048d043703e1038b031a02c3023601ed014600fa00bb007c0000)) else (if page < 27 then (0x5f80e20304058028c685540e204001e20c101f0046e8033813c09903080880439e0c505d82c015e0a004f8264108045e283f81fa0f9064830413e099d6065d0e283c417c0af05002479019e0bb05802bc13e0848003f41f20df06a02f0171bc0d405f02ec14009f04702135019e0be05d828013e0848003f41e80df06c83501790007883b81a80d006283041520848003c41c80d406783141820a90424001f80e106f03681a80d00660326aa03901bc0d4068033c18a0af042013bb81c80de06a034019e0cd047013b5019e0be050027c132084d6065d0e283c419e09f0274001e20ee06a034018a0b00548213c417c0b705782a8153fe0fd07d03c41c80d405f02df58197438a0ee06f034019e08e02777039017c0b705802bc11c084ed61c408083040f0020e405b82bc1560a704277039017c0bb05802bc11c084ee072030417c0af0568238109c80cf06082f815e0a904272033c1820be05782a4109f20e106a034019a0c104ff1419e0cd05f02dc1600afe406782f81760b005782139019e0c105f02bc15a084fd076839815bc80cf05f02bc1540a604272033c17c0af055029813fb80d605d828013a08ce607203341760b00568293c419a0bb05b82bc15be20e405f02bc15208e0427c83c41d40e9e106c02f816e09f04cef83501700a004d8264129fe0e106f8352000f907883b81c80d006682c3fc1de0e4057f883bc1c80afd406782f814009f04d023b901ac0d406403141780a004f8274129a80cf06082f813e09d04270837c1a80cfdf06e835012fe20ef072033fab81cbb51d040e5da8e7e0f003901c3fc1e20ef0727f837c1a809ffd07083741adde0e406782be000e106a033c19a0c104cef835019e09fda06b0353a81cc0e4,0x13d71398133212d9125c11f81192113c10e51082102c0fd50f640ef30e820e020d920d3c0ce30c720c290bc60b530af00aa40a5b09f80995093f08e90893083c07e607900761070b06b5066c061605cd0577054804ff04a9047a041603e703b8036202e5028f02600231020201ea01c501860157012800f900ca0073004400220000) else (0x76b0e202040e2061fd07c83b01d00c9060f102000f906081f6e803601820a004f025006e0178003f81e40e805702780f804001f00c803b3815c09e048023f0813408203001000740280110076102480e006001900a004401d900a804c025c112084e2830416e0a904f824410faa0c104f82600c0041f907803541820a802080c3e41aa0c1054810406182041010f141c80c105d82c015e0ad0476082f01760b2055027c10c08401d6b83141700a004c8217781a80be050027c13a08e0426f836c1780a004e8253c41c80d4062830414009d048823810997438a0fe06701bc05fa80cf06082dc14009f0425f907003501820bb050027c11c08402080db7c1a80be05e02ec16e09f04b80eb5019e0c105d828013e084f007001fc0de06403000bf8a0e006a030416e0a004f826411dfe0d4060828013e099047021358071419c0cc064013b3818a0b0057028013c091042e802c014009d04c824411c084f107203501a20c50488213901a80d006282c014009d048823b901a80d106282f01600a004e826412208e04676b07f03e016c080037017807c03801b80c802dc80e106a034418a0910427f83501820be050027c13a08e0427563819974aa81c5097027c0fe06401f00ec06002f0070013c41c20de06a03241820a004eda8048013c05e01200780132e871410a065cba1c506701fc0de02fb603c81b80ce03e01c00dc064030017803b2e87141aa0c104f8183b5197438a0ce03780bf501920be05d82e014009f04c825811c084de06a02f814009f04c8238109c20df060827f8a0d406082ec16e0a004e82678a0d406082ec16e0a004e8264075ac42f00c504001fc0f206a02a8114071ac438807c03800fe2002f01480800320110070033401820bb05b82c014009104380db8a0fc07c03501780b80590216000f107203401820b0057827c11d55009e01f0078013c41c80be05b82c015e08e04270830416e09f04b023b5885c010007903881b80c805001800b6e815541f80cc03e0132e80710120061010eb107f01c40de064d005001c00c005a0290100074022008,0x17c71788173f1702169c161215d61567150514bc1465141c13c6137d135b12f71287123e11db1192111510c910730fe60f760f200eca0e590df60daa0d470ce40c8e0c1e0b870aed0a970a270966090308aa0878082c07a20756070a0680061d05ee058a05190499045a03f60386032202b10272020f01c6014600fa00bb007c0000))) else (if page < 30 then (if page < 29 then (0x2e804001fa0e106f03401820be04f81240780380100046000fd07a03b81c80de06a033c19a0c505e023809d0007e83e41de0e40668314183ec0be05d82e012c09001b00438a0ce066032013207f02701235885801f0080030817809a020008f141980c806082ec16e0a004e8266000c205e02680c003a0110077141f20ce066032013204edb060828013a09404675638185c01de0e4064830410007102680c0023dac1de0e406483040f8078e283241600af054028411c08602771419c0cc05d028412008003f813807803a00f7c83c01d80e80648304082030e282bc12204ee2832015e09102700ff8a0fe07c02f81700b705902c015e0a60477702f81760b705802bc11c084cb80ba04f010407f8d4ba00d4067830412208403f810407f2c03781ac0780300168093d01dc0e4062830417c0bc05c02c015e09404702138a0e406702bc12204ef907803a01b00c102080c2000f2061028013407802000e8064019c5070033819808003f81c40dc05e02700f807803801be5c07203041600af047010407b9a0c5058028013e09104702232e17e015e0ab02080f78a04e018c001fa0e507003501980c505e0272fc03040e2041018e803141820b004f82441118a0b805b82c015e0a9042fc03ac1c80d4066032018a0be05e02ec1700b205500ea000fe07703901c20cf062828013c08e042013a000f107703901a80cf064831416008e042013b8a0ef072030416e0b005782a411d0007883901c20d406683141820af05482132e87141fc0e4070833015e0a904201c009d0007883901c20d406483141820af0548213a01920b005782ac15208fcba1c506a833809d0007f83f01ec0ee07502f8175c507f83f41bc0c105deb1030817c0a801fe040ce03f81840be054e205e4183ac40f207103501a7589740aab7e03880c101400435887102020f006081835883841b20c902b01535885c010007f03c81c40d405001800975884700c205901d8074033abcba055507001e40b2019ed46af2e815579f008e2006102480c005202000880331b17441820b101700b31b17441820b105400b804b7401820b704a022003c018eac7030be02000fa071033018407601d,0x18ce181a1775171116ae164a15d71566150314ac146313c9137012ff1267120411d4118a10ff109c105d0fdd0f860ee20e980e420dc50d130cad0c4a0bfe0bdb0b6a0b2b0ad50a7f09ce0936089e082d07a20715068a063405f505910547050804bc0499045a043503f603aa035e02de0285022c01fa01e2017e013200d900800000) else (0xe607203501980c8063831412f1002280c00400110070017b51abc29c0ce03701900bc054028013c09200ecba1c50a7038019c06e03001780a004f024803b9019e0c105b82c015e084d7064831418209d04c821ee803681920c104e80a4022009ba00cf06283041760a004f8238039ac0cba5d00e2833c19a0c1056827c10007103701400700290127d03041780bb05b82680751801b808003e01900a00232e07142820fe07e83e41cc0d906a0324183c50a083f41f20ee06c83501920c105d02d80fe0710308066000c205e028013404001d00d0046000fe07603881b80d805e02800f8061f20b90277e82f409dbb00e755038817808c02000fc07903901840b405402800c004001e00e80640238d03880c101700a25003701780a4048019008eb10e205e01e00e004001fc0f2071028008003bda8aaa0c10508078031c404001fc0c20570100074032011ba40c1050824003c01800876a2d3804fb5840418207e03e6b10e203e00fa071037019005e02d008f142020ce058e701f407bc4060827c1320960470086e803241820b700f007402bda8d5e17e03f81c80c805e02d813c09603e01bf141ec0e705f02e016e0b2043eb10e202040f8079030ff83c41820bb05c0280123f80f906082f81780a004881040610007e83d01e00e406e03301780accc06402b810006102f00f007002e00e8064023dc0e405f02ec1600af04f82138a0d506700f4061dac1c80d5066032018a0c105d82100f807802080c3701820ad04e8250123c08d860e002f813c03fac0cba1c5067830417c0af054f141f80f9078033c1820418c015408a038010006402de00cc04c01840a2018008d54094046006e03001480980400190057141fe0fd070813b58033819809c04c024010005c027010407c0300100076e8027013008002e010407c0300100032000b804101f00e006002000e8050019c5040813a000f107703901a00c9062830415b0007e83c41dc0e406483141820918003f41e20ee06483141820ad8003f01f20f107403901c20d4067833018204e020eed07f03f01c0081020eed07f03c01c0081020c001fa0f907083641770007f03f41f20e406a033c1980c9062830409dbb41fc0f80700204083c508003f41e20e406a033c1920b0,0x19a8194518ee185417ba1764170e16a816351567151114ba142d136e12fe1281125f123d1225113d10fe10a7100d0fc10f500ef70ed20e930e130de30dc10d6a0d110c770c130bc70b710b010a9009f90996095908b20869081d07b70760070906b3063305f6054204c20445042203b1034002dc023701eb019f015500bd00710000)) else (if page < 31 then (0x3f41f20ea06c03141820b8ed61c506a030417c0bb04e01f80f803afd06d83041780bb05b8274075a80c1056028013a09902080f406c02c8003f41b60bc05d828013b8d8ba210006082f01760b805000b80597401ae0c506082e010a01c00c6362e8871415c0a804001fc0f205e02780f80700370195d006b832418a0c105d82b413a08400e0063b584001fa0f407883901920c506082f016c0ad04001e407c03801b80c804d820bb05782b413a08580030417c0b80568274123c508003f41f40f706f835017c0bc05d8276000ff07e83841a80cc062830417809d8003fc1fa0f1072032418a0c1056c001fa0e106f03501980c506082f013bfa0f106702ec15a0a004f027412203dba01c507083041780bb05000780390007e83841a80d006082f013bdac1a20ce05782b00f003dba055406a03041780bb04e813c07402f007e283041760b005682a013a09804782275818d019c08f02780f4032011d60634088833813e04f01e80bc0320110077141bc0c105e02ec14009f04eeb032e87141fc0ce02f807f501820be05e02ec13e09d04d024410803ac6a0df060827c11e05001e80a0040019c6a5d007f038017c0a004d02000dc05e028010407c03d01800bc040019008803afd174418204101600a3b51974ba01c5088038006002000c804401d7e0ba00c906082ec13e09d04b014007a037df06a02f81780bb050027413409701d6f83501920c506082741339701ec0c104b00e806df00f406002f01500a404c00e0046f83581a80c105e02ec16e09d01d5d0060827813a06e02f010407c03701800bc04c011c6c5d107203041760ad04700e805c02cbf00ce06082d813c09801e80dc04c011e283f41e20e106a03381820bc05d82772e98d8bf20e106a03381820bb05802740f8070037819009e03a01600a32e87141c20d4067030417607c037819009e02fa0020008203e01e00c0040019bf00c102080b0051c406082c2fc071018208003f81e40e206b01780475787101820b0d621c40bc03f81e00e004001fc0f2071030814006002000fdd22bf830414202200f0072aa011402e00a004f142820e006483040c005102600f006001d00c805c02200ce285041c00c906082100c0051026008003a01900b804401c008ba0555003eb12e807142820a102a013803e0190088038015974ba01c508c015403e0190088028009974ba01c50a0828409c03e00f806402200e005c7008201f00e806402200bcba1c506a82dc1600af0275d22bf835019e0c105f021004401e00c6b835017c0bb05c02dc15c0a8053828013e036e283541820b205882b01500418003fc1dc0d705f02e016e0b201b7141f40be05e02ec16409a,0x1e661e101d901d2d1cb01c591bd91b731abf1a32193d18f4189d18121794172316a5162815b5155114f8146b13ee138812fb1297123e11b4113410320fe60f590ecc0e4f0df90dad0d3f0ccf0c280ba80b280aaa09c2092808c40885086207e207b006ef06960657059804cc04a7040d038d02f3029c024301c3012c00c800570000) else (0x1ac0c6c1c506d035c1a80ce06082f01760b804e80f407403601600736819c0bb05b029013a09401e80d802200ec105e02ec1660ad04e82471a97401ae0ce05f02ec15a09d04a00f405e01eba012e037010407c030017806c02e01200880380099c0bf05d82d813a09101e80db58197438a11002780c005202000c804401d8d4ba00d706702f817609d04380f405e01eba00d406082f81780bb04e821009e03a017803f2e84b81ce0d706702f817603d01780a805200ecba0ce05d817c07a01fd6065d2e807142200ad04e823409e0410148067ec1c80da062830417c0bc05d82e01600ad055028013a08cbe05e02ec1640ad04e822c07574038a0de06082f017609d00f0072000fe07602780f806002f013007f381760b804e00f406dac419c03d,0x905082a07a0074a06b0060905a60519048c03f20358030c027201b4015100de006e00250000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2002 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10263 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000004904002190000002000000000000000000000002440100010000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10264 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10264 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10264 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10264 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10264 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10264 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10264 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10264 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10264 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10264 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10264 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10264 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10264 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10264 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10264 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10264 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10264 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10264 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10264 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10264 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10264 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10264 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10264 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10264 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10264 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10264 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10264 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10264 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10264 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10264 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10264 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 18, refAt (1984+i.val)<10264 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2002) : refAt i<10264 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10264, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2002) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10264, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2002
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f9811f80fe6049a03f9811d80fe6049e03f9845180fe60c6a03f987bb80fe61bae03f982f680fe6123a03f9842080fe6190603f9845380fe602ea03f983b280fe603360078815bc175c056f05db015bc177c056f05e3015bc1794056f0a59015bc279c056f09c9015bc1b2c056f05e7015bc0cbc056f0f01015bc276c056f0539015bc0bcc056f0201015bc0814056f08a3015bc18d4056f0d01015bc1fa4056f0313015bc059c056f006d015bc020c056f0949015bc251c056f0855015bc01e4056f007b015bc180c056f0505015bc1394056f0d15015bc201c056f0665015bc3014056f0841015bc1b3c056f0a7f015bc17b4056f02c907b6400be03aa002f8185800be0bae002f82ed800be0bbe002f82f1800be0bca002f833c800be1992002f87c0800be14b2002f860f800be0bd6002f830d800be13b2002f84f3800be1392002f82fd800be0bfa002f859d800be0bc2002f82ee800be0d0e002f8319800be194a002f8365800be0bb2002f804b800be0122002f8762800be0962002f8255800be064a002f815a800be0562002f82b9800be123a002f82f6800be0b72002f8420800be1846002f8641800be114e002f8428800be02ea002f847c800be0ffa002f801780ade006602b7845180ade122202b7810780ade16160de2811cc3e0404730cc9011cc17f404730b3b011cc1784047305dd011cc1764047305fb011cc025c04730091011cc133c04730ec5011cc1a1c047304bb011cc12c4047302fd011cc3e0c04730fa3011cc0c2c0473055b011cc0754047303f9011cc175c04730633011cc3d14047305db011cc18dc047305df011cc14c404730239015bc3dec056f0eed015bc178c056f09c9015bc279c056f0a59015bc2764056f0c1f015bc3e24056f08d9015bc17b4056f0325015bc0ad4056f0573015bc0adc080305e50200c186c080308570200c17ac08030af70200c0bcc080302010200c2104080305b90200c3404080306790200c308c080301c70200c33dc0803091d0200c18d408030ebd0200c2354080306070200c1804080308a70200c2144080303210200c2b34080301990200c069408030ad90200c1e04080300230200c20cc122103f987c180fe61f4603f980ea80fe60ab603f9866480fe60bfa03f9826780fe60bf603f9817e80fe60aea03f9851b80fe603de03f981fc810060362040187cf810061a6e040182b9810061dda040187cc83c0207f30cc901fcc17ec07f301ef01fcc0bf407f305fd01fcc134407f304cf01fcc08cc07f301d501fcc0c2c07f30f8101fcc025407f30eaf01fcc2cec07f305e101fcc025c07f3009101fcc379407f30ec501fcc1a1c07f304bb01fcc207c07f30f7901fcc176c07f3063701fcc28c407f305df01fcc08e407f30f7b01fcc3bb407f309dd01fcc17b407f303f90200c28cc08030eb70200c0ad4080308410200c363c080304010201c100c0e870df70641415d605fa05758664815d60bf6057582fe815d609a205758267815d61f06057587d1815d6046605758174815d603aa057582ad815d60616057587c0815d61676057582f0815d6012e05758048815d61bca05758762815d60d0e0575825d815d60e860575840f815d60bb60575831b815d60bbe05758298815d60472057587bd815d61dda0575852c815d6183e057582f6815d607f20575815a815d60ae60575815b815d60bd605758420815d6003605758201815d60b7205758680815d619ee05758641815d614620575846a815d61bee06008119c075404670a2d0119c2c6404670f870119c08f4046705750119c376c04670537011941d0e1f06074387d181d0e03aa074387d381d0e1992074382fd81d0e0bfa0743865281d0e0616074387c081d0e012a0743875781d0e15920743859d81d0e0bc20743804881d0e099e074386f281d0e065e0743876281d0e0d0e0743825c81d0e096e0743825881d0e05fa0743817481d0e0e8607bd850781ef60bbe07bd82f181ef6139207bd852c81ef613b207bd84f181ef61f1e07bd82f281ef60f5607bd853981ef6146207bd842b81ef60c6e07bd879381ef61f2e07bd800181ef617b607bd802181ef615b607bd818a81ef611da07bd818481ef6100e07bd842081ef60bda07bd83de82c960bfe0b25809c82c96171e0b258797829fa10af0531042bc08e410af0eed042bc31d410af02b7068041eae13c607ab84ee81eae05d207ab80ea81eae0ab607ab819681eae05c207ab841f81eae008a07ab802181eae0ea207ab83a681eae05b207ab833f81eae0f56085785188215e1ef6085787cb8215e0f36085780008215e164a0857842b82212141f01d50507c0254141f00910507c133c141f0de50507c12e4141f04b10507c0bf4141f05db0507c2054141f0f270507c14c4141f02390507c3dec141f0eed0507c2364141f02b50507c15cc141f02f30507c0804141f05b90507c204c141f0a310507c000c141f0f390507c0bbc141f02290507c0b84141f0a0f05ecc19dc17b3011d05ecc247410dd074387c181d0e1f46074380ea81d0e0ab60743818581d0e1f020743866481d0e0bf6074382fe81d0e012e0743826781d0e1bca0743819781d0e1d8a0743825d81d0e09720743817e81d0e10360743830d81d0e18a20743833c81d0e0bc60743843781d0e0bbe0743867b81d0e102a0743829881d0e0472074387bd81d0e1dda074387c481d0e0bda074382b981d0e056e0743842081d0e0b72074383a182f661a020bd9846a82f6614620bd9857b82f6618ea0bd9875e82f660c020bd9817082f6606420bd9841982f621f4f0f8107d3c33241f4f05fb07d3c17f41f4f009507d3c3abc1f4f04cf07d3c13441f4f02fd07d3c0b6c1f4f0fa507d3c006c1f4f001907d3c186c1f4f080107d3c31441f4f05e307d3c083c1c910fa5851683e9616320fa587c383e96047a0fa5879f832821f470f8307d1c3e041f470cc907d1c17ec1f4705fd07d1c02541f470eaf07d1c2cec1f4705e107d1c133c1f4704d107d1c1a1c1f4702fd07d1c3e8c1a05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xeb82f0803ae0bba00eb82ec803ae108e00eb8513803ae108200eb8422803ae0bf600eb804a803ae1d5e00eb8017803ae1a0600eb8183803ae190600eb833c803ae1f0200eb830d803ae14b200eb860f803ae13b200eb84f3803ae13ba00eb84e4803ae0d0e00eb8319803ae194a00eb87a2803ae0d9600eb82f3803ae012e00eb8048803ae099e00eb8197803ae096e00eb8258803ae095600eb817e803ae114600eb831a803ae1b4e00eb815b803ae07f200eb80b3803ae00da00eb8075810061292040184a3810060eda0401818a8100609f60401830181006110a0401816a8100610be040183098100601920401856e8100604d2040186358100608020575813f815d60c3a057584e5815d6106a00e0813fc0a0c04ff027f03854100e03de040380d88100e1b8209fe8200c289c080302db0200c008c08030db10200c313c1bb103f9835480fe60ef603f9817980fe61b6203f987cf808c2056f0a27015bc01e4056f0c43015bc0204056f02db015bc008c056f0db1015bc1db4056f0c4f015bc085c056f01b1015bc0b540e11002f8664800be1f02002f82eb800be0bb6002f82ef800be14b2002f860f800be0bd6002f82f1800be0c36002f84e4800be0bf6002f82fe800be1676002f82f0800be0bba002f8343800be0c66002f8652800be1e8a002f8365800be012e002f804a800be0122002f8267800be1d8a002f825b800be0962002f8255800be05fa002f8185800be03aa002f801780ade056e) (ReplayFast.packedGroup 1 0xeb82eb803ae0bb600eb82ef803ae0bc600eb82f2803ae184600eb8238803ae199200eb82fe803ae1676))))
def a0 : List (Nat × Nat) := [(23,0x17441b60ce05d827407a037), (117,0xed45d107d03381760ae04e826807a037), (281,0xba01c506d83041780bb04e80e803c01c), (284,0xce05d82e007a036), (319,0x3c41d00e106b832418c088), (347,0x2e9030416c0ad04e81d80dc04f01f00e006e03201800bc0520260120088024004), (513,0x1e20e406a03141820ad04e8244110084), (981,0x1ac0cba5d00e2836c1820bc05d82a013a09703e017809e03e01d00e006002000f805002200e), (1067,0x3901b60c105e02ec1700b704d0258074036), (2002,0x2e807141a80c105e02ec13a09a04700e803c01c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778365801de0bb20077804b801de012200778267801de1bca00778762801de096e00778258801de095600778075801de00ee01778420805de108e01778611805de108a01778513805de08e201778125805de049e01778135805de0f5e01778680805de0c0e0177811f805de1ed201778140805de1b62017786d3804ae008e012b82f1804ae0bca012b8420804ae108a012b8423804ae14b2012b860f804ae0bd6012b867b804ae0cf2012b84ee804ae1392012b8365804ae0bce012b815b804ae0ef6012b80b3804ae00da012b8095805de128e017784a4805de0eda01778301805de110a0177818a805de05aa01778134805de15ba0177859f805de18d601778300805de04fe017780bb80a3e0c3a028f841a8291a0503023f0140c1774050306330140c175c050306350140c3ccc05030e070140c349417c5026b8192809ae0bd6026b82be809ae0566026b8309809ae123a026b8026809ae02e6026b80a681ff2049f0f810127c175c049f05db0127c177c049f05e30127c186c049f0cc90127c17ec049f05fd0127c2cec049f05e10127c1774049f06870127c18cc049f0ca50127c3d14049f00970127c0254049f04cf0127c3b14049f04b70127c12c4049f02fd0127c093c04d70ec70135c09ac050307af0140c0814050305890140c2a8405030535011b409ae1082026b82eb809ae0bb6026b82ef809ae14b2026b860f809ae0bd6026b867b809ae0bc6026b82f2809ae0cf2026b84f3809ae065e026b8162809ae0576026b8160809ae0586026b830e809ae165a026b8300809ae18d6026b84e5809ae1146026b809c809ae11020a868125c3324049705fb0125c17f4049700950125c3abc049702390125c00bc04970d030125c0c1c049705d70125c176c049705df0125c01dc049708410125c320c049705e30125c179404970c230125c03ac049703250125c19e404970f810125c296404970c1f0125c17ac0497061b0125c272404970b3b0125c1784049705dd0125c1a1c04970f450125c18cc049700970125c379404970ec50125c0ab4049702af0125c2e5404970d010125c181c0497060d0125c0684049701a30125c29bc049702c90125c0b1c0497061d0125c246c04970c270125c2dd4049708350125c32d40497016d062d4068e0bae01a382ed8068e0bbe01a382f18068e1f0201a386648068e0bfa01a3859d8068e0bc201a382ee8068e0d0e01a383198068e0bf601a387628068e172a01a383068068e13e601a382ec8068e0bca01a384238068e144e01a384208068e108a01a3804a8068e1d5e01a3811c8068e005e01a386818068e060e01a386418068e184601a3833c8068e14b201a3860f8068e0bd601a3830d8068e13ce01a384ee8068e1e8a01a3804b8068e012201a3817e8068e0346024b830e8092e03e2024b87978092e051e024b87ad8092e0506024b87ba8092e138e024b848d8092e060a024b86d88303203470f8100d1c175c034705db00d1c177c034705e300d1c186c034700cb00d1c3324034705fd00d1c2cec034705e100d1c1774034705d900d1c17940347084700d1c289c0347084100d1c211403470a5900d1c2774034709c900d1c1a1c0347063300d1c17ec0347009700d1c025403470de500d1c0cbc034709cb00d1c20d40347010b00d1c16740347016d00d1c04bc03470add00d1c31ac0347021900d1c0a6c0347029100d1c3a3c0347070300d1c0c6c03470d2300d1c0a04034700e100d1c36c40c6901a182eb806860bb601a182ef806860bc601a187c080686199201a182fe80686167601a182f0806860bba01a18343806860c6601a182fd806861d8a01a185ca806860c1a01a184f9806860bca01a1861180686108201a1833c806860c3601a184f380686139201a1804a806861d5e01a1804b80686012201a186f28068605fa01a184538068610a201a183b180686034201a380d18092e15ba024b86358092e0592024b87978092e0432024b814d8092e0522024b83818092e0c3a024b81828092e0216059c803bc03ac00ef0325003bc332400ef05fb003bc17f400ef0095003bc3abc00ef0239003bc00bc00ef0d03003bc3e0400ef05d7003bc176c00ef05df003bc178c00ef061b003bc276400ef0a59003bc2cec00ef05e1003bc177400ef0687003bc18cc00ef0ca5003bc1b2c00ef0097003bc024400ef04cf003bc0cbc00ef0ec5003bc12ec00ef04b1003bc12ac00ef02fd003bc17b400ef02ad003bc0abc00ef0b95003bc17bc00ef0d01003bc27cc00ef0269003bc08c400ef05bd003bc066c00ef01a5003bc01e400ef00770125c228c049702e10125c083c0497023b0125c080404970de30125c2cb4049702370125c2c2c04970b630125c39a4049705350125c24ec04970b8d0125c0c24049702b90125c1cc4049708cf053e408c60bda02318190808c602e202318344808c60bfe023182c881cda01d70cc90075c17ec01d705fd0075c025401d70eaf0075c08e401d7002f0075c340c01d70f810075c175c01d705db0075c177c01d705e30075c186c01d709d90075c296401d709c90075c2cec01d705e10075c177401d706870075c18cc01d70ca50075c3d1401d706cb0075c025c01d700910075c133c01d70ec50075c12dc01d704b10075c12ac01d702fd0075c0fe401d708a30075c18d401d700eb0118c17b404630b950118c27cc046302310125c0bcc049702030125c0814049707e90125c2bdc04970d010125c01b4049700830125c09ac049709490125c1db4049700790125c01ec049703150125c0b54049703210125c0b8404970a890125c17fc049701710125c3b2c049705ef0125c08fc049707210125c1bec04970f690125c161c04970d0d0125c37d40de5023181fc808c60bae023182ed808c60bbe023182f1808c60bca02318652808c61676023182f0808c60462024b855c8092e0a6a024b829b8092e047e024b81268092e049604018677810060e66040182f7810060f7e04018147810061122040187b8817fa07f3023b01fcc080413b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5fd0075c025401d70eaf0075c00bc01d70d030075c0c1c01d705d70075c176c01d705df0075c3b1401d705ed0075c210401d70c830075c178c01d705e50075c308c01d706790075c3e0401d70a590075c307c01d705eb0075c186c01d709d90075c279c01d709dd0075c272401d70b3b0075c178401d705dd0075c1a1c01d70f450075c18cc01d700970075c024401d704cf0075c379401d702fd0075c181c01d700eb0095c1ebc0257091d0095c229c025708510095c060c025707630095c0654025701990095c04ac02ef063500bbc3ccc02ef0e0700bbc08ec02ef020100bbc2f8c02ef0a9f00bbc348c1009012b8023804ae126a012b83c7804ae164206048075c175c01d705db0075c177c01d705e30075c179401d70ec50075c17b401d70c230075c332401d70f810075c296401d70c1f0075c181c01d70d010075c17ec01d705fd0075c025401d70eaf0075c00bc01d70d030075c186c01d709d90075c277401d70b3b0075c178401d705dd0075c1a1c01d70f450075c18cc01d705d90075c025c01d700910075c133c01d70de50075c12dc01d704b10075c12ac01d702810075c369c01d7012b0075c008c01d70b2104ce401de1992007782fd801de0bfa0077804a801de1d5e0077811c801de005e00778681801de1f02007782eb801de0bb6007782ef801de0bc60077830d801de0bca0077852c801de183e007784ec801de13ba0077859d801de0bc2007782ee801de0d0e007787a2801de0c66) (ReplayFast.packedGroup 0 0x1d70cc90075c17ec01d7))))
def a1 : List (Nat × Nat) := [(59,0x174419c0bb05c027413403d), (117,0x17441f80ea06702ec13c09d04500f406e01a), (208,0x3b517441fa0e706702ec13a07f03d01ac0b603d), (209,0x76a2e884001fc0fd07383381760b804e81f80d603d), (280,0x3b583241820b803f81f00ee037), (320,0xc6c5d107f83901820bb04200e805c02c), (508,0x3e81820bb05782b413403a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7782ee801de0c66007782eb801de0c6a00778703801de04760b2c8026c175c009b05db0026c177c009b0cc90026c17f4009b0b3b0026c1784009b05dd0026c1a1c009b06330026c133c009b05fb0026c0cbc009b012f0026c013400ef031b003bc375c00ef0635003bc381c00ef023b059640136025e004d82eb801360bb6004d82ef801360bc6004d87c0801361992004d82fe801361676004d82f0801360bba004d8343801360c66004d82fd801361d8a004d811c8013600ee004d81728013603a2004d80e980136009a00c985ca803260c1a00c984f980326012a00c9875780326005e00c9868180326060e00c9830d8032614b200c987a280326012e00c986f28032605fa00c98125803260daa00c986418032602ee00c98064804ae025601a180d08068e1a0201a3869e8068e040a01a381578068e0e7601a383718068e0a8601a380ee81ba203430cc900d0c17ec034305fd00d0c37940343009500d0c025c03430f8100d0c2cec034305e100d0c17740343068700d0c3d14034305d700d0c176c034305df00d0c178c0343061b00d0c08e40343007700d0c0b94034301d100d0c074c0343004d00d0c18cc03430ec500d0c2e540343060d00d0c04bc034309f300d0c092c034306d500d0c3abc0343002f00d0c340c0343030700d0c320c0343017700d0c03240343012b00d0c296403430c1f00d0c15f4034301a30303404ae0bc6012b82f2804ae0cf2012b852c804ae183e012b82f5804ae1392012b8165804ae0592012b8163804ae0c3a012b848d804ae16ea012b865a804ae106a012b80b68316a019305d70064c176c019305df0064c178c01930f810064c3324019305fd0064c2cec019305e10064c1774019306870064c18cc019305fb0064c3b1401930b950064c18340193061b0064c025401930eaf0064c00bc01930d030064c0c1c019306d50064c320c019300c90095c1794025708430095c2114025706790095c21c4025704710095c27cc02570a590095c307c025709e70095c272402570f450095c229c0257024f0095c011c0257012b00d0c217c0343061300d0c060c0341024f87c08093e0bae024f82ed8093e0bbe024f82f18093e0c36024f82f28093e1992024f84ec8093e14b2024f84f38093e1392024f82fd8093e0bfa024f859d8093e0bc2024f82ee8093e0d0e024f87a28093e0c66024f82ec8093e012e024f80488093e099e024f86f28093e0c6a024f87998093e1c0e024f811d8093e1742024f816d8093e17c6024f86918093e18d6024f84f28093e01c2024f847d8093e02d6024f83af8093e12be091480bbc175c02ef05db00bbc177c02ef05e300bbc3e0402ef0cc900bbc17f402ef0b3b00bbc178402ef05dd00bbc1a1c02ef063300bbc17ec02ef0ec500bbc08e402ef007700bbc0b9402ef01d100bbc074c02ef004d00bbc2e5402ef060d00bbc186c02ef009500bbc3abc02ef002f00bbc340c02ef030700bbc27cc02ef012f00bbc092c02ef06d500bbc320c02ef00c900bbc276402ef0a5900bbc272402ef0ca500bbc3d1402ef06cb00bbc176402ef009700bbc024402ef04cf00bbc379402ef04b100bbc12ac02ef05ef00bbc08c402ef08a700bbc05dc049f07650127c18d4049f0f330127c0654049f019f0127c2e84049f02db0127c1d7c049f00e10127c278c1229024b82eb8092e0bb6024b82ef8092e0bc6024b82f28092e1992024b84ec8092e14b2024b859d8092e0bc2024b82ee8092e0c66024b86528092e1e8a024b83658092e012e024b804a8092e0122024b82678092e0962024b82558092e1846024b82f78092e0462024b80bb8092e0c6a024b87998092e1c0e024b811d8092e17c6024b86918092e1cd2024b81258093e14fe024f83058093e10860d148125c3324049709e50125c331c0497017f05db405de0bba017782ec805de05ee01778023805de1f0a01778621805de18820177816d805de122a017780f7805de042e017780d881a3a025f05d70097c176c025f05df0097c178c025f0f810097c3324025f05fd0097c2cec025f05e10097c1774025f06870097c18cc025f05fb0097c3b14025f02390097c01dc025f02e50097c0744025f01d30097c0134025f0b950097c1834025f09f30097c0254025f0eaf0097c00bc025f0d030097c0c1c025f061b0097c1794025f09d90097c2964025f0f450097c025c025f04cf0097c3794025f032f0097c12dc025f04b10097c0bf4025f023f0097c0afc025f0f630097c3894025f02ad0097c0a04025f0f690097c3d94025f0c990097c0c3c025f056b0097c35c4025f00470097c1c84025f031b0097c03ac025f0c230097c17fc025f012f00bbc29fc02ef0139054e404be0bc6012f82f2804be0cf2012f8641804be1086012f830e804be1a2a012f862d804be0c16012f80b682eda01d705e30075c179401d706790075c3e0401d7061b0075c332401d709dd0075c17f401d70b3b0075c178401d705dd0075c176401d705fb0075c025c01d70de50075c1b5401d708710075c320c01d708450075c187401d70a270075c032401d7010b0075c36c401d7059d0075c04bc01c1004d8664801361f02004d82eb801360bb6004d82ef8013614b2004d860f801360bd6004d82f1801360c36004d82f28013613b2004d84ee801360bf6004d82fe801361676004d82f0801360bba004d8343801360c66004d8652801361e8a004d8365801360bb2004d804a801360122004d8267801361d8a004d825b801360962004d82558013605fa004d82f6801361082004d8423801361846004d842280136144e004d82388013601d6004d82be801360c26004d8026805de02560177848e805de047e017785da805de0502017787cf805de1b4e0177815b805de1b620177827d805de0ef60177803682aba025705e30095c1794025706790095c3e040257061b0095c3324025709e70095c2724025706cb0095c17ec025705fd0095c025c025700910095c12c4025704ab0095c229c025708510095c05cc025707650095c066c00f1) (ReplayFast.packedGroup 3 0x12b82ed804ae0bbe012b82f1804ae0bca012b84ec804ae14b2012b84f3804ae13ba012b82ee804ae0c66012b8365804ae0bce012b82ec804ae065e012b8194804ae047e012b8140804ae1efa012b8023804ae108e012b8766804ae144e012b830c804ae15fa012b84ce804ae1886012b83bd804ae00d2012b80b3804ae00da012b8546804ae0fca012b84a4804ae1232012b8301804ae110a012b827d804ae10be012b856e804ae18d6012b8161804ae1a1e012b86e083a4a019305d70064c176c019305df0064c3324019305fb0064c17f4019300950064c3abc01930b3b0064c1784019304cf0064c0cbc01930ec50064c1a1c0193031b0064c01dc01930dd70064c36b401930da70064c08fc1ef9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa270097c1864025f0afd0097c2674025f0c430097c1dec025f006b0097c01a4025f01670097c01b4025f00830097c2a34025f07e50097c2524025f076d0097c01ec025f09190097c2214025f04fb0097c0b54025f047d0097c1394025f02170097c217c025f0a2f0097c2b74025f0c7b0097c31ac025f090b0097c37041c79012b8353804ae0bae) (ReplayFast.packedGroup 1 0x97c011c025f06a70097c178c025f05e50097c2764025f0a590097c279c025f09dd0097c2724025f06cb0097c0cbc025f08470097c3b34025f))))
def a2 : List (Nat × Nat) := [(38,0xba20ce05d82e013a03d), (59,0x6362e883b818a0c105d80e805c02c), (100,0xba20ce05d82700de03d), (117,0x3a019741c00ce04801b80bc056028013407a02f), (149,0x35818d8ba21c507f83501820bb04e02000f806e02780f807403801b80c806002c014809004001c), (151,0xed46b032e974838a0d406082b4138080037013c07c03801b80c806002f014809004001c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde5001bc0cb4006f04b9001bc12c4006f0a31001bc3214006f0f31001bc000c006f02ef001bc127c006f004b001bc011c006f08a5001bc1d24006f0a29001bc2264006f023b001bc3914006f003700d1c011403470bf500d1c17540347071500d1c0b6c03470efd00d1c27e403470afd034d4064e1456019383658064e145a0193858c8064e1f0e019381198064e047a019380e88064e10d60193879f8064e1a06019387a58064e1f4a019382b28064e146e0193816d8064e16160193865e8064e130e019384098064e1462019383bd8064e00da0ed680b9c332402e705fd00b9c134402e7004d00b9c28ac02e70f8100b9c17ec02e7009500b9c3abc02e704cf00b9c379402e7068700b9c0bf402e705e300b9c186c02e701ad00b9c3c9c02e705db00b9c077402e709f300b9c05cc03270a2d00c9c3e1c032701d100c9c30b40327091f00c9c3e9403270a3700c9c28c4032709e307a4405ce1f02017382f3805ce03ba01738301805ce19920173852c805ce183e017382f5805ce19ee017382f1805ce0c36017384ec805ce13ba017382fe805ce09a201738026805ce14560173811c805ce0bf60173804a805ce1d5e0173804b805ce0122017386f2805ce065e01738762805ce09760173825c805ce0962017387c7805ce02e6019380c98068e032a01a380c88068e034a01a385358068e049601a385188068e146e01a380cf8068e034607e080eec332403bb05fb00eec1a1c03bb05fd00eec06b403bb0f2700eec176c03bb0f8100eec296403bb0c1f00eec17ac03bb0cf700eec178c03bb061b00eec276403bb09dd00eec134403bb004d00eec28ac03bb023900eec1b2c03bb05e700eec025403bb0eaf00eec025c03bb009100eec133c03bb0de500eec0cbc03bb0ec500eec12e403bb04b100eec12ac03bb01dd0127c0ba4049f0f8f0127c05cc049f01930127c0654049f01910127c092c049f0a370127c068c049f08f90127c0b84049f092106424092e05d2024b800d8092e107e024b86078321203bb0cc900eec276403bb0a2b00eec0cbc03bb02fd00eec28b403bb0f8700eec08f403bb01d100eec3cf403bb0f4b00eec3e9403bb0a3100eec28dc03bb09e307a4406b61f0201ad82f1806b60c3601ad8664806b613b201ad852c806b60bfa01ad8268806b6009a01ad8515806b6047201ad82f3806b60bf601ad804a806b61d5e01ad859d806b60bc201ad8048806b6099e01ad86f2806b6065e01ad8196806b6096e01ad817e806b6035a01dd81748077603ca01dd811e8077603a201dd87c3807761f4a01dd87a580776061e01dd879f8077605b601dd858580776146e01dd85398077613c601dd85188077617b601dd852080776180201dd831a807761e82060280d6c3324035b0f8100d6c2964035b0c1f00d6c17ac035b0cf700d6c178c035b061b00d6c2764035b09dd00d6c17f4035b04d100d6c0134035b0a2b00d6c08e4035b06cb00d6c179c035b05fb00d6c0254035b0eaf00d6c025c035b009100d6c133c035b0de500d6c0cbc035b0ec500d6c12ec035b04b900d6c12c4035b04ab00d6c0bf4035b0a2d00d6c3e3c035b019b00d6c28dc035b017300d6c064c035b019500d6c0694035b01a300d6c23e4035b02e100d6c3214035b092100d6c067c035b07e103014068e0bc601a382f28068e1bca01a380b88068e033e01a385188068e14d601a3849b8068e0c0601a386c78068e04620e0c80b9c279c02e7076500b9c293402e7017500b9c05cc0347017100d1c0c94034701a100d1c17b40347023100d1c1a24034705ff00d1c1f3c13e501a182f1806860bca01a184208068610be01a180c18320a033f01ef00cfc3794033f052d00cfc1f2c033f0af700cfc1b24033f01ad00cfc3764033f07bb00cfc070c033f0d0300cfc2a4c033f0b2303004066e05e2019b84ec8066e14b2019b82f38066e065e019b800d8066e13c6019b80bb8066e1462019b80cd8067e14e6019f85018067e0cfe019f81708067e0f56019f84f98067e05b2019f83b08067e1de6019f802181d9a0337001b00cdc0b94033701d300cdc075403370b6100cdc2bdc03370d0300cdc010c03370ef500cdc25640c050177800182f7a009b02390026c3e04009b0cc90026c17f4009b0b3b0026c1784009b05dd0026c1764009b05fb0026c0254009b0eaf0026c025c009b00910026c133c009b04d10026c3794009b0ec50026c1a1c009b04b70026c12c4009b04ab0026c0bf4009b05d70026c18cc009b0f450026c176c009b0ca50026c177c009b05e30026c2964009b09d90026c186c009b004d00bbc032402ef012b00bbc05dc0337063500cdc3ccc03370e0700cdc08ec0337020100cdc0b6c03370af900cdc2c2c0337091900cdc242c03370f8f00cdc066c033f019f00d0c29340343032500d0c0fe403430a9f00d0c149403430b5500d0c223c0d39019f82f18067e0bca019f84ec8067e13ba019f84e48067e1bca019f87be8067e1476019f84208067e151a019f80218067e107e019f85ea8067e18f6019f80198201a03370f8100cdc3324033705e300cdc186c033709e300cdc17ec033705fd00cdc025403370de500cdc0cb40337019100cdc067c0337095900cdc1d34033700e100cdc033c1109019781908065e02e20197860c817fa02ef05d700bbc176c02ef05df00bbc276402ef09e700bbc277402ef09c900bbc179c02ef05dd00bbc176402ef004700bbc04bc02ef017700cbc17bc032f023d00cbc242c032f002300cbc3e14032f08e700cbc08c4032f006d00cbc1f940c05017782f6805de008e017782eb805de0bb6017782ef805de0bc6017782f2805de0d96017787be805de02ce01778190805de0462017780b9805de02e201778301805de0d12017782ff805de0fca017782c8805de0e46017780cb805de00da01778743805de182e01778448830ca02cf02f700b3c177402cf05d900b3c3e1402cf0c4300b3c01e402cf0c4100b3c242c02cf02db00b3c066c02cf091900b3c07a402cf076500b3c0c3c1add) (ReplayFast.packedGroup 3 0x1dd810781c52035b098700d6c204c035b076d00d6c01b4189501a580b98069605fa01a5825b80696199201a582fd806960bfa01a5826880696099e01a5804880696012a01a5875780696047201a58026806960bbe01a58343806960bb601a5840f806961e4e01a5865280696032601a5801b8069605d201a58515806960d9601a587628069603aa01a5854980696120e01a582dc806960ae601a581fc80696130e01a58409806961e6a01a5808e806960232046c80d1c28ac034701ed00d1c0b8c03470f7305a34012e0d9205a6801bc0ba4006f0cc9001bc17ec006f05fd001bc1a1c006f05df001bc176c006f081f001bc3294006f0f27001bc0134006f0239001bc1b2c006f0095001bc0244006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1a5811c80696009a01a580b9806960bbe01a58343806960bb601a5840f806961e4e01a5865280696032601a5817480696145601a5836580696065e01a5825880696146e01a5801b8069603da01a582968069610da01a5802580696034601a5857b80696034a01ad8681806b6038601ad83dd806b605aa01ad828c806b6035a01dd811d807761c8a) (ReplayFast.packedGroup 1 0x1a5817e80696096e01a58664806960bf601a582fe8069609a201a5826780696012201a5804a806961d5e))))
def a3 : List (Nat × Nat) := [(27,0x32e03381760b804c00f403e011), (37,0xce05c028013c09d04c824011e08a), (38,0x5d106702ec17003d), (179,0x18d8ba20d406082f81760b6054027010808003f81d80dc04f01f00e006e03201800bc04c01c), (185,0x197419c0bb05c01fc0dc03d), (187,0x5002780dc06002900f8064028011), (201,0xc685d00e283501820bc05d82b415006e01f00e806e030014809003c01c), (203,0x1dac1fa0f007783141820b805401fc0ee037), (205,0xd6065d2e807141a80c105e02ec13a07c02f013c07c03a01c00dc060029010007c028011), (207,0x1da41c80d406283041760b804e826412208403e01e0082030), (208,0x3b5197438a07f03d81980c8056), (209,0x5d006283041700b604f026410a01c), (210,0x3381760b804801fc0dc03d), (293,0x5d008f044018209d02f013c07c037018008003e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f85158053e0636014f80718053e051e014f80a38053e1846014f83628053e18d6014f80a48053e0d0e014f86d38053e0bbe014f82ed8053e103e014f810c8053e1f02014f86288053e0472014f83658053e065e014f80d18053e0d82014f811f8053e08de014f85ca8053e1d1e055480a4c0b24029302c3048e4051e0636014787c08051e1992014782fe8051e099e014782fd8051e065e014783438051e028e0149830d805261002014982f180526049e014982ef805260bb6081e80a3c0bf4028f0cc900a3c3b14028f05fb00a3c17f4028f009500a3c3abc028f04d100a3c0134028f0a2b00a3c0204028f031b00a3c038c028f023900a3c3e04028f0b3b00a3c1784028f009100a3c133c028f0de500a3c1a1c028f04b900a3c12c4028f014700a4c207c029305db00a4c18d4029305df00a4c08ec029305e300a4c279c02930a5900a4c2764029305e500a4c220402930c6b00a4c085402930eb100a4c353402930a2d00a4c0b6c02930af900a4c3e3c02930a3700a4c066c02930f2d00a4c0524029f0a3100a7c2c6c029f052d00a7c2bcc0095014987a1805260086093680a3c28ac028f031b00a3c038c028f0b3b00a3c1784028f0de500a3c0cbc028f024f00a3c204c028f063500a3c177c028f0f2700a3c178c028f09e700a3c2964028f0c1f00a3c1794028f05eb00a3c2204028f0c6b00a3c0864028f014700a4c2474029302c300a4c08fc029305e300a4c1794029309c900a4c28ac029308cf00a4c28fc02930b3700a4c209c0335014781978051e172a014781648051e1d1e09f28071c17b401c705ef0071c3b2c01c70e250071c0ab401c7023f0071c3d9c0e4100818664802060bfa0081826880206009a00818515802060472008187c0802060bf60081804a802061d5e0081859d802060bc20081804880206099e008186f280206065e00818762802060d0e0081825c8020609620081817e8020602e60081818d80206010200e3851b8038e03ba00e381278038e144200e380a48038e100200e384098038e0c6a00e380a38038e029a00e380718053e0bbe014f87938053e182a014f80cd8053e145a014f810c8053e047a026880a4c3e0402930cc900a4c17ec029305fd00a4c3b140293015300a4c053c029301490135c0a3c04d7085d0135c09ac05230b950148c1b841b8d028f87c080a3e0c36028f866480a3e065e028f819680a3e0d62028f805780a3e1012028f82d18204204d70f810135c332404d701530135c314404d701490135c053c04d7031b0135c17ec04d705fd0135c025404d70eaf0135c0cbc04d70ec50135c2e0404d7085d0135c0b2404d70b950135c3a3c0aa9026987c0809a602e602698664809a6065e026982fd809a60bfa02698267809a60636026980ee809a6049e02698510809a6009a02698040809a6146e02698268809a614560269811c809a6012a02698757809a61676026982f0809a60122026986f2809a61d8a02698343809a6097202698258809a605fa026982f1809a613ce026986d6809a60bca0269830d809a60c6a026980a3809a6029a02698071809a61e4e0269842f809a6182a026980cd809a60bda0269816482cda049f023b0127c083c165901dd802680776010201dd851b8077602e601dd818d80776065201dd8664807760bfa01dd826880776145601dd811c807761f0201dd859d807760bc201dd82ee807760bf601dd804a807761d5e01dd804880776099e01dd86f280776065e01dd8762807760d0e01dd825c80776096201dd817e80776103e01dd82ed807760bbe01dd82f18077613ce01dd84ec807761b5a01dd85a1807760bca01dd830d807760c6a01dd84f180776028e01dd80a68077601c601dd811d8077610be01dd860a807760bda01dd810a80776059201dd8797807760d8201dd859b80776184201dd851880776033601dd836880776101a01dd87ac8356a010301730040c0c6c01030f810040c3324010305fd0040c2cec010305e10040c17ec010306870040c020403bb081f00eec176c03bb05df00eec296403bb09d900eec36b403bb063500eec08ec03bb021300eec2be41a9900818664802060bfa0081826880206009a00818515802060bf6008180f78020602e60081818d8020604720081804a802061d5e008182678020605fa0081810b8020619e2008180d280206010201dd87b58077615f2073c8040c3324010305fb0040c085c0103032f0040c0bf4010305fd0040c134401030a2b0040c06c401030c710040c3294010301ef0040c025401030eaf0040c37140103008100eec36fc03bb068f00eec36f403bb055500eec2f4403bb09d500eec1504170d01a580f780696047a01a580e88069610d60f4a8040c3e0401030a210040c3324010305fb0040c085c0103032f0040c0bf4010305fd0040c134401030a2b0040c06c401030c710040c3294010301ef0040c025401030eaf0040c3714010307270040c1b24010305170040c3214010304030040c0204034b05df00d2c178c034b09e700d2c36b4034b05e500d2c186c034b0a4900d2c109c1a2900818664802060d96008182fd802060bfa0081804a80206012200818196802060d0e00818258802060956008182ed80206130e00818409802061e4e0081803d802061702008180408262202e70cc900b9c17f402e704d100b9c013402e70a2b00b9c08e402e706cb00b9c17ec02e7009500b9c3abc02e7009100b9c133c02e70de500b9c0cbc02e7068700b9c12e402e704b700b9c12c402e704ab00b9c0bf402e7017300d2c177c034b05db00d2c207c034b0f2700d2c3294034b019300d2c0ba4034b01a500eec07bc03bb021700eec06c403bb0cf100eec31c403bb01ad00eec261c03bb081300eec371403bb0af700eec01f403bb02db00eec1b2403bb08e700eec321403bb0083003d401f61b7e007d8384801f61b7a007d816a801f61462007d8642801f60e92007d803e801ea035b021700d6c3324035b032f00d6c0bf4035b01b100d6c31c4035b0f6b00d6c2be41c91) (ReplayFast.packedGroup 3 0x14f82ef8053e0bb6014f840f8053e1036014f81478053e0cf2014f86118053e10de014f83628053e18d6014f810c8053e0292014f80a78054e145a0153811e82cda029f0ec500a7c3324029f05fb00a7c0204029f081b00a7c19e4029f086f00a7c0bf4029f05fd00a7c0254029f0eaf00a7c1344029f004d00a7c28ac029f031b00a7c038c029f028f00a7c051c029f0c2300a7c1b14029f0c6b00a7c0524029f068700a7c369c029f05df00a7c176c029f081f00a7c0ba4029f014f00a9c00dc02a70a3700a9c28fc02a701ef00a9c3d7c02a7023f048e4053e1d8a014f86648053e0bf6014f80408053e1036014f833c8053e10de014f817e8053e0bfa014f804a8053e1d5e014f82688053e009a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xda700a9c177c02a705db00a9c207c02a7021900a9c0cbc02a7023f00a9c093402a7023d00a9c247402a70b9500a9c3cbc02a7029b00a9c3d7c02a70e8f00a9c1bac0e01014f83438053e1992014f817e8053e1d8a014f82fd8053e0bfa014f804a8053e1d5e014f82688053e009a014f85158053e0102014f818d8053e01c6014f80a38053e1b4e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14700a9c053c02a7015100a9c052c02a70c2500a9c052402a7068700a9c0bf402a705fd00a9c025402a70eaf00a9c134402a7004d00a9c28ac02a7031b00a9c038c02a7) (ReplayFast.packedGroup 0 0x2a70ec500a9c332402a705fb00a9c020402a7))))))
def a4 : List (Nat × Nat) := [(62,0x2e803901a80c505e02d81600a004f027412208e04600f80700370190098040014), (64,0xce05d82e00fe03d), (113,0xed61c507703501820bc05d82740fc07c), (163,0x19c0bb05c01bc07a02e), (164,0xe7e10107883040fc07c), (167,0x19c0bb05c01bc09c03d), (169,0x3c419c0bf05d82e00de03d), (210,0xd406082f01760ad04f827412203a), (214,0x65c06082ec15e0ad04e824408203d), (295,0x3b818a0c105d82bc15a03a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8170803b612420c84803ec0ba400fb02db003ec006400fb0a37003ec07bc00fb0217003ec06c400f90033817e800ce199200338762800ce0bf6003382fe800ce012a00338757800ce09a200338026800ce145600338040800ce01c600338420800ce19ee003380a3800ce0472003387c0800ce012200338267800ce065e00338343800ce096e003380a8800ce006600ed8076803c601ce00f182ef803c60bb600f18409803c6049e081e8073c0ba401cf01470073c332401cf05fd0073c134401cf004d0073c28ac01cf02390073c3e0401cf05fb0073c025401cf0eaf0073c024401cf0de50073c0cbc01cf05e30073c277401cf0a590073c276401cf09e50073c3e3c01cf05e50073c383401cf06750073c039c01e308850078c033401e307610078c1d7c01e302e10078c321401e302e5053940336199200cd82fd803360bfa00cd804b80336012a00cd81968033601d200cd80b08033601c200cd806681d6201cf0cc90073c3e0401cf09dd0073c276401cf004d0073c178c01cf05e50073c383401cf06750073c3e3c01cf09e50073c296401cf09e70073c272401cf01470073c17f401cf04d10073c28ac01cf02390073c17ec01cf00950073c3abc01cf00970073c024401cf0de50073c0cbc01cf0ec50073c12e401cf0efb0073c039c01e300e90078c039401e3016b0078c29ac01e3024b0078c32c401e30a310078c067c146d00ed8268803b6145600ed8664803b6167600ed82f0803b6099e00ed8197803b605fa00ed8516803b6163200ed87c3803b61eba00ed811e803b603a200ed8686803b61e7e00ed830e803b61f4a00ed83a0803b6123a00ed8076803c6161600f18409803c60c6a00f181f9803c60bbe00f187a0803c6172a00f1852c8155200670cc90019c17f4006704d10019c013400670a2b0019c3e04006705fb0019c025400670eaf0019c133c006706870019c0bf4006700f10019c207c006705db0019c177c006709e50019c05cc00670a310019c2c6c006700310019c28b4006702330019c247c18bd00318664800c60bfa00318268800c6009a00318515800c60a5a0031817e800c60bf600318267800c6012a00318757800c60bc6003182f2800c61c1a003187ab800c61f02003184ec800c613ce003184ee800c6139200318420800c60bd2003180a3800c604720031804b800c60122003186f2800c6065a00318174800c61f1e00318027800c60066003180188070e1bf201c386418070e18f601c381848070e113a01c380938070e12fe061c8027c2104009f08430027c25a4009f07610027c013c0387005100e1c01ac0387069b00e1c20f40387006103a9405ce05fa01738664805ce0bf6017382fe805ce099e0173804a805ce1d5e01738026805ce09a201738515805ce0d0e01738078805ce103e017382ed805ce0bbe017382f1805ce0bca01738706805ce1eae017387c0805ce13ca017384ec805ce028e0173811c805ce038601738015805ca038704d100e1c28ac0387009700e1c02540387009100e1c133c03870de500e1c3324038702fd00e1c28b403870b1900e1c3e1c03870f5d00e1c08f4038701d100e1c0c3c03870d0d00e1c3d2c03870f47051b403c6108200f180a3803c6199200f182fe803c609a200f18026803c6145600f187c0803c60bf600f1804a803c61d5e00f1804b803c6012200f18267803c61bca00f1817e803c601e201c385168070e163201c387c38070e1eba01c381198070e047a01c380e88070e034a01c384358070e061e01c386868070e1e7e01c3830e8070e1a0601c387d28070e146e01c387c98070e01de01c382b28070e197a01c385188070e1e8e0f528078c332401e305fb0078c17f401e30ca50078c0bdc01e308410078c051c01e3004d0078c08e401e306cb0078c025401e300910078c12c401e304ab0078c0ba401e300230078c03c403870a3100e1c32140387017300e1c177c0387098700e1c1dec03870083003d405ce0046017380a3805ce0472017387c0805ce1992017382fd805ce0bfa0173804b805ce012a01738048805ce1bca0173825c805ce0bc6017384f3805ce1f1e017382f2805ce14c2017384b4805ce15ae01738611805ce02c201738028805ce110a0173856e81aba01e302e90078c332401e305fd0078c134401e3004d0078c28ac01e302390078c1b2c01e305fb0078c025401e30eaf0078c0cbc01e302fd0078c0b8c01e301ed0078c14b401e301a30078c21b401e30af70078c1b2401e301530078c28dc01e300f100b9c05cc0387090700e1c340c038701c300eac0a14197901738011805ce05d201738664805ce0bf6017382fe805ce194a0173817b805ce028e01738268805ce009a01738515805ce0472017387c0805ce0bce0173804a805ce1d5e01738564805ce012e01738048805ce1bca01738197805ce065a0173817e805ce1d520173830e805ce1e6a017384d0805ce13ae01738452805ce03aa017382ef805ce1a06017387b78180a02a701ed00a9c085c02a701b100a9c370c02a70c7106de40546145601518365805461592015186f280546065e0151833c805460bca015184f0805461056015182f1805460bbe015182ed80546103e0151879380546194a01518127805460326015184c3805461026015181748054600460151833b8054617ce015185fe805461e6a0151809c805461462015180cf828da029f0c6d00a7c3b741a21014780408051e1992014782fe8051e09a2014780268051e1456014782fd8051e012a014787578051e1d8a0147817e8051e0636014780718051e028e014f80a78054602a2015380a58054e028a015386128054e02a601738636805ce1dba0d1080a9c051c02a7014f00a9c054402a70cc900a9c052c02a70c2500a9c1a1c02a702fd00a9c3b1402a705fb00a9c17f402a7009500a9c3abc02a704d100a9c013402a70a2b00a9c020402a7031b00a9c038c02a70da700a9c177c02a705db00a9c207c02a7021900a9c052402a7015300b9c1b0402e70a3f00b9c00dc166d) (ReplayFast.packedGroup 3 0xf185ca803c605c600f18681803c61ede0dc68076c0ba401db00470076c01f401db077b0076c01b401db00830076c251c01db007b0076c204401db02e10076c24841909003380a3800ce010200338664800ce0bfa00338268800ce009a00338515800ce047200338365800ce1f02003382fd800ce012a00338757800ce012e00338048800ce099e003386f2800ce065e00338196800ce1d8a00338343800ce09720033825b800ce096200338255800ce05fa00338071800ce029e00338019803b60c3600ed8628803b60bc600ed82ef803b60bb600ed840f803b61e4e00ed8652803b6049e00ed80c9803b6130e00ed8400803b605d200ed803e803b60ef600ed8041803b611ee00ed803d803b61022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf182fd803c6012a00f18757803c6012200f18267803c61bca00f18197803c61d8a00f18343803c6097200f1825b803c6096200f18255803c605fa00f1830d803c618a200f182f1803c60bbe00f182ed803c6103e00f18793803c6194a00f180c9803c601da00f18400803c61ca200f18692803c61ed600f1851b803c608de00f1801b803c61526) (ReplayFast.packedGroup 1 0xf180a3803c6010200f18664803c60bfa00f18268803c6009a00f18515803c6047200f18365803c61f02))))
def a5 : List (Nat × Nat) := [(24,0x76a376997419c0bb05c028013205002780f405e01f), (25,0x1cfc1e00ee06702ec17003d), (39,0x1da8d5e55403701900bc03e01b80c005e02000f805801c004), (62,0x17401c80d406283041780b6056827407c03801b80c805e026010007c02800f), (102,0x23e0ce03881b80bc050027813407a00e), (115,0xed476932e83381760b8038813c07a01f), (118,0xd0c5d0072035018a0c105e02d815a09d03700f807003701900c005e029012008003e014), (120,0x1de0ce05d82e009c03d), (163,0xce05d82e00de03d), (167,0x3b51cfc1e0070), (169,0x1a80c506082f015a09d04c824411c084)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318757800c6065e003180188013e05b6004f80118013e0036004f84098013e146e004f82ef8013e03de004f810f8013e1b8a004f852c83762006300370018c0ba4006301470018c3324006305fd0018c13440063004d0018c28ac006302390018c1b2c006305fb0018c0254006300910018c1a1c006304b70018c12c4006304ab0018c00c4009f05df0027c176c009f08130027c3c9c009f00470027c239c009f006d0027c020c009f076d0027c01ec009f02d50027c0b84009f07bb0642400c6006e00318174800c6019a00318019800c6028e00318040800c61992003182fe800c609a200318026800c614560031811c800c61f02003182fd800c6012a00318757800c60122003186f2800c61d8a00318343800c605fa003182f1800c613ba003184f3800c61f1e003182f2800c60cf200318067800c6146e003180f7800c61d72003182f7800c6123a00318420800c61c1a00318797800c61ebe0031830e800c607e6003184e5800c6009e0031801883212019f0f8f0067c3324019f0f810067c2774019f00370067c0ba4019f01470067c17f4019f04d10067c0134019f0a2b0067c08e4019f05fb0067c0254019f0eaf0067c2cec019f05e10067c0244019f04cf0067c3794019f0ec50067c1a1c019f04b90067c12c4019f02fd0067c066c019f0f270067c18d4019f0f350067c127c019f0a290067c1754019f00bd0067c27e4019f07610067c1d7c019f024b0067c2bf4019f00690605402f61f0200bd8664802f613c600bd82fd802f60bfa00bd804a802f61bca00bd8196802f6008600bd8074802f60ea200bd83a6802f601c200bd806f802f6019e00bd805e82212006f02e9001bc3b14006f0cc9001bc17ec006f0081001bc0334006f0033001bc0524006f05fd001bc1344006f004d001bc28ac006f0239001bc3e04006f0095001bc3abc006f0091001bc3794006f02fd001bc08ec006f0215001bc25f4006f025d001bc1b04006f08cf001bc28dc006f0b1b001bc2cbc006f00370073c178c01cf0a590073c3e3c01cf061b0073c348c01cf083f0073c006c01cf00e30073c010c1e8500cd80a380336199200cd82fe8033609a200cd802680336145600cd811c803360d9600cd82fd80336012a00cd875780336159200cd804880336099e00cd86f280336065e00cd8196803360d0e00cd825c80336096e00cd825880336095600cd817e8033610de00cd8705803360cf200cd866e80336145200cd82f28033613d600cd84d58033613c200cd840d803360baa00cd82f18033615fa00cd82ef803360bb600cd840f803361e4e00cd865280336032600cd833b803361b1e00cd807680336133e00cd840980336008600cd80d680336146e00cd84ac8033610b208828019c3324006705fd0019c13440067004d0019c28ac006705fb0019c025400670eaf0019c133c0067032f0019c0bf4006700330066c033401cf0a2d0073c2c6401cf0f870073c074401cf0d0d0073c3e9401cf07410073c2c2c143900cd80198033601e200cd80a380336199200cd82fe8033609a200cd802680336145600cd811c803360d9600cd82fd80336012a00cd8048803360d0e00cd825b80336096200cd82558033605d200cd80a880336004600cd80668039e0bbe00e782ed8039e1e4e00e780238039e11ce00e780368039e010600e783b68039e00f600e7816a8039e05c200e783dd83212019b0cc90066c17ec019b00330066c0544019b02f70066c2874019b023f0066c03c4019b00230066c33dc019b01470066c0204019b05fd0066c1344019b004d0066c28ac019b02390066c1b2c019b0f810066c0254019b0eaf0066c025c019b00910066c3794019b032f0066c3b14019b04b90066c12c4019b04ab0066c0bf4019b05e30066c3e3c019b05e50066c19e4019b00cd0073c29fc01cf0c6b0073c241401cf0ecb0073c389401cf0d710073c34a401cf05ff0073c36ac01cf0c150073c039c02d7084300b5c2e5402d70f6900b5c187402d70d1500b5c27cc02d7060d00b5c326402d7060b00b5c3cf402d700eb00b5c22b4146100e7853f8039e0bc600e782f28039e199200e787c08039e13ba00e784e48039e004600e782fd8039e0bfa00e7804a8039e012200e786f28039e0d0e00e781ec8039e06b200e785148039e0baa00e781fe8039e15fa00e784e58039e180600e780358039e01d200e783a98039e0a0600e08066c3e3c019b01470066c0204019b004d0066c08e4019b0f810066c3324019b05fb0066c17f4019b00950066c3abc019b00970066c3794019b0ec50066c0bf4019b00e70066c2794019b05ed0066c3b2c019b0e250066c35c4019b0d290066c17fc019b00cd00b5c32c402d70bf700b5c05ac1df100cd8664803361f0200cd84f28033605d200cd82fe8033609a200cd8515803360bce00cd82fd80336012a00cd875780336012200cd86f280336065e00cd830180336110a00cd879e80336019a019f864281d8202e7013905f3405460066015187c0805461992015182fe805461676015182f0805460d0e015180a8805ce103e017382ed805ce0c6a017382ef805ce14b201738692805ca02a3003300a8c03c402a30cf700a8c020402a30cc900a8c17f402a304d100a8c013402a30a2b00a8c08e402a30f8100a8c17ec02a3009500a8c3abc02a30b3b00a8c178402a3009100a8c133c02a30de500a8c3b1402a3068700a8c12e402a304b100a8c0bf402a3015100cfc177c033f0a5900cfc3e3c033f017300cfc08fc033f0d2500cfc18d4033f0f2700cfc066c033f0a3f00cfc3b2c033f00e700a7405ce006601738078805ce19ee01738040805ce0bde017380738246a02a302e900a8c00cc02a300f100a8c33dc02a3008100a8c332402a305fd00a8c134402a3004d00a8c28ac02a305fb00a8c0cbc02a3068700a8c0bf402a3081300a8c226402a30f6b00a8c080402a30a9b00a8c349402a30de300a8c17bc02a3091b00a8c2be402a300e700a8c28dc02a3003700a8c07b402a3052d00a8c21b40095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x37811e800de03a20037850b800de1a1a00378681800de0e82003787a5800de1e7e0037810c800de043a0037810a800de0aca0037851b800de197a003781fd800de07fe003781f9800de101a00378518800de01de0a408018c051c00630cc90018c17f4006304d10018c013400630a2b0018c08e4006306cb0018c3e04006305fb0018c025400630eaf0018c024400630de50018c0cbc006306870018c12e4006304b70018c12c4006304ab0018c0bf4006300370018c00c4009f061b0027c3144009f08010027c178c009f05df0027c176c009f081f0027c03b41e4d0031801b800c605d200318066800c6006600318664800c60bfa00318268800c6009a00318515800c61f02003182fd800c6012a) (ReplayFast.packedGroup 2 0x318664800c60bfa0031859d800c60bc2003182ee800c60bf60031804a800c61d5e00318048800c6099e00318268800c61bca00318197800c61d8a00318343800c605fa0031811c800c6009a00318515800c60102003180a3800c6019a00318019800c6029200318018800de145a0037858c800de1f0e003787ae800de0466))))
def a6 : List (Nat × Nat) := [(24,0x6702ec17003d), (94,0x65d08f83380dc05e02780f402200e), (185,0x7903881b808203701780a404800e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32f001bc0bf4006f02f7001bc2d54006f024f001bc0804006f0c9d001bc0a04006f01b1001bc06cc006f031b001bc348c006f0237001bc31e4006f02db001bc1834006f02e5001bc0c94006f0b61001bc0584006f0195001bc02f4006f0cb5001bc29340699003387c0800ce0bae003382ed800ce0bbe003382f1800ce0c3600338017800ce1f1e00338664800ce13b20033852c800ce0bfa0033859d800ce0bc2003382fd800ce0062003382a3800ce0c6e003382ee800ce0d0e003387a2800ce0c6600338124800ce04a2003382a5800ce0a9a00338299800ce0a76003382ec800ce012a00338757800ce012e00338048800ce099e00338268800ce1bca00338197800ce1d8a0033825b800ce096200338255800ce05fa00338064800ce121200338095800ce0056003386dd800ce025e00338799800ce00ee0033831a800ce15f200338106800ce16aa0033811b800ce111e0033829081a72005f0cc90017c17f4005f05fb0017c00c4005f02490017c0944005f05490017c151c005f054d0017c3e04005f0b3b0017c1784005f05dd0017c1764005f00950017c3abc005f00970017c0244005f04cf0017c1344005f0de50017c3b14005f06870017c12dc005f04b10017c12ac005f00330017c175c005f06330017c3d14005f05db0017c18dc005f05df0017c178c005f0a590017c2764005f061b0017c00bc006f00c9001bc242c006f012b001bc00d4006f08a3001bc18d4006f012f001bc17bc006f05ff001bc05c402cd0035858583272005f0cc90017c00cc005f05d70017c176c005f05df0017c3e04005f0a590017c307c005f05eb0017c178c005f061b0017c1794005f09d90017c17f4005f0b3b0017c1784005f05fb0017c00c4005f05470017c18dc005f05dd0017c1a1c005f0f450017c18cc005f02510017c152c005f054d0017c14cc005f053b0017c1764005f00970017c0254005f00910017c133c005f0de50017c0cbc005f04b90017c12dc005f04b10017c00bc006b02f7001ac2d54006b024f001ac0804006b0c9d001ac0a04006b02d9001ac06c4006b01b3001ac0c6c006b0d23001ac31e4006b02db001ac2c2c006b0915001ac1834006b0c87001ac0c94006b0911001ac000c006b0f97001ac22ac006b08f5001ac0644006b015d001ac01d4006b0cb5001ac1df41235002f87c0800be0066002f82eb800be0bb6002f82ef800be0bc6002f830d800be1992002f82fe800be1676002f82f0800be0bf6002f8018800be0a8e002f831b800be0bba002f8343800be1e8a002f82a5800be0bb2002f804a800be1bca002f825b800be0c6a002f8017800d612220035801a800de006e004d848a80136003a004d876b8013600aa0f96801bc3324006f0f81001bc175c006f05db001bc177c006f09d9001bc2964006f05fd001bc2cec006f05e1001bc1774006f0687001bc18cc006f05fb001bc0944006f0253001bc1524006f053d001bc0254006f0eaf001bc0cbc006f02fd001bc06c4006f0dd9001bc3aac006f0dbf001bc1a3c006f0c73001bc36e40dd900358017800d61992003582fe800d61676003582f0800d60bae0035831a800d60bf600358018800d60a92003582a3800d60c6e00358451800d61f02003582ed800d60bbe003584ec800d604a2003582ee800d60d0e00358319800d60a7600358498800d615ee0035852c800d61e8a0035804a800d60a6600358255800d6049200358048800d60a7e0035825d800d6012e0035812a800d60b7e0035830f800d60ba6003582e8800d60b9e003582e6800d60b920035832a800d60c9e00358324800d61bca00358129800d609720035829e800d60c4200358315800d60a9600358757800d6065e0035825b800d605fa0035816d800d61bea003587aa800d60a360035828e800d6036200358345800d61d5600358201800d60c7e00358320800d60e0e00358179800d618e600358323800d60c5a003586dc800d60dda00358137800d61e7200358326800d60c4a00358329800d6006a003782e3800de0c8605ca8017c3324005f05fd0017c2cec005f05e10017c175c005f06350017c17ec005f00310017c1524005f05470017c18dc005f08a30017c0254005f0eaf0017c00bc006f0d03001bc0c1c006f0f81001bc176c006f05df001bc2764006f0251001bc1774006f0687001bc18cc006f053b001bc24c4006f0af7001bc178c006f061b001bc3d14006f0249001bc094c006f054b001bc14f4006f0533001bc025c006f0091001bc133c006f032f001bc12dc006f04b1001bc12ac006f02fd001bc0744006f0f4f001bc2124006f01a5001bc0724006f0f01001bc08dc006f030f001bc3434006f0da1001bc1594006f0569001bc27cc006f060d001bc3284006f0325001bc0bcc006f0dd7001bc0b6c006f0f55001bc26c4006f07e9001bc310c006f0315001bc0664006f0505001bc1c2c006f0763001bc0c14006f05ef001bc344c01d500338664800ce0bfa003382fd800ce006200338124800ce04a6003382a5800ce0a92003382a3800ce0a7a00338299800ce1f020033804a800ce1d5e00338267800ce09a2003386f2800ce065e00338343800ce096e00338258800ce05fa00338515800ce146200338516800ce0466003380e8800ce1a06003387d2800ce0e82003387a5800ce1e020033811b800ce0e560033816d800ce161600338579800ce146e003382c6800ce05b2003383da800ce006600378400800de1f3a003782ed800de130e00378793800de000608f48019c0bf400670cc90019c0cbc006705fd0019c134400670a2b0019c17ec006700310019c094c00670a2d0019c0744006707410019c14f4006704cf0019c025400670eaf0019c3e9400670af30019c2bdc006702330019c151c0067053b0019c092400670f4b0019c28dc006702db0019c3e8400670b0b0019c3e1c00670f3f0019c340c006708490019c152c00670a310019c3e0400670b3b0019c178400670f530019c177c00670f950019c278c006709f30019c18d41e81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5d70019c18cc00670f450019c176c006706370019c177c006705e30019c279c00670f8f0019c17940067061b0019c00cc006f00370026c18d4009b004d0027c0c6c009f09bd0027c038c14a5004d80118013611ce004d85fe8013600d6004d8034801360ebe004d8172801360e56004d816c801360362004d84898013613c6074c801bc00cc006f0f81001bc175c006f05db001bc177c006f05e3001bc186c006f05e5001bc00bc006f0f8f001bc3324006f09d9001bc2964006f05fd001bc2cec006f05e1001bc17ec006f0031001bc151c006f0637001bc1774006f0687001bc3d14006f0633001bc0924006f0251001bc1534006f0533001bc14ec006f0097001bc0254006f04cf001bc3794006f) (ReplayFast.packedGroup 2 0x378518800de05d200378642800de14c200378023800de00fe007a8019c00bc00670cc90019c17f4006705fb0019c00c4006702530019c152c006705470019c14f400670f810019c2cec006705e10019c1774006705d90019c025400670eaf0019c024400670de50019c3b14006706870019c0bf40067))))
def a7 : List (Nat × Nat) := [(23,0x6702ec07a01e), (25,0x2e8833817603d), (26,0xe406082ec1600af056827c10803a), (27,0x5d005b02600bc03e01c00dc06402f014808003e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3384ec800ce0d0e00338793800ce09a200338515800ce00620033851b800ce0036003384f1800ce041e0033817b800ce183e003382f5800ce0bca003384e4800ce0122003386f2800ce065a0033825c800ce096200338001800ce02ee003385f7800ce1f2e00338455800ce15b60033840a800ce13de0033818a800ce03220033802a800ce02ba00338249800ce005200338270800ce061200338062800ce1b1a003386a9800ce0eda00338727800ce110a0033818d800ce1a4a0033827f800ce196a003387a6800ce0f820033860a800ce12360033822c800ce0cc6003380c182b32006308170018c3794006301ef0018c2e8400630af90018c054c006305550018c180c00630dd90018c28c400630b950018c2efc00630b23022e400be1f02002f8664800be0bfa002f859d800be0bc2002f82ee800be0bf6002f804a800be1d5e002f804b800be0122002f8267800be09a2002f86f2800be065e002f8762800be0d0e002f825c800be0962002f8255800be05fa002f8018800be0a9a002f82a3800be0a92002f82a5800be04a6002f8128800be0492002f8017800ce05d2003380198011614560045851880116008a004780238013e0bc6004f84ee8013e13ce004f852c8013e13b2004f87c78013e0bca004f830d8013e183e004f833c8013e0bd6004f802780146103e00518406801460c6e005180cd80146190a0051851b8014615f2005186ba801461a9a005186df8014606360051869280146060a005186dc801461b7600518420801461c1a005180a78014610860051830e801461b1e005186608014612ae005185738014616ea005186418014601d2005180ca801461d7e00e08027c3e04009f06870027c3324009f05fd0027c17ec009f00310027c00bc009f02e90027c00cc009f00450027c011c009f05e30027c186c009f0f8f0027c2964009f04d10027c28ac009f02490027c0944009f05330027c14ec009f00910027c133c009f0de50027c0cbc009f02fd0027c2d54009f024f0027c0804009f0c9d0027c06c4009f031b0027c08dc009f02db0027c28dc009f02e50027c02f40ebd0047817b8011e0a96004785188011e09a2004785158011e04a6004786f28011e0a760047825b8011e04a20047804a8011e0a66004782558011e0492004780488011e0a7e0047825d8011e012e0047812a8011e0b7e0047830f8011e0ba6004782e88011e0b9e004782e68011e0b920047832a8011e0c9e004783248011e0c7a004783178011e0a92004782a38011e0a7a004782678011e1992004781978011e09720047817e8011e0bbe004784d38011e0bb60047840a8011e03a60047840f8011e1e4e004787228011e190a004787b58011e035a0047854d8011e15ee0047851b8011e1c92004780018011e1eaa0047828d8011e0c4e05c28022c3324008b05fd0022c1344008b00330022c28ac008b002f0022c0ba4008b05fb0022c00c4008b02510022c152c008b05490022c151c008b00950022c3abc008b00910022c3794008b032f0022c1a1c008b04b90022c12c4008b04ab0022c0bf4008b00450023c177c008f05db0023c2054008f08130023c261c008f081f0023c3c9c008f0c850023c3cc4008f007b0023c28dc008f00830023c06c4008f068b0023c31c4008f02f30023c01f40d690045801980116005e00458664801160bf600458018801160a96004582a4801160a8e004587c0801160bfa0045859d801160bc2004582ee801160122004586f2801160d0e00458258801160956004582f1801161f1e0045830d80116008a0047840f8011e101a0047831b8011e0c6a00478011800da008b0f810022c178c008b061b0022c00bc008b0f8f0022c3324008b09d90022c2964008b05fb0022c00c4008b054b0022c00cc008b0a310022c17f4008b04d10022c28ac008b02e90022c0944008b02530022c1524008b05470022c14f4008b053b0022c0254008b0eaf0022c2cec008b05e10022c025c008b00910022c133c008b0de50022c0cbc008b0ec50022c1a1c008b04b90022c12c4008b04ab0022c0bf4008b09310022c011c008b08250022c18d4008b0c850022c3c9c008b019b0022c28dc008b01b10022c3aac008b072b0022c337c008b030d0022c31cc008b02e50022c0c64008b09f30022c1834008b07e30022c2c9c008b00450027c01fc009f01270027c0584009f04030027c1c1c009f0eeb0027c01ec009f05a50027c0c14009f0db90027c014c009f059702104011e1f02004782f18011e0c36004780178011e1f1e004786648011e14b2004784f38011e0bf6004780188011e0a96004780198011e1462004782fe8011e09a2004785158011e05d2004781288011e04a6004782a48011e0a8e0047829e8011e0a760047804a8011e1d5e0047859d8011e0bc20047804b8011e0122004786f28011e1d8a004783438011e0972004782588011e09560047817e8011e0046004780238013e1e4e004f831b8013e190a004f856b8013e14c2004f84428013e0086004f80358013e00fe004f80938013e00f6004f80288013e009a004f84d28013e0e5a004f81798013e061a004f83a98013e0b4a004f80a58013e1e5608e88026c0b64009b01b10026c28dc009b09e303a64011e005e004787c08011e0bc60047830d8011e0046004787c78011e1992004782fe8011e09a2004780198011e1456004782fd8011e0062004781248011e04a6004782a58011e0a8e0047829e8011e0a660047829d8011e0122004786f28011e0962004782558011e05fa0047801b8011e008e004d83af8013605ca004d8780801360e56004d8399801360362004d82b9801361f420a368023c00bc008f0f810023c178c008f061b0023c008c008f0cc90023c2964008f05fb0023c00c4008f054b0023c00cc008f0a310023c17f4008f04d10023c28ac008f02490023c0944008f02530023c14f4008f053b0023c0254008f0eaf0023c010c008f006b0023c3e34008f09a50023c39b4008f02f30023c0814008f0d030023c3e441a01) (ReplayFast.packedGroup 3 0x4780268011e0ea20047873683bca008b0f810022c3324008b05fd0022c133c008b002f0022c205c008b05e30022c186c008b0b3b0022c18a4008b05db0022c175c008b02fd0022c12dc008b0ec50022c0cbc008b05fb0022c0254008b00970022c3abc008b05e70022c30ac008b0a590022c2764008b06870022c3c9c008b04d10022c28ac008b00310022c28dc008b001b0022c0244008b0de50022c0c6c008b0d250022c3d34008b00bd041f400ce1f0200338664800ce0bfa00338267800ce005e0033840b800ce0bc60033830d800ce167600338314800ce0bb6003382eb800ce05fa0033825b800ce1d8a00338197800ce0bf60033804a800ce012e00338757800ce0bce00338615800ce14b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b858d8006e1f02001b840b8006e0bc6001b830d8006e05fa001b825b8006e1d8a001b81978006e012a001b804b8006e1d5e001b82f38006e1856001b852c8006e13b2001b83438006e1e4e001b80188006e146e001b800d8010e13c6004380488010e1bca004384908010e05c2004380228010e1a96004381228010e1e9a0043841f8010e0086) (ReplayFast.packedGroup 1 0x1b86648006e0bfa001b82688006e099e001b859d8006e005e001b83148006e0bb6001b82eb8006e1456001b80198006e1462001b82968006e0bf6))))
def a8 : List (Nat × Nat) := [(13,0x19c0c9057823807a01f), (23,0x33817603d), (24,0x34417401c80d406283041780ba05782b413a09104202000f804101d00c0052024), (25,0x19c0af04700f403e019), (38,0x3581974ba01c508802b413a08d02780c004000e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43859d8010e005e004383148010e0bb6004382eb8010e0036004385168010e09a2004385158010e0bf60043858c8010e1f020043840b8010e13b20043804a8010e1d5e004386ee8010e0bc60043830d8010e0bce0043804b8010e0122004386f28010e065a0043825d8010e09720043825b8010e09560043817e8010e0b7e0043812e8010e0a76004382998010e0a7a0043829f8010e0c42004386ed8010e0c3e004383158010e1a06004382e98010e0c72004382b28010e0ada004382b48010e0ba2004383228010e0dee004382e78010e0c96004380e78010e0cb6004383288010e0b8e0043832b8010e0b8a004383298010e0cb2004383268010e0c86004383238010e01760043831d8010e0c06004383168010e0b46004383118010e0ce60043830a8010e01ba065c8011c3324004705fb0011c1a1c004705fd0011c133c00470b3b0011c00bc004706290011c176c00470f270011c000c00470f810011c205c004705e30011c186c004709e30011c175c0047001b0011c28b400470de50011c007400470f51056a4006e1992001b82fe8006e099e001b859d8006e005e001b83148006e0bb6001b82eb8006e1856001b82688006e0bf6001b800d8008e049a002381298008e04b60023858d8008e009e0a3e800dc010c00370cc9000dc17f4003704d1000dc133c00370b3b000dc00bc00370629000dc176c003705d7000dc28ac00370817000dc3e0400370a59000dc307c003705eb000dc178c0037061b000dc1794003709d9000dc2724003705fb000dc30ac00370ca5000dc025400370eaf000dc0cbc00370ec5000dc0bf400370045000dc01440037001b0011c28dc004701b10011c085c00470eab0011c1a3c00470c7302aa4006e1f02001b86648006e0bfa001b82678006e005e001b840b8006e0bc6001b830d8006e1676001b83148006e0036002384098008e0046004782688011e0bb6004782eb8011e1456004782fd8011e0d0e004787938011e18560047804a8011e0122004786f28011e065e004787628011e009e004785188011e00a6004785ca8011e13e6004784908011e05c20047841f8011e00d60047805e8011e159600468029c3e0400a70cc90029c17f400a704cf0029c00bc00a708170029c178c00a7061b0029c2cec00a706290029c006c00a708130029c008c00a705fb0029c1a1c00a705db0029c3c9c00a705d70029c179400a709e70029c277400a700950029c024400a70de50029c3b1400a705ed0029c0d7400a70e0d0029c294c00a70a8d0029c02f400a700690029c20fc00a70f9b03af40146061e0051808e80146104e005185028014614de00518499801461ec2005182f682102009f0f810027c3324009f05fd0027c133c009f002f0027c205c009f05e30027c186c009f09e30027c2cec009f06290027c006c009f08130027c008c009f04d10027c176c009f05d70027c28ac009f0a590027c307c009f05eb0027c17ec009f06870027c3c9c009f05e50027c279c009f09dd0027c2724009f05e70027c0254009f0eaf0027c0244009f0de50027c0cbc009f032d0027c3b14009f04b90027c12dc009f04b10027c0bf4009f00030027c3e5c009f0bef0027c22ac009f0adb0027c0154009f00690027c124c009f00290027c1384009f00c50027c21ec009f0acb0027c180c009f0a290027c168c009f05d50027c2bf4009f069b0027c011c009f0ad90027c3024009f00610027c0c3c009f011d0027c046c009f08270027c19ac009f0a6f0027c3d8408b5004787c08011e1992004782fe8011e099e004780178011e102e004782f18011e0c36004782f28011e14b2004784f38011e1676004786158011e0bf6004781978011e1d8a004786eb8011e137a004785298011e0296004780a28011e0bda004787658011e1ec60c148022c010c008b0f810022c3324008b05fd0022c133c008b002f0022c205c008b05e30022c186c008b0b3b0022c18a4008b001b0022c204c008b00230022c1344008b05db0022c175c008b0a2b0022c17ec008b06870022c3c9c008b09d90022c2964008b09dd0022c30ac008b00950022c3abc008b00910022c3794008b032f0022c12e4008b04b70022c12c4008b02fd0022c1504008b053d0022c14dc008b052d0022c28c4008b00450023c28dc008f09e30023c000c008f0f970023c05dc008f08ab0023c0154008f08150023c124c008f02e10023c1db4008f087b0023c0bbc008f0a290023c2a0c008f02290023c1754008f022b0023c2bf4008f0dd70023c3d341811004580d880116042e004586df801160d1e004584ea815520087001b0021c0ba400870cc90021c17f4008704d10021c133c00870b3b0021c00bc008706290021c176c008705d70021c28ac00870c2b0021c17ec008702fd0021c37d4008701ef0021c06c4008702170021c00cc008705410021c2b4c008705270346400ce15e600338395800ce1cda066e8018c152c0063052d0018c1b2400630af3057b4006e05d2001b86648006e0bfa001b82688006e099e001b859d8006e005e001b83148006e0bb6001b82eb8006e1456001b82fd8006e0d0e001b87938006e1f02001b840b8006e0bc6001b830d8006e13b2001b852c8006e1856001b82f38006e012a001b87578006e012e001b81978006e1d8a001b825b8006e05fa001b80188006e146e001b800d800ce1ea600338518800ce1636003382a5800ce0a5a003385798012a00370cc9000dc17f4003704cf000dc2cec0037002f000dc18a4003705db000dc175c003702fd000dc12dc00370ec5000dc0cbc003705fb000dc025400370097000dc3abc00370f81000dc179c00370c2b000dc205c00370a59000dc276400370687000dc3c9c003704d1000dc28ac00370031000dc28dc003705e3000dc186c003705e5000dc272400370ca5000dc379400370033000dc28c400370b1b000dc14b40037001b0021c1554008706030021c285400870b950021c06cc008707d30021c2564008703090021c115c008708270021c048c1195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2387938008e0bca002384ec8008e14b2002384ee8008e18560023804a8008e1d5e0023804b8008e1bca002381968008e1d8a0023825d8008e09720023825b8008e0962002387a98008e0046004384098010e1132004381218010e1a96004386ee8010e1b6e0043818d8010e1a46004381878010e1b420043853c8010e008600458651801160e52004585ca8011613e60045830680116008a004785468011e10ce004780728011e02ba004785ed8011e01c20047806f8011e196a0047827e8011e01960c148022c0c6c008b00030022c205c008b05e30022c1794008b0e0d0022c39a4008b0e0f0022c212c008b074b0022c2fc4008b00d90022c0494008b0a01022a4010e1992004382fe8010e099e) (ReplayFast.packedGroup 2 0x87052d0021c152c00870d2b0021c3cf400870a0302aa4008e1f02002386648008e0bfa002382678008e005e0023840b8008e0bc60023830d8008e13c60023816e8008e1676002383148008e0bb6002382eb8008e0036002385168008e09a2002382fd8008e1632002385158008e0d0e))))
def a9 : List (Nat × Nat) := [(13,0x33807a01f), (17,0x6700f4032011), (24,0x3041780a004e826411e084), (25,0xc105e02e814009e04e825011e08c), (33,0xe406f835018a0c10500274132084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b874a800ee1462003b8794800ee0136003b877e800ee0142003b84fc800ee05d2003b8052800ee0146003b804e800ee0996003b82ed800ee102a003b8642800ee180e003b849b800ee17da003b83fc800ee1d46003b8257800ee095a003b85cc800ee1e4e003b8277800ee0f26003b861a800ee11be003b824781dc2002b0de5000ac1fcc002b0e43000ac005c002b032d000ac3a54002b001b000ac28c4002b0f29000ac026c002b0efd000ac0284002b009f000ac208c002b0af1000ac1784002b05e3000ac30ec002b0e29000ac186c002b001f000ac3c3c002b0f0d000ac28ac002b0015001dc001400770003001dc180c007706e1001dc168c0077080b001dc21fc00770ccb001dc03cc007708bf001dc225c00770db3001dc0c3c00770d29001dc24dc00770021001dc38bc07c900158174800560fe600158721800561d2a001586f280056003600158518800561e52001580518005601420015804e800560136001581968005615e2001582f0800560ea2001583a780056002a003b846f800ee0016003b8405800ee190a003b82d1800ee0c6e003b8218800ee17e60f26800fc0284003f009d000fc026c003f0a31000fc132c003f07f3000fc390c003f0de5000fc1a6c003f0887000fc3c44003f0029000fc1d24003f0c2f000fc1d3c003f0f13000fc1d5c003f02df000fc154c003f02d9000fc0b940e55001785188005e1bca001783f98005e003e0017800b800ee080a003b840a800ee06b6003b81ed800ee1cc2003b82ef800ee1452003b851b800ee1872003b82ea800ee15fa06d6800bc1fcc002f0de5000bc28c4002f001f000bc0b6c002f02e9000bc390c002f0e95000bc006c002f0f29000bc0294002f009d000bc027c002f04cb000bc0cb4002f0c85000bc301c002f04af000bc12b4002f0eeb000bc1e6c002f047b000bc033c002f0017001dc122c00770485001dc123400770a37001dc200c00770771001dc398400770a2b001dc0fc40077040f001dc07bc003900218174800861c860021874a80086003600218518800861e52002180548008601420021804e8008609960021819680086019a0021800f8008610020021841280086083e0021864280086180e002184f4800861d46002182578008602ea0021845b80086107600218775800860f420021801d8008608f600ce800fc3a54003f0e43000fc006c003f032d000fc007c00430021006ec033c01bb0815006ec0d6c01bb03db006ec177c01bb0a29006ec30e401bb05d5006ec2bf40d3500cf87948033e015200cf804e8033e099600cf86038033e10aa00cf82578033e094600cf87758033e145200cf823b8033e0baa00cf857e81a6a019b02e90066c390c019b0e950066c006c019b0a310066c3ca4019b00a90066c029c019b00a10066c0274019b04cb0066c206c019b032d0066c032c019b077b0066c375c019b05df0066c2054019b0c850066c24dc019b07570066c27a4019b0ea30066c13bc019b04e30066c062c019b08070066c17bc10810019851b8006605d20019851880066003200cd850580336100200cd8642803361c3600cd846181b5a019702e90065c28c4019704cb0065c2004019708250065c107c01970c850065c24dc01970ea3045b4032609520c06805ec348c017b0f25005ec0cbc017b0721005ec1bf4017b0d29005ec15ac017b00bb005ec1ecc017b01f9005ec0a4c017b0739005ec260c017b0a8b005ec1c4c017b06ff005ec09cc017b0e2b02aa402ee1e4a00bb8197802ee052a00bb85d9802ee0dfe00bb805d802f604de00bd83eb802f60a8609d0805dc1554017706eb005dc14bc0177050f04db4025e0a9e0097835e83bb2012b06cb004ac348c012b032f004ac01fc012b0095004bc3404012f01ff004bc0a94012f0713004bc2bbc012f022f0713402561a46009582c48025613fa00808041c01cc1601008182be802060b12008182c6802060e22008186ac81bba00ff02ab003fc2f1400ff02a9003fc340c00ff02bd003fc15b400ff0d01003fc07fc044500758161801d614c600758390801d60fb6007586ab801d61a5200758190801d60bfe007582f6801d6112e0075803a801fe02020926803ac1c8400eb06fd003ac0c8400eb056b003ac1fec101d007382a6801ce0c6e007383ed801ce166200738559801ce0a720f028038c1bfc00e307010038c0a641a5d006f80c282b3200db00730036c01c41e89006b8716801ae1c620554801ec00f400d7018703ff401860aa6006186f2801860e9a0061865d801860ea20061816c801861e4e00618001801861de600618518801860a5a0ab0802ac01bc00ab08c7002ac026c1e51005381958014e1d12005387418014e1d16005382c882e2200a3024706db4013e14b2004f860f8013e0bd6004f82f18013e0c36004f86138013e1686004f860a8013e029a091a8023c2b64008f0a110023c2bf41339004582ed80116103a0045826480116131a0045865983ca2005f05530017c0b9c005f02e90017c1af4005f01d107d24008e05da002382528008e136e081c800ec06c4003b021703474006e1992001b82fe8006e0bf6001b859d8006e09a2001b82678006e1f02001b80178006e1856001b840b8006e0c52001b84ec8006e0bb6001b82eb8006e1456001b800d800761632001d851680076003a0023851b8008e185a002385828008e03620023810b8008e0d1e09f2800ec3324003b05fd000ec133c003b0b3b000ec00bc003b0629000ec176c003b05d7000ec006c003b0a2d000ec1344003b05fb000ec2c64003b0a2b000ec1a1c003b0f27000ec3e04003b0817000ec178c003b061b000ec2764003b0a59000ec30ac003b0ca5000ec0254003b0eaf000ec0244003b0de5000ec0cbc003b04b1000ec12ac003b02fd000ec278c003b0023000ec28c4003b054b000ec00c4003b0dc9000ec010c003b0ddd000ec1f1c003b0243000ec2054003b0987000ec204c003b0dd7000ec254c003b0083000ec01ec003b02e1000ec0074008b08c90022c0b540b75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x298066800a6080a002983aa800a600b60029834d800a6005200dd83b0803760eae00dd87518037609de00dd841d80376138600dd83cb80376098209c4802dc0bcc00b707f3002dc398400b70405002dc006c00b7032f002dc379400b7048f002dc122400b7005f002dc016c01bb0803006ec10ac01bb03f7006ec28ac01bb054f006ec08fc01bb01b1006ec085c01bb0f9f006ec1a2c01bb01ef006ec08d401bb08d907c54033605d200cd8518803361e5200cd805080336013a00cd864280336180e00cd849b80336137e00cd83ab80336095e00cd85cc8033609de083a800ac005c002b001b000ac00ec002b05df000ac178c002b00150066c386c0c35003b86f2800ee0fe6003b8721800ee065a) (ReplayFast.packedGroup 2 0x2983f9800a61bca00298578800a60bc20029800a800a6146e00298730800a6004200298563800a6002e00298721800a61d2a0029800d800a6146200298794800a602fa00298053800a601420029804e800a6013e00298265800a6065a002982f1800a618720029861d800a60c3600298356800a61c3600298420800a60bfe))))
def a10 : List (Nat × Nat) := [(10,0x174019c0c105b026009c04101f009803e011), (11,0x174019c0c105b026009c04101f009803e00f), (12,0x6362e8046019c0b6057026012004e01c008003e00f), (13,0x19c03d), (14,0x3241820ad050027412208e), (15,0x1ac4cba5d02aa0504182098027010407c01f0088038014004), (16,0xc6c5d00e283f819c0b6057026009c04101f009804001f), (17,0x17e01d00c1048822005a025), (20,0x1974ba00ce06082d813004e02080f804c01f), (23,0x2e807141a80c105d827c13a08e), (29,0x6342e8030416c098027010407c03c013007c02200e), (30,0x1c509d01fc0b603e01e00ec06e01f), (34,0x63405b02b815008404001b809e04101e00c0040019), (35,0x57e09d04b817406e02780f807803b01780a8052004), (39,0x1ac0cba1c507f03c019c06f), (40,0x7f83501820a004f827411c084), (41,0x1bb41fc0e00668274102041), (42,0x10004f024810407c03c0178080032011), (48,0xbf05d008803241820a004e814009e04d02080c002200e), (53,0x2000f107203841a80c506082bc152084), (54,0xbf45d106081c4082031), (55,0xbf02000fe06b02f013c07c03b), (56,0x4001fa0f907883b81a00b0), (57,0x18d8bf210007f83e41dc0df06a030417c036), (58,0x3b59ac42f00ff07d03c41dc0e406a030417c0b70400114082038), (63,0x8003fc1fa0fb07703901a80be05c02dc15e036), (64,0x8003ec1f00f107703ac1c80c805f02dc1600af), (65,0x18d8bf210007f83e41dc0e406a030417c036), (74,0x1c508003fc1f60f807883901a80be05c02dc1600af), (75,0x38a0fa06082ec16e09a), (93,0x10007f83e41e20ee07203801a80ce06082e01600a9), (94,0x2000ff07d03c41c80d4067030417c0b805b02c015e0a9), (100,0x2d810004101f00f0076037018009803e019), (101,0x31b174023c11807f033816c0ae04c013808a041017008003e00e), (103,0x174016c080022810407c03c01b80c004c02000f8064014006)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf182ff803c6164600f18651803c6064e00f18077803c60bbe00f1840b803c60bb600f1840a803c60a6200f182eb803c6145a00f18496803c615be00f18681803c604ca00f18130803c604c60eac8077c164401df0edf0077c0c0401df0e430077c0cbc01df0a590077c276401df09a90077c27cc01df0e7b0077c39f401df02db0077c2bfc01df0b030077c2bec01df0df1019a40026010e000980468002601160009817f800260fe60009872180026065e0009819680026015a00098578800260bc2000982ee800261bca0009818080026097a0009824c8002601de0009818780026022a0009841c80026022e000980728002601d20009852c8002613b2000984d48002613e6000986418002601d6000984208002614fe000982eb8002601ee000982ed800260c6a00098314800261d4e000986848002615f60009803b800260c6200098653800261ac2000985df80026001200f185ee803c604e609f48077c041401df00890077c021c01df008d0077c022c01df07f30077c390c01df032f0077c0cb401df00af0077c379401df00ed0077c1ab401df08b50077c22fc01df08410077c222401df00f70077c2fdc01df09930077c17fc01df07790077c2c8c01df016d0077c22f401df08d30077c1d6c01df08b90077c2b8401df05010077c0c840efd00ed824c803b605be00ed8082803b605fe00ed83f9803b61c8600ed8578803b60bc200ed82ee803b60bb200ed8197803b61bca00ed8180803b601ce00ed8074803b614b200ed84ec803b6135200ed84f9803b601d600ed82eb803b60bb600ed831b803b60c6a00ed8314803b6188e00ed872f803b61d4e00ed8684803b615f600ed82a7803b604ae00ed8318803b6194e00ed86e7803b6001200ed8485803b6122a00ed8396803b601f200ed8465803b605b200ed809181d1201d70b190655403a60bbe00e9840b803a60bb600e98409803a60bae00e98516803a6163200e980db83bc201cf061b0073c371c01cf05e30073c177c01cf08170073c176c01cf05d70073c28b401cf0b190073c2124145500e5808280396010e00e5804680396011600e5817f803960fe600e5872180396065e00e5819680396015a00e5818080396061e00e5871080396107200e5853f803960c3600e5862880396100200e586e380396161e00e5807b803960bc600e5872f803960fee00e5813080396161600e582ef80396102e00e582ed803961ade00e582eb8039604ae00e5858c80396146e00e5864e8039617d6081e8070c390c01c3032f0070c0cb401c300af0070c0c0401c30a070070c037c01c3061b0070c200401c305e30070c397c01c305df0070c28dc01c305db02eb4037e020a00df83568037e116a00df845f8037e01ee00df84448037e0ef200df80928037e02da00df83cf81d6a00af04bf002bc130400af0105002bc277c00af0009002bc015c01bf0125006fc1dbc01bf00c103bc4037605fe00dd872f803761a6200dd858582452019b008b0066c0234019b00870066c0f8c019b03a50066c0fa4019b0d23075840326112e00c9835680326108200c9845a803261bca00c9845f80326117a00c986298032601ee00c9845c8032612da00c982ff803260eb600c9818b803260a9a00c985918032615c200c987bf80326053e071c8054c04140153032d0054c0cbc015300ad0054c1ab4015308410054c057c0153016d0054c05fc015306dd0054c1de4015307f10054c2bac0bfd007b8370801ee0fee0ab4803cc2bc400f305e1003cc021c00f302ff003cc022c00f30977003cc102400f30547003cc14c400f307f50114400b61bae077a8014c091c00530d0d02ca40086146200218265800860fe600218196800861bca002182ed80086102a0021879380086130a002180018008610f6002185958008609160021824381d3a002f02e5000bc28c4002f04cb000bc1fcc002f0e43000bc3a54002f0de5000bc006c002f0f29000bc02a4002f0855000bc0054002f00a7000bc0294002f00a3000bc0274002f009b000bc0cbc002f032d000bc177c002f05db000bc005c004307550010c204c00430e610010c28dc00430efd0010c0084005302e10014c00b400530029003cc2cac00f3005b003cc336c00f30f27003cc000c10f5005b85168016e0486005b85158016e1632005b82a98016e0dee005b83a082c2a00530de50014c1fcc00530e430014c0cb400530e610014c28dc00530efd0014c006c005304750014c121c00530a290014c1f7c0053074d0014c1d3c005305d50014c0b54005300030014c2bf400530f270014c2074005307710014c1c3c005305490014c0844005302ed0014c034c005306f10014c07dc005305c10014c1b84005307f7022f4008609960021842a800861bca0021803d8008617ae0021825780086095a00218251800861e4e002183a4800861452002183b8800860baa002180058008615fa0886800bc177c002f05db000bc28c4002f04cb000bc2154002f0a2d000bc1fcc002f0e43000bc0cb4002f0de5000bc1284002f048f000bc28a4002f05d5000bc2bf4002f0e9f000bc3c9c002f00170010c398400430a370010c3bf4004308870010c2cac004307490010c12bc00f50017817a8005e091e001782508005e05e6001782ef8005e05ca001782658005e10aa001783f98005e1d2a001787218005e065e001781968005e1bca001784098005e1372001784508005e0ef60017802e8005e0a9e0017811e8005e046e0017817d8005e00f20017803d8005e1332001782828005e09ca0017858f8005e09360017805c8005e08f20017805b8005e0cd6001783348005e09d60017874b81f0a002b07f3000ac390c002b0e95000ac3794002b001b000ac28c4002b0f29000ac029c002b00a1000ac2bc4002b05e1000ac0ba4002b0017000ac005400430a370010c3984004300210014c00a400b705df002dc205400b70813002dc321400b70c07002dc032400b70755002dc1d5c00b702fb002dc205c00b702f3002dc0b9400b7054f002dc08fc046d) (ReplayFast.packedGroup 3 0x11781978045e0bbe0117840b8045e01d2011782ed8045e1026011782eb8045e1cbe0117810a8045e053a0117851b8045e165a011785f58207a022b0117008ac0634022b0115008dc063c0237030f008dc041402370089008dc021c0237008d008dc022c02370093008dc0bfc023707f3008dc3a5402370e43008dc03940237011b008ec2104023b0a7f008ec040401e1011b83f98046e065e011b81968046e015a011b81808046e1c86011b86418046e100e011b82ef8046e102e011b80748046e13c2011b84158046e0bb6011b84098046e1972011b82eb8046e1cbe011b840f8046e17d60a368080c314c020301370080c05fc0e3100f18180803c60fe600f18721803c6065e00f18196803c61bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11783f98045e065e011781968045e015a011781808045e010e011780468045e01160117808d8045e0bbe0117808b804760bb6011d84098047601f2011d82eb804761cbe0a36808dc20e40237030f008dc0cbc02370a59008dc2764023709a9008dc357402370d17008dc1aac02370b0d008dc2bec1aa9011781808045e05fe011783f98045e1c86) (ReplayFast.packedGroup 0 0x45e020a))))
def a11 : List (Nat × Nat) := [(4,0x3c018208003f818409c04902080fc032015), (10,0xba00ce06082d813004e02080f804c01f), (11,0x65c2e803381820b604c013808203e01b809803600e), (16,0xc685d009404401820b604c010406002c013006c02e011), (20,0x3fc1a80c1050027c134096), (22,0xcba1c509703f819c03e01800bc04c00e), (43,0x2000ea06102f012408a03801800a4040019), (45,0x2e803141820af04d025803c01c), (60,0x3381820ae054025810c07f027010407e036), (61,0x38a0ce04c021409c018), (84,0x1ac438a17104001c40c20500248080032008), (100,0x35885c01e00e407003501900c5060826010006e0320124082030), (102,0x78839019c0be05802a010807f027010407e028), (110,0x2e907141e20e406402bc15208402700fc03c010), (111,0xd620f004001fc0c806102f012408a0380180080032014), (112,0x7141e00ce04001fc0c205e027012407e0380170080032014), (114,0x3c019c0c103f81840be04e024810407e019), (115,0xd601c5067032018209402700e803c01c), (116,0x32e033c18a0c101d00b803c01c), (117,0x2e8035019e0c105f021003c01c), (118,0x1ac0182080030817809c04902080fc0740360170078032015), (119,0x6b032e87142000fd07c837819e0c103081380920380170078032014), (120,0x1dacd600f006f033c1820be03c018409c04902080e80700360170078032014), (128,0x8003c81d80e206e0308160092030), (138,0x6b007803040fe06102f814009c04902080fc032014), (139,0x3c419e0c103f81840be04e024810407e019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc18356803060daa00c1804380306076600c1800480306079a00c1804480306075e00c183f980306065e00c181968030604c200c183fb803060b5600c180588030605fe00c1874a803061c8600c18578803060bc200c182ee803061bca00c18168803061a4600c1871880306042a00c18699803061a4e00c1806680306158200c185df82db2016303010058c1fcc016305930058c0024016300790058c0014016302e30058c0224016300870058c02340163008b0058c024c016302ff0058c3a5401630e430058c0cb401630af10058c178401630de50058c18d4016309770058c204c016303ab0058c1024016304130058c1064016305d70058c151c016305310058c177c01630da90058c153c016307f70058c07ac01630da10058c3d7401630d6f0058c1264016302db0058c02c401830d450060c107401830be90060c042401830d030060c268c01830adb0060c072c018301790060c030401c302250070c0c840e3100b18400802c60d5a00b18420802c6102600b182ef802c60bc600b1845a802c60fe600b182c9802c6082600b18002802c6065a00b18197802c6015e00b1874a802c61c8600b186f2802c6060a00b18139802c604e200b1844d802c60ea200b1820d802c602ba00b1852e802c6111a09f4803cc021c00f3008d003cc022c00f302ff003cc2bc400f305e1003cc1fcc00f30115003cc03dc00f305df003cc18a400f30da9003cc178c00f300790058c2adc0163061b0058c1fdc016308970058c07ac01630da10058c35bc01630b050058c2c2c0679007983f9801e601160079808a801e60bbe00798578801e60bc200798046801e601ee007986d4801e6010e00798314801e6011200798197801e600f200b1831a802c60bae00b1851b802c6137600b180f4802c61cae00b183fb802c60e7e00b1813d8105200f30d05003cc0bfc00f307f3003cc397c00f301b7003cc1b0c00f300790058c095c01630d210058c1be4016301db0058c072c1a0500798298801e60a8e007982a7801e61a86007981a3801e6193e007980f5801e6143e00798165801e61b260dce8004c0224001300870004c02340013008b0004c039400130009003cc02c400f300e1003cc1fcc00f30af1003cc178400f3008b003cc023400f30087003cc022400f300e5003cc02c400f300f7003cc002400f30593003cc0c0400f302ff003cc01e401db0e5f0076c085401db03450076c0d0401db05ab0076c1fdc01db0d230758402c6020a00b183f9802c6065a00b18197802c6016200ed8049803b61d2a00ed8721803b61bca00ed8503803b601f200ed8465803b6000a00ed8248803b601da00f18092803c6024600f18397803c6116600f183a2803c614ae00f18242803c6090200f1833081e1200f30009003cc039400f30105003cc1fcc00f3032d003cc0cbc00f300b1003cc0b8c00f3008b003cc3a5400f30e43003cc2bc400f305e1003cc379400f30635003cc200400f305d7003cc386c00f300790078c0cf401e300f90078c232c01e300050078c049401e301230078c2a3c0e5d007983f9801e6065e00798196801e60b2600798045801e6082600798130801e60fee007982d5801e6010e00798204801e6011a007981d5801e615e2007982f0801e612ee00798180801e60112007984dd801e6043e007980f4801e61b820079858e801e61c8e007986ca801e61bde00788070c021c01c30af10070c1fcc01c3008b0070c0c0401c301150070c18a401c3054f0070c178401c3008d0070c03dc01c305930070c022401c302ff0070c0cbc01c300df0070c175c01c30a370070c398401c309bb0070c087c01c3027d0070c07a401c309770070c2cd401c30b4d0070c365401c305310070c2bdc01c3052306f04037e0fe600df81978037e065a00df85788037e0bc200df831a8037e042a00df814e8037e036e00df82d68037e19aa06a08004c0394001301050004c1fcc0013032d0004c0cbc001300af0004c0c04001300890004c021c0013008d0004c022c001300930004c0bfc00130e950004c390c00130af10004c178400130de50004c002401bf00e1006fc281c01bf00df0078c045401e305df0078c18a401e309d90078c26a401e309f30078c03c4022f085b008bc0b84022f00f7008bc2c24022f0d6d008bc28dc022f06c3008bc095c022f05d7008bc350c0c6900f782ee803de0bb200f78516803de122a00f782eb803de1cc206348078c1fcc01e30e950078c379401e3032d0078c0cbc01e300af0078c390c01e300930078c039401e300090078c037c01e3008b0078c0c0401e30a070078c045401e305df0078c296401e30c1f0078c17ac01e300870078c2bc401e306290078c153c01e305e30078c179401e309a90078c038401e300890078c023401e302ff0078c03dc01e301170078c31ac01e300f1008dc2dc40237054d008dc2c8c02370ca306b84045e0126011786f28045e0fe60117874a8045e0012011780828045e065a011780618045e0e96011780bc8045e024a0117807b8045e14fe011780608045e065e011780578045e1c86011780728045e01be011780458045e0602011785038045e022a011782ef8045e1352011784ec8045e14b2011780708045e011a0117817f8045e15e2011782f08045e0bba011784788045e12460117802b8045e1906011784298045e01d6011782eb8045e0c62011786a4818d2022b05db008ac204c022b05d7008ac397c146d00e58082803960fe600e5819780396065a00e5805680396011200e5804380396011a00e5804580396012600e5817f803961d2a00e586f280396061e00e5841c80396031a00e584bc8039610de00e5808b80396001200e5807280456022a011b80618046e0182011b807b8046e0e96011b80a78046e02f2011b838c803c2022f07f3008bc0cbc022f032d008bc02b4022f0839008bc0c04022f0087008bc022c022f02ff008bc045c0237061b008dc314402370801008dc371c02370b0f008dc178c02370d23008dc0854023707f7008dc3ac4102d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe5828880396125200e581ca80396093200e580708039608c600e586c18039601f600e584ba8039615b600e580ae80396018a075a8070c0b4401c30215064f4030605b600c1805880306060200c183f9803060b2600c180048030600f200c1804680306065200c182d5803060fee00c1858580306145a00c181e68030607a200c182eb803061a2a00c182ed803060bbe00c182f1803060c3600c1806680306117e00c1844d80302019b06ad0066c1fcc019b032d0066c0cbc019b00af0066c3a54019b0e430066c2bc4019b05e10066c1774019b0de50066c360c019b00fb0066c25d4019b015d0066c238c019b067d07a240306011a00c18516803060bae00c182ed803060bbe00c182f1803060c36) (ReplayFast.packedGroup 2 0xc1805880306060200c183f9803060b2600c180048030600f200c1800280306065a00c1819780306015e00c1804480306010e00c1804680306012600c1874a803061c8600c18194803061bca00c1816d80306018200e586e380396086e00e585c980396078200e58230803960a8e00e585858039603d6))))
def a12 : List (Nat × Nat) := [(4,0x6081fc0c204e024810407e019), (60,0xc806081fc0c004e026010407e010), (88,0xce06082b80fe04e024810407e019), (96,0xce060823c0fe04e024810407e019), (102,0x75635897441fc0e406081c409c049020806402200e), (111,0xbf20f1067830417c09f02080e806c02e), (112,0x3c41c20c105d82e015e09f), (123,0x18d838a09e02700b803c010), (138,0x18d038a0c802700fc05c010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x890084c021c0213008b0084c024c021302ff0084c3a5402130af10084c1784021308970084c045c02130109008dc18d402370813008dc105402370423008dc102c02370b11008dc175c023705df008dc1fdc02370d15008dc153c023705e3008dc357402370d6d008dc2c0c023705e5008dc108402370257008dc19e4023700fb008dc187402370889008dc046c024f0f270093c207c024f0eef0093c0bb4023b09d5008ec274c023b08d7069a4046e01f6011b86308046e02ba06be808bc0cbc022f032d008bc16ac022f0267008bc1614022f0583008bc10e4022f044b008bc3474022f07a902d040426036e010983f9804261a12010980848045e0b5a011783508045e022e011b86a18046e03fe011b82258046e04120d00808bc10b4022f0903075840426036e010983f980426065e0109812b804261696010980848045e085a01178481835b202130d050084c1be40213032f0084c3754021301cb0084c1fdc021305130084c340c0213044b0084c26040b4100e58578803960bc200e583f9803960bb600e5831b803960bbe00e584ec83752019b00b10066c0c04019b07f30066c164c019b00090066c01e4019b032d0066c0cbc019b00af0066c0224019b008d0066c022c019b02ff0066c3a54019b0e430066c2bc4019b05e10066c1774019b0a2d0066c175c019b05db0066c18dc019b06350066c177c019b05e30066c1794019b06790066c033401cb08970072c187401cb03c30072c2d9401cb0a590072c3a9c01cb0d430072c345401cb06310072c085401cb0e070072c0f5c01cb00fb0072c222401cb0b9d0072c058c0d7d00cd80438033615e200cd804680336145a00cd82eb803360bb600cd8314803360a9e00cd82ef803360bc600cd82f080336011200cd831b803360a8e00cd8045803360c6a00cd805880336060200cd83f9803360b2600cd80048033600f200cd800280336012600cd817f803361c8600cd8194803360bba00cd82ec80336065e00cd8196803361bca00cd80728033605b600cd857d80336037200cd84ec8033604ce00cd81278033600ee00cd845a80336019a0109845f8042605a20109844d80426042a01098060804260dfe0109871d8042618ee0109818a804260c620109856080426001e0a908072c021c01cb0af10072c023401cb0a2d0072c175c01cb05db0072c18a401cb05df0072c178401cb008b0072c18d401cb00890072c18dc01cb00b10072c0c0401cb07f30072c164c01cb00090072c01e401cb02e30072c024c01cb02ff0072c0cbc01cb032d0072c0394021302570084c350c02130f0b0084c27cc02130109008bc099c022f0d09008bc16c4022f0cd503504042603e2010982a7804260a62010982a3804260fe601098197804260212011783d48316201cb00870072c2bc401cb008d0072c28b401cb05d70072c176c01cb06290072c153c01cb05e10072c022401cb06370072c151c01cb05df0072c022c01cb06350072c0c0401cb07f30072c164c01cb00090072c01e401cb00930072c0bfc01cb03290072c0cbc01cb032d0072c030401cb00e5008bc1fdc022f09d9008bc099c022f03c5008bc22d4022d00e5817f8039615e200e582f080396011600e5804680396145a00e582eb803960c6a00e58044803960c6e00e582a380396010e00e582ed803960c5200e582a780396018200e582ef80396016200e58180803960fe600e582c980396001200e5803c80396000a00e5874a803961c8600e58194803960bba00e58197803961bca00e580728046e04b2011b87038046e0422011b87028046e173e011b83188046e177e011b868d8046e0236011d845f8047616d2011d81e28047614b2011d813b8358a0237008d008dc28b4023705d7008dc176c023705df008dc178c023705e5008dc1fcc0237032d008dc0cbc023700af008dc0c0402370093008dc3a5402370e43008dc0ca402370af1008dc1784023705dd008dc176402370de5008dc03ec0237094f008dc23bc02370bdd008dc04ec02370163008dc003c02370597008dc238c0237090b008dc0c6402370973008dc2d040237028d04fa403960a8e00e582a780396018200e582c9803961a8600e5812e80396143e00e5872d80396078a00e5816580396079200e5818d8039601f600e5847280f2a018302d10060c085404b900b18180802c60fe600b182c9802c6001200b1803c802c605c600b18044802c6010e00b18046802c6011600b18049802c605fe00b18194802c6065e00b18196802c6016200c180608039601ca011b82d58046e0fee011b81308046e020a011b85168046e075e011b81e68046e0766011b81e88046e0bae011b82a38046e0a9e011b868a8046e0bb6011b82ef8046e0bc6011b830d8046e0212011b808b8046e117e011b810a83632022f06ad008bc2104022f06d5008bc28b4022f07f3008bc0cb4022f032f008bc02bc022f0e95008bc390c022f0af1008bc1784022f05dd008bc360c022f00fb008bc045c02370e07008dc084402370e05008dc1afc02370631008dc058c129d0117812e8045e143e011781658045e16da01178472817b2021305470084c2bc4021305e10084c1774021305d90084c3794021307f30084c095c0213025b0084c31dc02130de30084c353402130d8d0084c18cc02130e330084c22fc0213000f0084c18c402130ac104774041610360105833c804161bca010583f98041601da0105844b8041608760105830e8041607c201058226804160c36010582a7804160bc6010582ef804160bb6010582eb80416145201058017804160d4e010580788041604ae01058758804161bc6010586c6804161c660105840f8041614fe0105840e80416001e01058252823ba01e30bab0078c2f2401e30dd10078c288c0ded00ed80f5803b61b4200ed837c803b60dea00ed86b7803b6085600ed85e4803b6039600ed857b803b603b20d028072c10dc01cb0b930072c0f0401cb04610072c37ac01cb01eb0072c368401cb0d8b0072c1bd401cb01cb0072c076c1a05) (ReplayFast.packedGroup 3 0x11783fb8045e04ce0117828a8045e0a26011782f18045e13b2011782a78045e1eba011782988045e0b420117808b8049e02360127845f8049e1136012781688049e0fe6012781978049e065a012781338049e0fee012780f58049e1a0a012780498049e01220127817f8049e1bca0127873f8049e0e0a012786c98049e054e0e8c808dc22d4023706ad008dc03ec02370d83008dc1afc0237015d06544045e0a9e011785788045e0bc20117831a8045e0fe6011782c98045e1d2a011787218045e1bca011787938045e103e011781788045e17960117820b8045e143e011785528045e04320ea48084c37ac02130d050084c0c04021307f30084c164c021300790084c0cb40213032f0084c02bc0213))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11781718045e0012011781808045e0fe6011782c98045e00f2011780028045e0162011780848045e03d6011786f58045e065a011781978045e015e011780438045e011a011780458045e05fe0117874a8045e1c86011781948045e15e2011782f08045e1bca0117831a8045e12ee011784098045e0bae011782a38045e1baa011782ef8045e0c52) (ReplayFast.packedGroup 0 0x45e019a))))
def a13 : List (Nat × Nat) := [(88,0x6703040fe04e024810407e019), (96,0x7883841820be05e02e015e0a0), (102,0x6082780fe04e024810407e019), (114,0x6b02fc835019e0c1050027c082036), (118,0x70835019c0c105f02bc13e08e0420138074036), (120,0x6a02f81780bb05b82bc14009f0470210074036), (130,0xe406a03381820be057827c11c084030013809204101d00e006c011), (132,0x70033c18209f04c01fc0c004e024810407e008), (139,0x6082b80fe04e024810407e019), (141,0xd620fe07202000e2064024810406002d0100074022008), (142,0x72037819e0cd06282f01760b0056829011c04e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125849680496024a0147820e8051e08260147820c8051e067a014781c58051e01e6014780088051e09320c9a80a2c3a54028b043b00a2c3244028b038f00a2c1b0c028b09cf021b40496125a012582988049603fa0e5c808bc103c022f0431008bc07f4022f053103f7404260d46010980848045e081e011782188045e038e011782988045e15ee0117810383782021301eb0084c1a8c021303290084c0cbc0213032d0084c168c02130109008bc3244022f01c7008bc14c4022f0af7008bc3784022f0207008bc104c022f0801008bc1064022f00b3041c404260b46010982d48042603ca010980f48042603d60109874a8042602060109801a804261d620109869180426192e010980848045e071e011781fb8045e086e011784f8810ea021305a90084c071c02130e3307334040e08260103820c8040e067a010384e780e2a01630e950058c3994016305a30220401e603ca007980f4801e603d60079874a801e6065200798187801e603be007980f0801e61a0a0079803c802c60ad600b18598802c601620103804b8040e1cca010382d181102016304050058c260c0f7100798411801e61d2a0079879d801e60bc600798301801e60c36007982d1801e6112e00798405801e61cca0079873c801e6139e007981c7801e60a6202248006c0014001b00890006c021c001b008b0006c0244001b02ff0006c1fcc001b0e950006c0ca4001b032f0006c0cb4001b0af10006c01e4001b030f0006c3684001b000d0058c208c016300410058c02c4020703070081c15b40207056b0081c1bdc02070f3b0081c178c020706030081c186c020705a30081c225c0207080b0081c02cc0207083b0081c040c021306290084c10240213042b0084c176c02130e610084c2f24021305d70084c0d0402130af70084c273c021301cf05154040e0fe6010382d18040e05ca010381718040e1bca010386e98040e1942010380eb8040e0bae010385158040e1862010384e78040e060a0103851b8040e164e06968058c0ca4016300790058c36840163000d0058c01040163030f0058c0014016300890058c021c0163008b0058c0244016302ff0058c1fcc01630e950058c379401630af10058c1a5401630b310058c0c2c01630b450058c15dc016302e10058c02c40207054f0081c374c02070dd10081c3cfc020705d70081c10140207043b0081c0e3c020704310081c3984020705a30081c28dc020709cf063e402c61d2a00b18197802c6065a00b18314802c6102e00b18226802c6081200b18215802c6088200b182ed802c60bc600b18730802c6179200b182d1802c60bae00b1830d802c6101600b181a0802c615ee00b1870d802c6016600b18079802c605ae00b18407802c6199a00b18443802c6020600b1809281cba008305570020c15640d29000d818780036000a000d817180036010e000d8045800360122000d817f800360fe6000d874a80036065e000d81968003615e2000d86828003604be000d8131800361bd6000d8006801060c52004185b780106080e004182ed80106022a00418730801061a7e004182eb80106139e00418522828aa001b02e30006c3414001b0deb0006c1fcc001b032f0006c0cb4001b02610006c097c001b05610006c158c001b030f0006c0014001b00890006c021c001b008b0006c024c001b00910006c0bfc001b0e950006c390c001b0af10006c1784001b0de50006c2e2c001b00b10006c18d4001b09770006c204c001b040d0006c0e24001b05d70006c1684001b05310006c177c001b0a7b0006c1264001b09cf0006c26a4001b0a370006c386c001b00410006c085c001b00cd0006c0b4c001b0d950006c1a6c001b03050006c003410c500cd82a78033615ee00cd810183782008307f30020c204c008305df0020c26a4008306ad0020c210400830af10020c1784008306350020c175c00830e1b0020c12640083032d0020c0cbc0083025f0020c09840083040d0020c29ec008302e30020c37ac008302630020c379400830a750020c0fbc00830de70020c37b400830bad0020c17fc008305c10020c0104019b010704e2402c6065a00b18197802c61a0a00b18131802c604c200b1812f802c60ac200b182b1802c61b4200b18187802c61d2a00b18730802c61a7e00b186a3802c61ae600b1853a802c6042a00b182d0802c60db600b181c6802c6085e00b184f880fd200f30005003cc0b8c00f30089003cc021c00f3008b003cc0bfc00f307f3003cc0cbc00f3032d003cc2bc400f305e1003cc1bd400f306f9003cc0b9400f300790058c02c4019b05570066c098c019b0deb0066c033402130ba90084c209402130c3d0084c34fc02130d470084c35cc02130d390084c08b41e0900cd83f980336065a00cd81978033604c600cd812f80336010e00cd80458033605fe00cd874a803361bca00cd8578803360c5200cd840b8033616de00cd8203803360bb600cd808a80336135200cd8079803361cc200cd869f803360bae00cd836f803361dca00cd8522828aa01630d6f0058c375401630629040a401e6065e00798196801e600f200b1812f802c61ade00b180048102200f30431003cc2eac08810009837c800260dea000986b7800260856000985e48002603960009857b8002603b20d028002c0b8c000b00890002c021c000b02ff0002c1fcc000b0af10002c0c04000b05930002c0024000b00790002c0014016300b10066c033402130deb0084c341402130109008bc07ac022f011700a2c06dc028b0b5100a2c1bd4028b012f00a2c35b4028b0dd500a2c18a41029012f80db804be1a0a012f8197804be065a012f8284804be0a16012f83fb804be04ce012f8684804be025e014582be805161dfe0145813a805160af2014582c7805161a060145834f805160f9a014580e581eda025f0d090097c06dc025f0d050097c04ac025f02750097c1e94025f05710097c34e4025f05ad0097c340c025f020f0097c076c0dc9012b82bc819c2024f01b70093c0b44024f02790093c08541b21) (ReplayFast.packedGroup 3 0x8130092c177c024b05e30092c1794024b06790092c3a54024b0e430092c0494028b089700a2c2d94028b061d00a2c1054028b0c2100a2c1094028b0d5d00a2c3454028b013300a2c2b0c028b0a69021040496000601258409804960bbe0125808b80496110a0125820b804960d5a0125845a80496020e01258359804960fda012580bc81c62022f0499008bc03cc022f0011008bc1e44022f003f05d2404260fe60109817f8042601220109804580426011a010980438042601120109800280426001a0109812b8042604a60109803c8042603ca010980f48042603d60109874a804260652010986f2804260162010980848045e0e2e011780ed8045e1446011786818045e022e012582d180496028a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x125812d80496011a01258043804961666012580848049601220125804480496000a0125803c8049603d60125828680496038e0125865780496044a0125863a804960452012581728049603b601258190804961a02012581778049603f60125828f804961a060125818b80496103a0125849680496024a014583498051616c6014582c582e0a024b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12583d4804960fe601258197804960d4601258578804960bc2012584bb804960a620125862c8049603d201258045804960c6a012582eb80496146e0125817f8049604ae) (ReplayFast.packedGroup 0 0x12580068049604a6012581718049603ca))))))
def a14 : List (Nat × Nat) := [(2,0x3040fe04e024810407e019), (4,0x6f035019c0be057828013e08e0420138074036), (6,0x1820a004f823810807f027010407e019), (32,0xfe070037c1aa0ce), (60,0x7141be0d406082f81700b0050827c11c07f027012007803a01b00b803c019), (88,0x71419c0ba05082400fe04e02400f007401e), (102,0x6082ec1640ad04f821810803a), (129,0x7003381980ae04e024010005e02700f005c019), (132,0x35019c0c104f823810807f027010407e019), (139,0x30813408202900e8068032011), (146,0xd406082ec15c09f047021c10807f027010407e019), (147,0x3c41c80e1067830415e09f), (149,0xea066032c13608a), (151,0xe2835019e0c806082f815e09f04d825c10a04e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d30094c1ea402530c590094c3bdc02530d010094c2d2c025302af0094c151402530ea503d34002e00f2000b80438002e15e2000b80468002e001a000b85168002e0bae000b82ed8002e0c52000b82a78002e0bc2000b80448002e0c6e000b82988002e0a8e000b80458002e0c6a000b81718002e05fe000b83f98002e1c86000b81948002e00160129857b804a60d4a01298103804a6044a0129863a804a617620129846c804a6125e01298336804a61bd20d028005c2bc4001705e10005c022c0017008d0005c003400170a2d0005c175c001706350005c01e400170afb0005c176c001705df0005c178c001705e50005c021c001706290005c0224001706370005c14c4001705470005c1fcc001700f70005c0014001700930005c0244001702ff0005c3a5400170e430005c0ca4001705dd0005c0cbc00170de50005c0b4c001701fd0005c089c001701450005c002c025309a90094c2214025309c90094c296402530ea70094c340c02530ef70094c342402530d3f0094c34ec025306310094c2b040253030b0094c0964025302570094c381c025302f30094c25bc025306cd0094c38dc02530a7f0094c0f5c0253012900a3c201c028f00f304394002e15e2000b82f08002e145a000b82eb8002e0c6a000b80a28002e0fe6000b82988002e0fde000b81708002e15f6000b82a78002e0a8e000b807b8002e05c6000b87218002e0bba000b82ec8002e065e000b86f28002e0d5a000b84588002e1166000b845a8002e1082000b85128002e0baa000b857e8002e117e000b80a38002e1dee000b86848002e1a8e000b812c8002e04ae000b87028002e1c6e000b83188002e112e000b869d8002e0daa000b82988002e145a000b81718002e05e6000b81048002e0402000b83198002e1382000b834d8002e0016014b86808052e0626014b846a8052e0ee2014b833d8052e02ca014b85cb82db2028f07f300a3c0cbc028f032d00a3c3794028f057b00a3c098c028f0c5900a3c19b4028f0c5703d440516042a0b58803cc021c00f30af1003cc023400f3000d003cc28b400f305d7003cc176c00f30629003cc153c00f305df003cc178c00f305e1003cc022400f30637003cc14c400f30547003cc022c00f30635003cc1fcc00f300f7003cc001400f302e3003cc024c00f30091003cc0bfc00f30e95003cc390c00f30329003cc177400f305d9003cc379400f303b7003cc0d5c00f303a1003cc0f4400f30e29003cc30e400f30c3b003cc186c00f305a3003cc289400f30d15003cc1ab400f303c1003cc175400f306b1003cc2bf400f30611003cc01e4028b0d0300a2c2e8c028b02f300a2c081c028b020900a2c0804028b0d4f00a2c2bdc028b060500a2c3404028b060900a2c0e9c028b07ef00a2c089c028b000b00a2c2354028b013f00a2c146c028b0a1b00a2c1c3c028b021500a2c0594028b087d01e7401e606ae007981d0801e6144a007982ea801e615fa00798196801e6065e00798059801e6145a007982eb801e60bb6007982ef801e60bc60079830d801e618760079861c801e60a6200798171801e61c860079866b801e61052007980fe801e61a9e0079857b801e60b820079811b801e603a600798172801e6070a0079855e801e60fce00798479801e600220079801f8333a001b00050006c0224001b00870006c022c001b02ff0006c1fcc001b032f0006c0cb4001b0af10006c1784001b000d003cc0b6c00f30b05003cc2c0c00f30b0b003cc25dc00f30409003cc200400f3040f003cc151c00f30531003cc097c00f3007900a2c225c028b01eb00a2c3684028b010900a2c340c028b01cb00a2c335c028b059500a2c14741445010980ed80426174601098554804260a4e0af6803cc1fcc00f3032d003cc0cbc00f3008b003cc204c00f305df003cc178c00f30005003cc103c00f305a3003cc202c00f300b3003cc097c00f30af1003cc178400f30635003cc175c00f30801003cc386c00f30087003cc102400f3054f003cc0cf400f30977003cc022400f3008d003cc024400f30e95003cc390c00f30de5003cc0c4400f300f3003cc20e400f3087f003cc040c00f309cf003cc048c00f30f87003cc39d400f3092d079b40036000a000d817180036010e000d8046800360116000d8049800360122000d817f800360fe6000d874a80036065e000d81968003615e2000d8006801e604ae00798129801e60d460079812d801e603d2007980f2801e600f2010982b1804260ac20109812f8042604c201098131804261bd60109808480516024a014584098051616660145836c805160bbe01458759805160dbe09a88092c34241ca50109819780426065a010981308042604be0109874a804260686010981c9804261b8e0109822f804260dbe09ce803cc003400f301e9003cc07ac00f30257003cc001400f30089003cc021c00f3008d003cc022c00f30091003cc0bfc00f307f3003cc3a5400f30af1003cc042400f300790092c18a4024b08170092c176c024b08150092c204c024b05d70092c3bdc024b0d430092c03ac024b0a370092c16a4024b0a590092c3134024b06b90092c10fc024b083904e7401e6021200798171801e6001a007980f2801e60f52007980f4801e603d60079812d801e60d460079812b801e6000a00798044801e601220079817f801e60fe60079874a801e6065e007986f2801e600f2012586a0804960b52012582d5804960b0a012582c1804961c82012583ec804960b4201258752804960d8601258217804960866012581c680496086a012580798049600220e4c803cc042400f307f3003cc0bfc00f30091003cc022c00f3008d003cc021c00f30089003cc001400f3000d003cc095c00f30253003cc01e4024b02e30092c0794024b07a90092c1a8c024b032f0092c2bc4024b05e10092c25dc024b05310092c3164024b012500a2c2bdc028b0a2300a2c3784028b052b00a2c082c028b071700a2c025c028b0d0100a2c072c028b0c3700a2c09d4028b0b6300a2c161c10c1) (ReplayFast.packedGroup 3 0x129840b804a6067e012985b9804a6087e01298222804a607ce01298223804a613b20129845c804a601ea01298099804a6158601298709804a61b060a86803cc153c00f30209071c400360fe6000d81978003615e2000d82f0800361bca000d85168003601ee000d81db80036076a000d81d8800360776000d81d1800361a12000d84b7801da001702e30005c0224001700870005c02340017008b0005c0bfc001707f30005c0cbc0017032d0005c2bc4001705e10005c003400170a2d0005c175c001705db0005c18dc001706350005c18a4001705470005c14c40017054f0005c01e40017000b0094c155c02530cd70094c07f4025301ff0094c335402530af70094c2ec4025302370094c08d40253))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd83f9800361cc2000d819780036065a000d80058003604ca000d8133800360fee000d837080036000a000d804480036010e000d8046800360116000d8049800360122000d817f800361d2a000d8721800360652000d866b8003605de000d80ff8003603ea000d868080036062e000d8006804a6039601298112804a6064201298151804a600f2) (ReplayFast.packedGroup 0 0x360a8e))))
def a15 : List (Nat × Nat) := [(5,0x30410807f027010407e019), (6,0x3c01ae0c105b82c815e07f027010407e019), (60,0x1f00eb07203501980c8062830417c0bb05c02c815e03a), (132,0x3781b60c105f02ec1640a004f823c108041), (146,0xf4072033c18a0c105f02f01700b0057825011c084), (162,0x3c419e0c105f02bc14c084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89300a5c0efc0297013f00a5c0ee402970bc300a5c0b2c029703bd00a5c3dd40297013905f2404fe107208628086c2bc4021b05e10086c1774021b05d90086c2444021b06030086c208c021b0afb0086c153c021b07f30086c3a54021b0e430086c0cbc021b0de50086c095c021b025b0086c07cc021b0a350086c07b4021b0f0b0086c3504021b0e5b0086c350c021b07d90086c3904021b031b0086c2084021b05990086c224c077d001380028004e0112001380438004e011a001380458004e01260013817f8004e0fe60013874a8004e1c86001385788004e0bc2001382ee8004e0bb2001381978004e065a001386f28004e0fee001381338004e0016001380068004e0bae001382ed8004e0c6e001382ef8004e0c52001384ec8004e0c060013855b8004e0252001384108004e1a12001384888004e01ee0013858a8004e01660013803b8004e0026010d8086804fe03e6013f851a804fe0772013f8079804fe1072013f8088804fe1dca013f8738804fe0b3a013f8245804fe0246013f85d781a42021b07f30086c176c021b05df0086c36bc021b032f0086c0cb4021b02670086c2764021b06ad0086c1844021b05150086c144c021b0af10086c1784021b06370086c18a4021b05a10086c0c7c021b07f70086c180c021b08210086c22d4021b01290086c14c4021b05470086c0994021b0e950086c390c021b0ddf0086c1f44021b0d030086c0c24021b0ba30086c0bcc021b02090086c3354021b0d010086c1824021b02270086c2ce4021b013f0086c0c84021b03bd0086c1c3c021b017b03c040036065e000d8289800360a1e000d81968003604ca000d83fb800361462000d851680036162e000d873b800360f8a000d80db80036025e0d208005c1fcc0017032f0005c144c0017050f0005c02340017008b0005c2bc4001705e10005c18d4001709770005c175c1c050005804380016011a000580458001605fe000583f980016065e000581968001615e2000582f080016000a000b8005800360dc2000d8132800360a2a000d828980036001a010d831a8043612ee010d820780436080e010d81d4804360bae010d8682804360b42010d80a580436021a014d851b80536036a014d80f4805361612014d84c08053603960d0280a5c153c02970f8701c4404360fe6010d8005804360116010d8006804361026010d82ef8043613b2010d819680436065e010d8002804361836010d805980436011a010d8370804360752010d82078043615e2010d82f08043612ee010d83fb804360112010d8043804360126010d80488043605fe010d874a804361c86010d80868052e112e014b841c83aca021b07f30086c0cb4021b032f0086c306c021b00b30086c0994021b08130086c177c021b09d90086c183c021b0af10086c1784021b06350086c175c021b0e1b0086c1b84021b04070086c14c4021b054f0086c151c021b050b0086c3794021b01eb0086c043402970adf00a5c051c02970d9300a5c2c8c02970219050f4043603d6010d8008804360932010d8298804360a8e010d86f2804360fe6010d8681804361032010d866b804360396010d80868052e1e0e014b85a88052e14aa014b850c8052e05b6014b801f8052e1996041080a3c14c4028f07f300a3c2e8c028f01db00a3c1ed4028f058d004b400360fe6000d819780036065a000d80058003604ca000d8133800360fee000d837080036000a000d804480036010e000d80468003605fe000d874a8003615e2000d82f0800361cc2000d80068051e0c6e0147840a8051e0852014782188051e0d86014782178051e075a014782eb8051e0bbe014780db8051e1a12014780598051e005e014784ec8051e049e014785158051e103e014780a38052e0866014b80f58052e16a2014b809783482028f00f300a3c20e413e1000d83f9800361cc2000d8197800360016000d828980036065a000d81328003604ce000d83fb800360dc2000d8002800360112000d804380036011a000d8045800360126000d80488003605fe000d874a8003615e2000d80068051e042a014786918051e028e014b83148052e102e014b81d88052e0882014b819f8052e087e014b82ed8052e13b2014b86828052e024e014b80598052e0bae014b82218052e1072014b84e78052e0722014b858c8052e1496014b82a98052e03960d1e80a3c1fcc028f032f00a3c151c028f0e3b00a3c1444028f051500a3c1fdc028f06e100a3c1424028f02e300a3c390c028f0af100a3c1784028f05dd00a3c0cb4028f0de500a3c14c4028f0b5500a3c04a4028f0a2d00a3c03dc028f03b500a3c0e8c028f059f00a3c175c028f0ac100a3c000c028f001300a3c04cc028f0cd500a3c1fbc028f0cd70352404ce0e2601338350804ce05de0133816d823d2025305310094c153c025305470094c0cbc0253032d0094c0994025302670094c1fdc025306e10094c04a402670d010099c0824026700790099c23640267092d0681404a60a6201298197804a6065a01298132804a618ea012980ff804a61672012980e5804a61b260129856f8340a001b05470006c1fcc001b032f0006c0cb4001b000b0006c0994001b02670006c1fdc001b06e10006c1424001b00050006c0b8c001b00890006c021c001b008d0006c022c001b00910006c0bfc001b000d0094c340c025301290099c153c026705310099c2e8c026702090099c340402670c750099c07fc02670b390099c1a9402670adf06c9404a60fe601298730804a61bca01298578804a60c52012981d8804a608820129819f804a6087e01298222804a60bb6012980db804a61a12012985bf804a607ce012984b7804a611320129840f804a60b5a012984b8804a603fe0d008006c1fcc001b032f0006c0cb4001b000b0006c0994001b06e10006c142c001b00050006c021c001b008d0006c022c001b02ff0006c2bc4001b055b0006c0034025305310094c18a4025303b10094c1104025301cb0094c06dc02530d050094c292c025307170094c0b9c0f61) (ReplayFast.packedGroup 3 0x14b82c28052e0afe014b85328052e0296014d81278053600ee014d872d805361582014d810a805360c16014d807a8053616820a1280a5c2bc4029705e100a5c1774029707f300a5c0cbc0297058500a5c0224029705d700a5c18dc0297057f00a5c29940297063100a5c151c0297008700a5c176c0297062900a5c14c40297054f00a5c3164029702df00a5c022c0297008d00a5c03dc029705d900a5c0bfc0297000500a5c004c029705df00a5c04340297091100a5c0c0c02970e7300a5c242c0297001100a5c0cb4029700b300a5c180c029705e700a5c1ab4029706d500a5c22d40297082300a5c024402970e9500a5c390c0297032900a5c37940297031b00a5c0a740297060b00a5c03d40297))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b80468052e01ee014b82ee8052e0bb2014b817f8052e000a014b80098052e0112014b82eb8052e0c6e014b82ed8052e0bbe014b80438052e0c52014b80868052e1222014b81818052e1ce6014b84858052e0022014b83018052e0bce014b83568052e0daa014b84118052e15f6014b845a8052e0122014b874a8052e1c86014b81948052e065e) (ReplayFast.packedGroup 0 0x14b83f98052e15e2014b82f08052e0116))))
def a16 : List (Nat × Nat) := [(2,0x18207f027010407e019), (5,0x30415c08503f810407e018), (6,0x2e807141900c105f02bc10a07f027012003c018), (9,0x64030410a07f027012008203f), (134,0x32e83201820be05d82dc15e0a104f021009c0480208078030011), (148,0x38a0c105f02ec16e0af04f8214074036), (153,0xee05f02c015e0aa01c00c00520240100044018008), (159,0x35882000fe06102a014009a03c010007402800c), (163,0x1b60c105f02ec16e0ae056027c114041), (165,0x2e883941900c105782780fe04e026812008203f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xde500b0c18c402c3016100b1c093c02c7007700b1c396c02c70ac100b1c003c02c7021500b1c23bc0c15016180038058606360161814e805860c160161807d8058611c60161809d8058602ba016180b180586154e016183a2805860faa0a6c8056c0234015b014d0056c28b4015b05d70056c176c015b05df0056c1fcc015b09f30056c1ab4015b08410056c1b54015b00130056c164c015b03c70056c3454015b02ff0056c024c015b008b0056c021c015b00890056c0014015b015f0056c2bc4015b05e10056c18d4015b03c10056c2bec015b06290056c18dc015b00f70056c1774015b05d90056c2444015b032f0056c0cb4015b00ad00b0c390c02c30de500b0c095c02c301f300b0c07b402c30f0b00b0c396c02c30ef700b0c0f0c02c3031b00b0c0a7402c3058100b0c160c02c3083900b0c03e402c3060b00b0c315402c30bf701e44057e15e2015f85168057e0bae015f82ed8057e0c52015f82f08057e0c6a015f831b8057e0bba015f82ec8057e1222015f82a58057e0fe6015f807b8057e0b26015f87218057e065e015f81968057e1bca015f83fb8057e04ce015f81e08057e1a12015f81278057e00ee015f80a88057e04ae015f80f98057e146a015f871d8057e0786015f80078057e0c62015f85608057e1c12015f80038057e00c6015f80998057e05e60a5e80a8c1fcc02a3032f00a8c0cb402a3026500a8c099c02a307f700a8c2bc402a305e100a8c18dc02a305db00a8c18a402a3053100a8c153c02a3054b00a8c377c02a307d100a8c340c02a30ba300a8c082402a30cd500a8c340402a30b3900a8c364c02a3071f00a8c342c02a302b100a8c030402a302cb00a8c1b9c0dc5014d83f9805360026014d82c980536000a014d804480536010e014d8046805360126014d817f805360652014d8197805360016014d80a6805460fee01518287805460a26015180a88057e0252015f85ab81ada02a3032f00a8c144c02a3050f00a8c0cb402a3026500a8c1fdc02a3037500a8c10dc02a3054b00a8c079c02a3071b00a8c06dc02a3012f0690405360fe6014d873080536065e014d81968053615e2014d82f080536029a0151831b80546102a015182eb805460bbe0151851880546162e01518082805460aba015182b18054604c601518714805461a8e0a148082c2054020b05df0082c178c020b0af10082c18a4020b05e10082c18dc020b05d70082c1fcc020b0e610082c1b0c020b0b0b0082c0cb4020b032f0082c02bc020b0e950082c390c020b0de50082c35b4020b0da30082c00bc020b0c3b0082c186c020b038f0082c041402a3030f00a8c1ab402a308b500a8c1b5402a3015100afc083c02bf021500afc084402bf081f00afc182c02bf081d00afc001c02350151840a805460bbe015182f1805460c3601518356805460daa015183f9805461cc2015183618054601f20151845a805461876015182a580546161601518721805461bca01518647805461a9a0151818d805461a4601518305805461946015185fb810f2029b0b0b00a6c1fcc029b0e6100a6c2bc4029b05e100a6c1774029b05d900a6c0cbc029b0de500a6c151c029b010d00a6c095c029b06a300a6c079c029b0ecf00a6c2c5c029b0a3500a6c0794029b05d700a6c176c029b05df00a6c18a4029b0f0b00a6c14c4029b0e5b00a6c1ea4029b0c5900a6c3bdc029b0d8d00a6c00d4029b0e3300a6c0db4029b038100a6c2b04029b036b00a6c003c11dd010d8585804360fe6010d819780436065a010d8578804360296010d8518804360bae010d82ed804360bbe010d8314804360a9e010d8078804360ac6010d82b08043604c6010d878580436169605a08005c0224001700870005c02340017008b0005c0bfc00170af10005c1784001707f30005c18d4001709770005c204c0017000b0086c175c021b05470086c18a4021b0a310086c2c5c021b054f0086c14c4021b01bd0086c052c021b02290086c2c14021b0b030086c1474021b0c3f06f04004e000a001380468004e0116001385788004e0bc2001383f98004e0026010d80868053612ee014d82078053606de014d81d4805361606014d80f38052a021b00130086c0014021b00890086c021c021b008d0086c0bfc021b07f30086c0cbc021b032d0086c3984021b010d00a6c28c4029b0a2d00a6c2c5c029b0b0b00a6c052c029b042900a6c10c4029b0d6d00a6c35e4029b055d00a6c158c029b0211050a4052e065e014b80de8052e1916014b86e58052e0aba0b3c8086c004c021b00890086c021c021b02ff0086c1fcc021b032f0086c2bc4021b05e10086c175c021b05db0086c18dc021b05df0086c18a4021b05470086c180c021b054f0086c14c4021b08230086c04340297014b00a6c3c2c029b0d4100a6c3474029b0dd500a6c3164029b01e703d44052e0a62014b83f98052e04ae014b81078052e0422014b878283072028307f300a0c0cbc0283032d00a0c098402830d4300a0c095c1ba9010d82eb804360bb6010d82ef804360c06010d82f3804360d5a010d836a804360026010d84118043615f6010d845a80436010e010d8578804360c52010d82f0804360112010d831b80436000a010d8046804360116010d8049804360122010d817f804360fe6010d874a804361c86010d8194804360bba010d82ec80436065e010d8196804361222010d807b80436162a010d808680506029601418410805061652014182d58050604c2014186a1805060c6201418684805061b3e0141812c80506042a01418703805061c0a014186538050612160141871b805060c16014180078050607720141807e8050612c201418308805061b06014184b28050606320141809e805060282014d830480536077e014d815781b8a029705d700a5c176c029705df00a5c180c0297082300a5c2bc4029705e100a5c02240297063700a5c021c0297062900a5c14c40297001300a5c0bfc029707f300a5c0cbc0297030300a5c052c029b055500a6c3bdc029b0d3f00a6c351c1e09) (ReplayFast.packedGroup 3 0x1230062c031412f500ad817f802b6012600ad8045802b6011a00ad8043802b6011200ad8002802b6002600ad80a6802b602be00ad8578802b60bc200ad8516802b60bae00ad831b802b60bb600ad8314802b60a6200ad82ef802b60c6a00ad82ee802b60bb200ad8488802b60a9600ad83f9802b601ee00ad82c9802b6065200ad81e0802b606aa00ad81e3802b6073e00ad84f9802b615f600ad868a802b6144a00ad8356802b60baa00ad836a802b615fa00ad8056805861ce6016184858058602c2016386a48058e0422016380fa8058e121a0e5c80b0c2bc402c305e100b0c175c02c3063500b0c2bec02c305db00b0c18a402c307f300b0c3a5402c30e4300b0c177402c3032f00b0c0cb402c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e50062c2bc4018b06290062c1784018b06350062c18dc018b00f70062c1774018b05d90062c2444018b0e950062c390c018b0de50062c350c018b0d470062c0964018b02570062c0854018b0e070062c3814018b06310062c341c018b0d9d0062c001c018b090b0062c003c018b08ef0062c29fc018b03d70062c03e4018b0e090062c3604018b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5ab0062c0bfc018b00930062c022c018b008d0062c021c018b00890062c0014018b00130062c0534018b015f0062c28b4018b05d70062c176c018b05df0062c178c018b) (ReplayFast.packedGroup 0 0x62c1fcc018b032f0062c0cb4018b00ad0062c0984018b))))))
def a17 : List (Nat × Nat) := [(5,0x30415c09f03f810407e018), (9,0x32018207f027012008203f), (86,0x3301900c103f813808203f), (98,0x33c1900c103f813808203f), (130,0x7f03501820be05b02bc14009f04c821009c04902080e8070036), (134,0x6082f816e0af050027c10804e02080e806c018), (160,0xcf066830417c0b7057827c108041), (165,0x7141820b7050027c13208e), (166,0x32018209f03f813808203f), (168,0x2fc83201820be05782b01400990428104074036), (175,0x1900c105f027810a04e024810407403801b00b803c018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8980688022601ae0089830e802261d02008984c8829fa001300870004c2bc4001306290004c176c001305d70004c205c001305e30004c0904001307f30004c0cb40013032f0004c097c001305a30004c1b84001300070004c3a5400130e430004c379400130dd50004c006c001304490004c113c00130c390004c186c00130f290004c1ac400130d150004c386c0013009f0004c029c001301890004c02240013008d0004c0024012708130049c213401270dad0049c0d04012700910049c225c01270da10049c2e1401270b910049c377401270aa30049c114c012704510049c28ac012702e50049c141c01270837040140246102e009182f1802460c3600918356802461082009180ce802460fe60091819680246065e009182d180246089200918059802460d620091812f802460b5200918003802461d2a00918721802461bca0091841c8024615da009185718024612ce00918229802461cd200918344802461d2208be8004c1fcc001306e10004c2bc4001306290004c205c0013032d0004c0cbc0013025f0004c3754001305a30004c1124001306b10004c113c00130d150004c390c00130e950004c3794001300870004c001c0013001b0004c3ca4001300a70004c02240013012d0004c178c0013061b0004c176c001305d70004c0904001306cb0004c3984001300ed0004c002401230a370048c11340123030f0048c03cc01230ccd0048c042c1401008d83f9802360dc2008d8578802360c52008d840b802360b46008d8224802360d62008d8227802361a2a008d8721802361d2a008d86f280236010e008d8003802360036008d879480236014e008d8044802360136008d82ed802360bae008d82f1802360c36008d870d802360482008d836580236065a008d81978023604be008d8045802361026008d87308023601da008d851b80236089a008d8079821fa011705d70045c178c0117061b0045c386c011706ad0045c1fcc01170c390045c001c01170e430045c36b4011708690045c213c1e4d008982ed802260bae008982f1802260c360089870d802260d5a008983f980226187200898003802261c860089816d80226161600898409802261b5a0089843480226109e0f268043c2bc4010f06290043c176c010f05d70043c205c010f05e30043c0904010f07f30043c0cb4010f032f0043c097c010f05a30043c1b84010f02e90043c390c010f0de50043c28c4010f0b170043c245c010f014b0043c357c010f0a2b0043c0b6c010f0b050043c1124010f03410043c186c010f0ec10043c37cc010f08970043c0a241a59000783f98001e15e20007817f8001e0122000780458001e011a000780438001e0112000780028001e000e009383708024e012600f98005803e6015a00f98314803e60bb600f9840a803e60bae00f9858b80432015b07f30056c1b84015b0b0b0056c0cb4015b032f0056c097c015b05a30056c16a4015b0af10056c1784015b00ad007cc18dc01f305d7007cc28c401f30b17007cc152c01f30da3007cc369401f301bf007cc06ec01f301e3007cc2cc401f30c5d057b402b60fe600ad8730802b6161600ad874a802b61c8600ad8578802b60bc200ad82ee802b60bb200ad8086802b604ae00ad80f3802b603d600ad8767802b6162e00ad8758802b61dee00ad801a802b61b1a00ad864b802b6063600ad8719802b606da00ad81bb802b6158200ad863780e02012707f30049c0cb40127032f0049c097c012706e10049c2bc4012705e10049c1774012705d90049c28b4012709110049c175c012705db0049c18dc012706350049c18a40127054f0049c14c4012700c50049c004c012702e70049c02b4012708d90049c08dc01270093007cc1eb401f30257007cc143401f305250733402b60a6200ad8370802b60b5200ad8103802b61a9e00ad857b802b6038207ee8049c0b9c01270af10049c178401270a2d0049c175c012706370049c176c012706290049c14c40127054f0049c18d40127054b0049c1fcc0127032d0049c0cbc0127025f0049c168c012705a90049c3794012708d90049c08dc012702350049c340c012707ad0049c14a401270cd70049c0714012709ad0049c1494012701ff0049c0894012702df0049c34040127056b0049c2d8c012702a30049c15bc012702af0049c01dc012702750049c0f54012703c10049c2f1c07a5001385788004e0bc2001382ee8004e0bb2001384888004e0fe6001384858004e146a0d9e8003c0014000f00890003c021c000f008d0003c022c000f00930003c0bfc000f0af10003c1784000f05dd0003c1764000f07f30003c0cbc000f032d0003c004c000f014d0003c28b4000f09110003c175c000f05db0003c18dc000f06350003c18a4000f015f0003c02b4000f02610003c0314000f0007007cc242c01f30a3506cf403160a6200c582a5803160fe600c580fa80316177600c5866b8031615ee00c5868180316040e0ba28003c0234000f014d0003c28b4000f05d70003c176c000f05df0003c178c000f00c50003c186c000f07f30003c02b4000f05ab0003c0bfc000f00930003c022c000f00870003c0224000f00050003c004c000f015f0003c2bc4000f06290003c1784000f06350003c18dc000f00f70003c0244000f0e430003c0ca4000f05dd0003c3794000f06310003c001c01f300f9007dc03ec023708bf008dc34cc02370d23008dc363402370633008dc2b04023702db008dc003c02370963008dc0bcc026500fb8003803ee0bae00fb82ed803ee0bbe00fb82f1803ee0c3600fb83f9803ee065a00fb8197803ee015e00fb874a803ee1c8600fb8194803ee15e200fb82f0803ee0bba00fb86f2803ee01f6011b84c58046e0236012384718048e0c66012380ae8048e1bc60123816d82a9a01f30a2d007cc175c01f305db007cc177c01f305e3007cc186c01f30af1007cc178401f30635007cc1fcc01f300f7007cc0cb401f3032f007cc02bc01f30e95007cc390c01f30de5007cc085401f30e07007cc046c079d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8987948022601620089804f80226014e008980b48022603120089877b802261026008980448024e110a009382258024e0d5a0093870d8024e1082009380468024e0bda009383c38024e0226009383ca8024e001e009385368024e13f6009384268024e1e4e009380248024e1366077a8046c1ab4011b08410046c1fcc011b0e430046c3a54011b0de50046c001c011b0f290046c04b4011b032d0046c0cbc011b025f0046c168c011b05a90046c0ca4011b0e810046c3a14011b08bf0046c17fc011b00fd0046c041c011b0a4f0046c263c10710089826880226102e008982f1802260bca0089833c80226065a008981978022604be008982d4802260022008984a0802261d32008984328022608ae) (ReplayFast.packedGroup 2 0x260fe6000982d1800260dc2000982d48002606020009817480026000e0009874a800261c860009819480026065a000986f28002615e20009831480026102e000982ed800260bae000980438002605c6000980048022604ae0089812d8022603d6008980f48022603ca0089858c80226146e00898268802260932))))
def a18 : List (Nat × Nat) := [(3,0xc103f813808203f), (4,0xc906082e816e09f03f813808203a), (9,0xd406082ec16e09e0208078038018), (67,0xc906082e816e09f0270104074018), (69,0x3ab1974bf012e06703040fe064027010405e00e), (70,0xd6210007e833c1920c105801fc0c204e02080f0032011), (72,0xa083381920c105d02440fe06e030813808203a), (86,0xc906082f81760af04f813808203c01d00d803c018), (98,0x3501820be05d82dc15e0a904c8210082036)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f3001fc1ac4007f0a7b001fc096c007f032d001fc0cbc007f025f001fc168c007f05a9001fc001c007f0e95001fc390c007f0329001fc2bc4007f05e1001fc1774007f05d9001fc3794007f0a31001fc3b3c007f0a35001fc175c007f0635001fc00fc00c7084d0031c3b4c00c7090f0031c2c4c00c700f30031c050c00c708930031c17b400c70e850031c17fc00c704cd0031c290c00c70bfb0031c05a400c70bb707a2400fe0022003f802f800fe007e0063804d8018e01320063825a8018e10ca006383a38018e0706006386e682ffa00bf0011002fc16d400bf0ba701c1401661a2e0e348012c1fcc004b06e10012c16a4004b02570012c3bdc004b01e90012c079c004b025b0012c0024004b04cf0012c0904004b032d0012c0cbc004b025f0012c168c004b03010012c0ba4004b00070012c3a54004b0e430012c2bc4004b05e10012c1774004b05d90012c3794004b0025002cc28c400b30ecf002cc28d400b3037b002cc0d9c00b3034f002cc0dc400b305d7002cc345400b30f09002cc176c00b30afd002cc177c00b30885002cc1ab400b30063002cc017c00b30067002cc027c00b30099002cc12cc00b304c9002cc3d1400b3005903ce4018e1082006382678018e065a006381978018e04be006382d48018e06520063825a8018e093a0063804c8018e109a006380538018e02d2006380c48018e1b6a006385cd8018e09e60063827a8018e0bda0063874082ab200bf07f3002fc0c0400bf01e7002fc28c400bf05d7002fc176c00bf05df002fc221400bf06ad002fc210400bf05a3002fc0dec00bf0d15002fc07ac00bf0379002fc0ba400bf0af1002fc178400bf05dd002fc176400bf0a35002fc07a400bf0ecf002fc096c00bf0257002fc133c00bf032d002fc0cbc00bf025f002fc16a400bf0007002fc390c00bf0329002fc379400bf0945002fc238400bf005f0031c018c0163084d0058c02dc016307950058c20e4016305ed0058c3a0401630e850058c3a840163037d0058c2944149d006383568018e099e006380038018e0fe60063874a8018e1c86006381978018e065a006386f28018e00d200638031802c6017200b1805b802c61dfa00b184d9802c6107200b180c8802c60eca00b184da81d8a00c707f30031c390c00c70e950031c001c00c704cf0031c01a400c705d70031c176c00c705df0031c2bc400c705e10031c177400c7032d0031c379400c7069b0031c36d400c704f30031c13e400c7008d0031c012400c70f450031c003c00c700590031c1e7400c7006304ae40236099e008d8578802360bc2008d82ee802361bca008d84d780236132a0f448034c2bc400d305e10034c177400d30de50034c029c00d300690046c0264011b074f0046c1324011b000f07a24017e1462005f83f98017e065a005f81978017e04be005f82d18017e0dc2005f82d48017e15e2005f82f08017e0bba005f86f28017e08ee005f844a8017e109a005f834d8017e1e8a005f83188017e08fe005f80078017e00b2005f86b38017e1d420c808012c1fcc004b06e10012c16a4004b02570012c3bdc004b0b030012c0794004b01e90012c07ac004b01e70012c0024004b04cf0012c168c004b03010012c0ba4004b00070012c3a54004b0e430012c2bc4004b05e10012c1774004b05d90012c0cb4004b0de50012c132c004b0f290012c027c004b009d0012c029c004b0025002fc0d1c00bf0a37002fc0cec00bf0337002fc0cc400bf0cc5002fc311400bf05d7002fc289c00bf05db002fc304400bf05df002fc221400bf0e11002fc249400bf07c9002fc271400bf02e1002fc0b5400bf0477002fc3c6c00bf05c1002fc017c011b0bbd0046c1e24011b02ef03aa400960fe600258721800961d2a002586f28009600120025826780096000e0025879480096013a0025804d80096013e00258265800960dc2002582d48009604ae0025877b8009603ca002580f58009603ce002582d18009606020025804680096112e0025820a8009607be002581b080096072e00258442800960932002584a2800960bbe002582ed800960bae00258514800960baa0025857e80096110e002586178009611520025878b80096004a0f188046c1fcc011b0e430046c3a54011b0de50046c0024011b04cf0046c001c011b0f290046c0674011b012d0046c029c011b009d0046c027c011b04cb0046c0c04011b08830046c1b84011b05a90046c095c011b0ef70046c0cb4011b032f0046c097c011b0d050046c2c0c011b01e50046c079c011b025b0046c0904011b05a30046c0ba4011b03290046c02c4011b0e810046c3a14011b008d0076c221401db05df0076c176c01db08130076c175c01db0b190076c126401db09450076c2dec01db00930076c3c5401db0e0d0076c28e401db05ff0076c050c01db00fd0076c041c01db07ed0076c1a0401db06830076c21cc01db098f0076c21d401db04770333402c60fe600b18721802c61d2a00b186f2802c6001200b18267802c6000e00b18794802c6033a00b180c4802c60dc200b182d4802c604ae00b1877b802c6060200b18196802c615e200b182f0802c6016200ed82eb803b60bb600ed831a803b60bbe00ed8442803b60d5a00ed8420803b60bda00ed85bc803b6173600ed841c803b6136605b68058c1fcc01630e430058c3a5401630de50058c0024016304cf0058c001c01630f290058c0624016300ab0058c02740163009f0058c1b84016305a90058c095c01630ef70058c0cb40163032f0058c097c01630d050058c2c0c016301e50058c079c016302410058c168c016303010058c0ba401630b190058c1264016309450058c0224016308850058c177c016308130058c024c01630f150058c361c01630b790058c2e6c01630bb90058c1e54016301810058c1254016304d30058c2a640cbd009387948024e013a0093804d8024e0996009384438024e185e009384548024e0f92009381708024e02420093838b8024e05ca0bf88044c386c01130e110044c221c0f91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6e10012c16a4004b02e90012c001c004b0e950012c390c004b03290012c2bc4004b05e10012c1774004b05d90012c3794004b0b030012c3414004b0ef70012c009400730059001cc00fc00730f29001cc027c0073009d001cc018c00730a37001cc227c00730cc5001cc175c007305d5001cc2a14007305db001cc0b9400730039005bc177c016f0717005bc178c016f02e1005bc1794016f0925005bc2e3c016f00b1005bc17fc016f0ce701a5402c60fe600b18196802c6065e00b1812f802c60b4600b182d4802c61d0a0ea48031c1fcc00c70e430031c3a5400c70de50031c133c00c700070031c3ca400c7009b0031c027c00c7032d0031c2bc400c705e10031c018c016306350058c175c01630b190058c12640163093f0058c004401630c130058c2194016300d10058c2c440163088703a24018e0fe6006387218018e1d2a006386f28018e099e006380038018e1e52006380b48018e025a0063804d8018e013e006383588018e065a006381978018e04be006383708018e00c600b18075802c60bae00b182ed802c60bbe00b182f1802c60bca00b18033802c6073a00b1853f802c601e60cc28033c132c00cf00070033c1fcc00cf0e950033c390c00cf0af10033c178400cf05dd0033c0cb400cf0de50033c050c00cf00f50033c1d6400cf0bfb0033c036c00cf0ba507a24018e0932006380088018e1826006384328018e01a20063806b8018e1b9a006383a68018e17c2006383ac82d9a007f) (ReplayFast.packedGroup 1 0x12c0794004b01e90012c07ac004b01e70012c096c004b02570012c0024004b04cf0012c0904004b07f30012c0cb4004b032f0012c097c004b))))
def a19 : List (Nat × Nat) := [(18,0x19e0c906082e816e0a104f81fc09c041), (44,0x4001e20e406a033c1920c5058023810804e), (47,0x8803c01c009802680c005e02000e806002200e), (51,0x2e885c02200c103f81c409c04d02080bc032011), (52,0x2e884bc18208002080f807803000e804401c008), (68,0x1ac4ba011c08c018408203b00e806402200a), (70,0x5d1097030410006802080f8076030017809801c008), (73,0x2e815501bc0be04f827013008e040018408203e01e00c005e02000e806402200a), (88,0x10007f03e41e00cf064830409c041)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f30042c1b84010b032d0042c0cbc010b025f0042c3754010b04cf0042c0904010b05470042c16a4010b0e950042c390c010b03290042c2bc4010b05e10042c1774010b0de50042c02cc010b00f30042c021401730f29005cc026401730a43005cc12cc017304b5005cc1324017300ab005cc175c01730f45005cc18c4017305db005cc2334017305df005cc178c0173061b005cc1ab401730839005cc2104017305ed005cc17fc01730689005cc39a401730d77005cc2d2401730ae9005cc164401730297005cc35a401730211005cc1cdc01730dfd005cc0e0401730373005cc0c8401730319005cc050c1dc500ab86f2802ae0fe600ab8518802ae122e00ab80a5802ae145600ab816d837ca010b00070042c0024010b00250042c00e4010b00f30042c1fcc010b032d0042c0cbc010b00b30042c1b84010b025f0042c3754010b0e950042c390c010b0de50042c026c010b012d0042c02140157074d0055c1d4401570a0d0055c0364015702d50055c1674015707770055c20e4015703090055c186c015707350055c178c015705df0055c176c015705d70055c3c9c01570003051840216025a0085804d80216000e0085800480216004a0085801c8021601e6008583f980216065a008581978021601660085853d802160dc20085812f802161baa00858365802161d2a008587218021615e2008582f0802160bba008582ec802161bca0085816d80216029600858042802ae146200ab81a8802ae06d200ab82eb802ae144e00ab82ed802ae0c2e00ab82ef802ae15fa00ab82f1802ae109a00ab830d802ae06e600ab841c802ae179200ab82ce802ae0b8200ab806c802ae08f607448042c0b6c010b012d0042c02ac010b009d0042c027c010b00070042c0024010b00250042c00e4010b00f30042c1fcc010b032d0042c0cbc010b00b30042c1b84010b025f0042c3754010b081b0042c133c010b02410042c151c010b0e950042c390c010b0de50042c132c010b08730042c330c010b08fd0042c2104010b00d10042c186c010b05e30042c177c010b05db0042c175c010b00b90042c28a4010b05d50042c2bf4010b04910042c1254010b04970042c1354010b08750042c1f9c010b00850069c2e3c01a703530069c060401a703650069c1a2401a705530069c377401a70d7102f640346107200d1841d8034602160a00805cc0b6c0173009b005cc1fcc01730a7b005cc0904017306cb005cc0cb40173032f005cc097c017306e1005cc0004017305c1005cc21dc017301c7005cc2e9401730b07005cc2074017301fb052d4000609960001805180006013a0001804d800061bca00018000802e6090600b98495802e619a200b983b683c9a007307f3001cc1b840073032d001cc0cbc0073025f001cc3754007304cf001cc0904007306cb001cc168c00730e95001cc390c00730de5001cc225c007303e1001cc0d8c00730461001cc186c00730a7b001cc178c007305df001cc176c007305d7001cc28a4007305d5001cc2bf400730039005cc28ac01730553005cc245c0173037f005cc132c01730f29005cc026c0173009d005cc0294017300a7005cc018c01730ddd005cc02dc0173084d005cc204c01730bc9005cc2bdc017305c1005cc073c01730001005cc1204017306f7005cc1d2401730d19005cc0b7c0e6500b783f9802de065a00b786f2802de10fe00b7806a802de01a600b783a7802de000200b78001802de179a0f268031c176c00c705d70031c1fcc00c7032d0031c379400c702db0031c2c2c00c7087f0031c204c00c700d50031c034c00c70c890031c365c00c704730031c2f341e4d003983f9800e60dc200398196800e6065e0039812f800e61baa0039844b800e60c36003982f1800e60bbe003982ed800e60bae003982d1800e608c200398267800e605d20039874a800e61c86003986f2800e61d820039801c8018e02960063816d8018e00220063804c8018e099a006382648018e08d6006381f68018e0516006380d781cd2002300110031c027c00c7009b0031c295400c700d103a6400e608c200398008800e605ce003981b1800e607c20039844b800e60c36003982f1800e60bbe003982ed800e60bae00398514800e60baa0039857e800e605ba00398267800e606fe0039874d800e61e5200398068800e6013e0039804d800e60e8a0039849f8221a004b00090012c133c004b02410012c1fcc004b05a30012c0ba4004b00070012c3a54004b0e430012c0cb4004b0de50012c079c004b01eb0012c07a4004b01e50012c0094007300390031c018c016f037f005bc225c016f03e1005bc0d8c016f0461005bc0e64016f0f29005bc186c016f0e9b005bc0044016f009f005bc026c016f05e3005bc0344016f0745005bc24fc016f05df005bc221c016f05db005bc2bf4016f05d7005bc28a40ba90063840d8018e04ae006382678018e0fe6006382d18018e0dc2006382d48018e000e0063874a8018e1c86006385788018e0bc2006382ee8018e0bb2006381978018e065a006386f28018e00c600b78484802de163200b781a9802de073600b781c3802de072a00b78794802de0bae00b7868a802de1e3a00b7853d802de01e600b7804d802de025a00b780b4802de0bb600b7857e802de198600b782ef802de10fe00b78426802de0bc600b7816d802de071600b7830d802de1aa600b786c6802de1cd608be8031c133c00c7003f0031c202c00c703770031c202400c705e30031c3ca400c704990031c177c00c7009f0031c027400c705db0031c251400c705d70044400fe0166003f8079800fe0022003f8088800fe1d36003f841c800fe027e003f82ce800fe096a003f809680262007304cf001cc1fcc00730e95001cc390c00730af1001cc1784007305dd001cc176400730de5001cc0d1400730333001cc0ce400730cc5001cc0d2400730913001cc311400730a7b001cc289c00730c29001cc0444007304cb001cc30440073009f001cc027400730e9b001cc1e340073069b001cc38441389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f30024c168c009306e10024c0cb40093032f0024c097c00930dd50024c20240093080b0024c178c009305df0024c176c009305d70024c386c009302e90024c001c00930e430024c3794009309170024c052c00930a2b0024c0b6c00930b0b0024c3b04009309450024c3bf4009304130024c1a6c009300b90024c034c00930f270024c012401ab077b006ac2624136500d380538034e013600d380078034e135e00d3823f81d3a017305db005cc12cc017304c9005cc2d6c017302f50793402ce0fe600b382d1802ce1d2a00b38721802ce1bca00b38794802ce013200b38521802ce06ee00b38264802ce08ce00b38145802ce07d600b380d781cd2010b00070042c0024010b00250042c00e4010b) (ReplayFast.packedGroup 2 0x9b82a88026e0fe6009b82d18026e1012009b83568026e1082009b82328026e06be009b81ee8026e0b52009b80038026e1d2a009b81968026e0432009b812e8026e0592009b81668026e08d2009b82ff8026e173609cc8024c029c009300a50024c028c0093009b0024c027c0093))))
def a20 : List (Nat × Nat) := [(0,0x17e02820c1028013408203000c804401e007), (8,0x28204d022810406002000e805002200e), (18,0xc906082e816e0a104f81fc09c041), (28,0x7003241820b7050027c0c004e02080f8076011), (31,0x3381980c504e026012008003f818409c04d022810407c03c018008003a011), (36,0x141064830416e0a004f82640fe04e0260104076011), (49,0x6342aa04b8258110060827c11e084026810407c03b0180064024011), (66,0x3801920c105d02dc13e07f0270134082011), (77,0x2fc17c0bc03c419c0c906082f81700ad05001fc0bc054027013008203b), (85,0x5d0064830416e0a004f818409a0410180060028011), (89,0xa003381920c105b827c0c204e026010407c03c), (91,0x2fc1550258110060813408203b018006402200e), (92,0xc6812c06082b808203b01c80c003a011), (104,0xd6216004001fc0c205602a014009a019), (105,0x50407c03b01800bc05a02000e804401c007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf800d802be058a00af874e802be1a5200af8234802be0fd600af86b2802be06ee00af8185802be0ab600af84e1802be014200af8794802be05fe00af8051802be056a00af82b9802be1cb200af80f5827b2014706fb0051c0a9415a100a180528028602fa00a180c480286124e00a186718028612aa00a1819080286064a00a1840b80286047e06fa8007c202c001f05e30007c177c001f05db0007c175c001f001b0007c252c001f04690007c3b7c001f02cb0007c027c001f032d0007c0cbc001f05f90007c097c001f0de50007c001c001f00030007c3c9c001f0f5b0007c1364001f0a2b0007c003c1d2d009f82ed8027e1e460ed8804ec0a1c013b02cf004ec22ec013b0e4f004ec11a4013b05f906fd4000e0fe6000381978000e04be000384058000e0bc6000382ef8000e0bb60003871f8000e000e000386f28000e1012000381808000e0036000381948000e099a0003804c8000e014a000380b48000e02fa000380c48000e033a00038001802760072009d8279802760272009d870e8027602aa009d80ab80276060a009d87938027615c6009d846880276061e009d841c80276116e009d826980276112e009d81e08027601fe009d80f5802760f06009d804e8027e097e009f84a58027e0f2e009f82348027e1c2a082e804ec202c013b05e3004ec177c013b05db004ec175c013b08dd004ec2534013b0817004ec0e54013b054f07c34009e05aa00278013802760e4a009d817681daa000704cd0001c05a4000703290001c20240007080b0001c178c000705df0001c176c000701a90001c00e4000703050001c1fcc0007032d0001c0cbc0007025f0001c38fc0007031d0001c175c000706ad0001c05f4000700a50001c028c0007009d0001c13e4000704f70001c13d4000700b50001c236c00070af50001c2ab4000704690001c104c000709ef0001c3b7c00070e610001c0d1400070c970001c0b2c00070f5b0001c28ac0007094d0001c3c9c000708990001c20b4000705b30001c000c06ed009d8266802760fe6009d82d480276065e009d819680276000e009d80d4802761012009d83568027608ca009d868a8027606be009d819480276033a009d80be802761b06009d804e8027e09e2009f80b78027e1b36009f84b58027e152e009f83b28027e1072009f845b8027e09da009f826f821e2013b080b004ec178c013b05df004ec176c013b0e3f004ec06a4013b0169004ec0ca4013b0809004ec360c013b075d004ec1334013b0039004ec1fcc013b032d004ec0cbc013b025f004ec1b84013b05a9004ec0c04013b0007004ec3794013b05d7004ec386c013b06ad004ec1194013b0d15004ec0d7c013b001b004ec0674013b017d004ec028c013b08b9004ec25b4013b06bb004ec22bc013b0501004ec3c9c013b0469004ec2a5c013b0ae5004ec1e8c013b0321004ec05c4013b030f004ec10dc013b009d004fc1dd4013f076f004fc11dc013f047f004fc1704013f026d004fc027c014307690050c136c014308390050c203c014308970050c0a0c014301cd03984027e0612009f826b8027e101e009f80e681cc2013b030f004ec1334013b0305004ec1fcc013b032d004ec05f4013b009f004ec12fc013b04a7004ec1da4013b0309004ec135c013b011f004ec222c013b0897004ec13bc013b04e7004ec3124105d009b83f98026e065e009b81968026e1c7e009b80d38026e0d5a009b81948026e02fa009b80b48026e015e009b809b8026e1b06009b83ad8026e0eba009b80618026e017e009b85e78026e0e32009b87938026e02de06ba8042c0b2c010b07f30042c0cb4010b032f0042c097c010b0f5b0042c28ac010b0de50042c1334010b017d0042c0284010b009f0042c0c3c010b0da10042c28b4010b00490042c35ac010b0a670042c20c4010b031f0042c1e641c29003983f9800e6065a0039871f800e6132e0039801c802161b06075a8024c368400930a2d0024c0b2c00930de50024c3d6c0093070d0024c28ac0093030d0024c346400930c8d0024c1f740093054b0024c0b7c0d8d0039818a800e60d5a00398420800e60fe60039874a800e61c860039818e800e61b06003983ac800e6063200398731800e60bfe0039809c800e61b120f268004c1fcc001306e10004c0cb40013032f0004c097c001300250004c375400130009001cc133c00730241001cc151c007305a3001cc16a4007302e9001cc001c00730e95001cc390c007300390024c02140093080b0024c178c009305df0024c176c009305d70024c02cc0093009f0024c0274009300a30024c02940093012d0024c05a40093017d0024c06240093019d0024c012401370a31004dc026c01ab03eb006ac329401ab00d7006ac035401b304f3006cc13e401b304f5006cc2d4c01b30aab006cc118c01b30b0b06984035e099600d784048035e101600d782f18035e0bbe00d782ed8035e0bae00d7870d8035e05ba00d783f98035e1d2a00d781968035e1bca00d787518035e118a00d785bc8035e131e00d7878d8035e08d200d7864b8035e16fa00d781648035e043a0b36806ac132c01ab07f3006ac168c01ab0809006ac0cb401ab032f006ac097c01ab06e1006ac16a401ab0007006ac3a5401ab0e43006ac0ca401ab0de5006ac20e401ab00d5006bc118c01af0c95006bc360c01af059d006bc333401af04e903d140356101200d5810e8035601aa00d784d98035e082600d78585834c201ab0809006ac1ab401ab0841006ac2b8c01ab0aed006ac2d2408cd009b82658026e0fe6009b82d18026e1012009b84058026e0bc6009b82ef8026e0bb6009b82eb8026e1c36009b82678026e000e009b874a8026e1c86009b81968026e1bca009b80018026e118a009b841c8026e014e009b804d80356103e00d5825280356169e00d583b78035609fe00d5827980356117200d580c2803561caa07a28053c000c014f04cb0053c2024014f03290053c118c014f0c950053c20b4014f059d0053c3334014f04e90053c360c0f45) (ReplayFast.packedGroup 3 0xf818a8003e0bc6000f82ef8003e0bb6000f83568003e08ca000f868a8003e0036000f81978003e0bf2000f82d48003e1bca000f87938003e099a000f84b68003e001e005d873080176157e005d810d801760826005d8011801761c7a005d802e802960ee600a5851e80296014a00988007c17e4001f04cd0007c202c001f05e30007c177c001f05db0007c3c9c001f0de50007c0cb4001f03050007c0c74001f08090007c1ab4001f08410007c006c001f03450007c325c001f00af0007c17bc001f00070007c000c001f0a090007c136c001f04dd0007c0624001d00af82fc802be1bca00af8196802be065e00af812f802be064600af8404802be0d5a00af8232802be1a2a00af8405802be0bc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e30007c177c001f05db0007c2024001f06ad0007c2104001f03230007c04d4001f01390007c3874001f000f002ec35fc00bb0ed9002ec386400bb009f002ec3b2400bb0c93002ec17bc00bb0a7702344003e0272000f81f58003e0262000f84048003e1c3a000f809a8003e1016000f80638003e1022000f80ab8003e02b6000f80ac8003e060a) (ReplayFast.packedGroup 0 0x7c0554001f01590007c202c001f))))
def a21 : List (Nat × Nat) := [(1,0xce066032418208003f81e40e2054027013008a041), (4,0x1c00c906082e816e09f03f8138082011), (7,0xce06603040f2071034814409c04c), (19,0x9603a01700a905301b00a203c01800b4022009), (28,0x1ac4bf017007f0324182080038814009c041), (36,0x5d008e03f41c20df06c03501a00c105e028010004101f00f0076030), (66,0xd625d00a083f41c20df06803241820bc05002000f204101f00f0076030), (77,0xeac6b12fc050418207f03c81c4092041), (78,0x7c83c01d00e106703301920c105c0138098030), (80,0xeac70332e05042000ff06f030410007d03c81c40d606602c010406002d), (81,0x8003fc1f40f807383781ac0be), (83,0xb004a01e00e0067033010007f030817809c04c02080f80780300148080032011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2b870f800ae0bee002b82f8800ae1c36002b8356800ae1082002b858d800ae1632002b8083800ae005600a583688029618d200a582f7802960ef200a5815680296061e00a5866980296064206fa804fc0274013f0099004fc1184013f081b004fc3c84013f02f9004fc387c013f080b004fc178c013f05df004fc176c013f05d7004fc2024013f06ad004fc2104013f032b004fc0884013f0463004fc3544013f009f0052c325c014b00a50057c3b2c015f03290057c3b54015f0f1f0670402960be200a5835680296108200a586a880296098e00a58195802961c3e00a582fa802960be600a582f1802960bbe00a582ed802960bae00a582838029616ee00a5867680296127200a586758029619c200a58408802961d8208ea804fc2024013f06ad004fc2104013f009d004fc3544013f081b004fc3c84013f0221004fc118c013f05f7004fc17d4013f05f1004fc202c013f05e3004fc177c013f05db004fc0b74013f0213004fc085c013f0e19004fc104c013f081f004fc250c013f09510765402760132009d8230802760be6009d8405802760bc6009d82ef802760bb6009d82eb8027607ba009d86c280276196e009d81bb802761af6009d80de8027616d6009d858283b0a0133081b004cc3c8401330809004cc0c4401330099004ec08841c2d009982fb802660a9e009982f9802660a8e00998342802660fe600998404802661016009982f1802660bbe009982ed802660bae0099870d8026611fe009984fb8026612020099867e802660b36009981a28026605d6009985158026619f60a2c802ec003c00bb0315002ec0c7400bb0abb002ec3b8400bb0809002ec0cb400bb032f002ec17e400bb0e43002ec13cc00bb0de5002ec393c00bb0d83002ec328c00bb0b23002ec3b7c00bb0591002ec2a2400bb0567002ec01740133009d004cc342c0133045f004cc2a0401330eb5004cc04ec01330ca501f5401760ace005d8197801760aba005d82fc801761c86005d818e801761bca005d8591801761012005d8356801761082005d855d801760bde005d8003801761d2a005d8405801760bc6005d800d8017608c2005d802e80266086e00998150802660132009f81458027e1dd2009f879480dda0133032f004cc157401330e6f038e401761d2a005d8721801760bf2005d8196801760036005d8261801761c96005d804c801761072005d80968263a001f03150007c0c74001f08090007c1ab4001f08410007c202c001f05e30007c006c001f00c70007c0564001f015b0007c0554001f08110007c003c00bb0467002ec3b8400bb0abb002ec027400bb05ef002ec118400bb0c97002ec230400bb0e61002ec0cb400bb032f002ec17e400bb05a9002ec287400bb025f002ec379400bb0e4f002ec398c00bb0007002ec328c00bb0b23002ec0a2c00bb0a89002ec0ddc00bb0321002ec30a400bb019d002ec3ba400bb0765002ec15f400bb02a1002ec046400bb06e7002ec3b9c00bb03c1002ec08f41335) (ReplayFast.packedGroup 4 0xb1b0052c2cbc014b04c50052c31fc014b0bc10052c3194014b095b0052c20ec014b0187065f400ae0132002b804f800ae11fe002b8032800ae192e002b8231800ae068a002b84fb800ae013a002b8230800ae1c3e002b82f8800ae1016002b82f1800ae0bbe002b82ed800ae0bae002b8404800ae0d5a002b8232800ae1a2a002b800d800ae098e002b801580296035600a5828380296127200a5840880296014a00af8672833a2014b05070052c06ac014b0e1f0052c17c4014b06d30052c33e4014b05f50052c17cc014b0ce10052c2c5c014b0ec10052c3804014b0107054a40196013e0065847f80196068a0065840d801961e4200658404801961016006582f1801960bbe006582ed801960bae0065870d801961afa0065810a8019616ba04128015c027c005708ff0015c0d140057009d0015c0264005704610015c206c00570f210015c0be4005708090015c202c005705e30015c177c005705db0015c175c00570e1b0015c11940057001b0015c11a40057002b0032c118c00cb0d9906be400ae1d76002b84fb800ae1c3e002b82fa800ae0be2002b82ed800ae0bae002b870d800ae063a002b807e800ae00560065876a80196014a0065858b8019618c6006586338019619e60065841d801961db60065809c801961c3a006585628019600ca00af86bf802be1db200af809e802be097e078a8052c0c8c014b05f50052c29c4014b0cf50052c388c014b010f0656400ae1d76002b84fb800ae0d0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5e30015c177c005705db0015c175c00570e1b0015c1ab4005708410015c006c005705f10015c17d4005700990015c11840057009d0015c027c005708ff0015c27dc005703450015c0194005704630015c325c0057002b0047c37fc011f04670047c3364011f0abb0047c2d7c011f008f0052c3384014b0b170052c318c014b04990052c3b44014b08390052c2b3c1075008f82c88023e0bea008f82f88023e011e00a5835680296108200a586ff802960bee00a5870d80296023200a58052802be17a600af83bc802be0b3a00af8184802be061a00af867f816ba014b01190052c0ba4014b05f50052c17c4014b008f0052c1ab4014b08410052c37fc014b09f70052c17cc014b05470052c386c014b) (ReplayFast.packedGroup 2 0x23e063a008f85918023e0b22008f81938023e00ba008f81888023e065e008f84058023e05ce008f824c8023e011e009981a2802661cc20099820980266127a0099818c8026613ea009982af83152011f04cb0047c178c011f05df0047c176c011f00fd0047c1a64011f00390408401961576006586bb839ba005708090015c202c0057))))
def a22 : List (Nat × Nat) := [(7,0x670330182071034814409c04c), (21,0x3880ce066030409c04c), (46,0x1c507c83381980c103881a409c04c), (50,0x1c507e83e419c0cc060827c13204e), (71,0xed66b10e285c02300fe07c83381980c104001fc0f00710308138098041018008003a019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2004 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2004 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2004 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2004 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2004 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2004 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2004 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2004 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2004 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2004 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2004 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2004 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2004 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2004 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2004 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2004 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2004 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2004 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2004 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2004 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2004 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2004 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2004 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2004 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2004 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2004 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2004 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2004 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2004 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2004 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2004 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2004 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2004 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2004 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2004 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2004 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2004 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2004 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2004 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2004 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2004 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2004 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2004 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2004 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2004 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2004 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2004 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2004 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2004 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2004 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2004 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2004 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2004 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2004 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2004 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2004 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2004 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2004 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2004 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2004 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2004 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2004 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2004 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2004 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2004 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2004 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2004 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2004 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2004 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2004 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2004 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2004 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2004 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2004 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2004 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2004 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2004 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2004 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2004 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2004 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2004 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2004 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2004 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2004 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2004 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2004 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2004 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2004 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2004 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2004 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2004 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2004 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2004 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2004 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2004 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2004 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2004 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2004 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2004 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2004 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2004 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2004 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2004 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2004 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2004 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2004 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2004 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2004 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2004 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2004 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2004 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2004 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2004 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2004 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2004 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2004 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2004 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2004 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2004 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2004 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2004 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2004 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2004 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2004 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2004 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2004 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2004 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2004 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2004 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2004 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2004 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2004 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2004 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2004 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2004 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2004 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2004 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2004 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2004 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2004 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2004 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2004 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2004 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2004 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2004 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2004 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2004 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2004 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2004 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2004 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2004 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2004 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2004 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2004 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2004 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2004 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2004 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2004 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2004 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2004 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2004 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 4, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2004 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10308) : outRef i%2≠0 → outRef i/2<2004 ∧ newAt (outRef i/2)=i := by
  by_cases he0_81 : i<5184
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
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
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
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
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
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
              · by_cases he23_24 : i<1536
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
          · by_cases he30_32 : i<2048
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · by_cases he33_34 : i<2176
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
          · by_cases he35_37 : i<2368
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
            · by_cases he37_38 : i<2432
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
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
        · by_cases he50_55 : i<3520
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
              · by_cases he68_69 : i<4416
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
                · have h := routePg69 ⟨i-4416,by omega⟩
                  rw [show 4416+(i-4416)=i by omega] at h
                  exact h
        · by_cases he70_75 : i<4800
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
              · by_cases he73_74 : i<4736
                · have h := routePg73 ⟨i-4672,by omega⟩
                  rw [show 4672+(i-4672)=i by omega] at h
                  exact h
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
          · by_cases he75_78 : i<4992
            · by_cases he75_76 : i<4864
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
  · by_cases he81_121 : i<7744
    · by_cases he81_101 : i<6464
      · by_cases he81_91 : i<5824
        · by_cases he81_86 : i<5504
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
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
        · by_cases he91_96 : i<6144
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
      · by_cases he101_111 : i<7104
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
        · by_cases he111_116 : i<7424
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
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
    · by_cases he121_141 : i<9024
      · by_cases he121_131 : i<8384
        · by_cases he121_126 : i<8064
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
        · by_cases he131_136 : i<8704
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
      · by_cases he141_151 : i<9664
        · by_cases he141_146 : i<9344
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
          · by_cases he146_148 : i<9472
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
        · by_cases he151_156 : i<9984
          · by_cases he151_153 : i<9792
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · by_cases he154_155 : i<9920
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
          · by_cases he156_159 : i<10176
            · by_cases he156_157 : i<10048
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
              · by_cases he157_158 : i<10112
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
            · by_cases he159_160 : i<10240
              · have h := routePg159 ⟨i-10176,by omega⟩
                rw [show 10176+(i-10176)=i by omega] at h
                exact h
              · by_cases he160_161 : i<10304
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10308 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10308 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10308 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10308 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10308 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10308 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10308 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10308 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10308 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10308 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10308 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10308 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10308 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10308 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10308 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10308 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10308 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10308 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10308 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10308 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10308 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10308 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10308 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10308 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10308 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10308 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10308 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10308 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10308 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10308 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10308 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 20, newAt (1984+i.val)<10308 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2004) : newAt i<10308 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
