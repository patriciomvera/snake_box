import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x50ace64587572650895f4a87aa1330392954afea1da8489b426d49d028311441f99360485522c47f2a11a808583a8043864ad83854ac43834abc3824aba9df0bf42fa43602f945001f844dc1f444d0fcd2e70d59348057430ecc4030f02ee079c9ef15f434f0d3056307002fe0bd41b4 else 0x6929a506925c46693d27649d528267a527b6791c63a8edb303a35af26bcdbb635f8d7d6918d886904bd32f919e0211483b6b60833675d9d620d9a3567429e5691d9680e32a060811987659d95f058ea2fa8a6a1fa852a05a7c69e4a740eda51b0f215450fb43ed94f73ee8fbb53f55f5) else (if page < 3 then 0x7f8dfe279b5e6c79adf187c59f157c518d3731dcc87329cfba9faa73a986a3fa8d6a2ea89a9f9a7ae9d7a9f2a7aa8faa34a8b6a25a82e9d65d117516ee57435d417556ef1c84a9e6a71a946a3da892a1aa82a9d558f563c58fdb9671aea3ca88ea09510143d6c09b0450fdb075151c89 else 0x964e262882a20988ae22a912234590821968cfa33d841a41b84261088c0610481da41f81ce072905e41681bdfec7faa3437d223447d15f448ce5f428cd9f418ad5fe97f921027f6dfda8639fde7f760f67f621878619f28816210383fe10b84060fa79e204781160438109fe67f85fe8)) else (if page < 6 then (if page < 5 then 0x936a4cd9cc24ce936672f90156ef5d857655d7976498ed7675d7e32157595c856fd6495931646593d648592e70d968564e591d64a9c9e5a38ad228197e6297999e2a39a8e27b867659a9a8a59c98ce59995b611295b2632821e62f821a62e7fe259696565657d71f5b7d69f597d61f57 else 0x928e3ef8fba89c8fd23f7a2563f68b3e2c88b1e2cb8b2a2c58b362cca36a2c68b2617f6ae9a936c89b1c6c6db1f6c79b196c85b206c6a8746c76117845a8c2824e092a2aa08fa29a0018001ffea1468507d8a8767d7e86ea1b597a660598065f9ed393fd931650993064fa4cf935e4cb) else (if page < 7 then 0xa0fa950a0fe951a61e840a54a989a56298ba03680ea03e811a04a980a4fa97fa63a7b8a4e27b7a4de9399e067849d127469d3e745a5c27029c16701a5f68ec9b0a6c9a3ba8eb9a2a6929a268d5a35261298428a1a3ce8f5a3c68f6a3ca8f493c64ee93be4f993c24f5a37e93ca32e909 else 0x2b30aca2b20aba2ae4ab02a94aa22958a5328bca2d28808de22c4675626e84b654dd207459d017391ce07331c9f7235c8571e5c6c7149c276f81bc96ef5baa6e5db786d099eb60917b85a8d56f555545f4e192c64a1115243b1010315cbe92850988213859a11303910c2020505be839))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x60d983560c182e60a98295b196c25b016bf5ae959f566d59a565d3d34f453c54f113b24ec13ae4eb13a24e4d31f4c753034bed2f14b592d5474d1d247451cf471d1b246ad1aa467d18c4624e103834df337c4def3794dc836ecda8339ccd5334ccd032b0c693184ae92ba0ae72b60acf else 0x5e8d36b5c352605a5cbc6497d5f22ef125657c098743ac97c5a890e455b956a55a015805590d905550d740e9030050097804f897225c0891220834a0cf4335071c1c206cc1ac055c113aaf2ab97005bf46fcdbf269c1a616869a186821a076819a04667999b614184e60e983960e1837) else (if page < 11 then 0x95d27838c1e5739df67138c1a5729c4670f9c31ec095c1ebe95a9ebd95a1ea08c0de9e8bfde9d8bf207781d2060812e0498119f497d19f2f7ca9f1c7c69f177afde9f79fde7d79e9e7179b9f2079d1e66712dc4a7371cd37341ccf4b152c37201c7e4541c657189973720dc663154a11 else 0x99028b298fe97b98fa8b0a5e25a6a1f65a8a5be96da5ae575a1ae86a95da869a5ba962a57a430a2be42f90ba934a2b2352a47a8798d4291aa46230ca19e30ea19a30da41e865a46e908a411e5c653594f922e66f9e5647e99aa3da98123c39ca63cf97f27288bb230f95e23049fa6308)) else (if page < 14 then (if page < 13 then 0x254495657813f44ce11ea6259705705db4f6b3cd0d2be1c6170fdbaf6d99a327319c7d71f00686735cf473e9899a05183b6ade7925c2672557a5d1c7446ab8aaaaaa9aaa2aa6aa96aa4aa8eaa2aa86aa0aa78041940e0319d70c13a34e8a03c0a88c500099b3e0a31aa43290ea59a98d else 0x28cecd9c5176913ee7854929d255b2cc152ad66d91469280692cc11602dc2e2522aaf8c299829e191f42bc1c0373c5fe78594f9a448403a74d60c206195fc82620d14d5546853be3bb5121a16531d78b4a21afc41457922fdce793025344aab1afd954643d7c22032a4580112560959) else (if page < 15 then 0x9f7a7e39f823648d828828d7df8b0aae43990ea8b490edf6885928f09bae4b694a5fd07e31f787d9e0997d99f6d949e52b9bb26f09bb9f91a01214084d21358541f0c7e9654796da5b796d287e87168b6992a0d7834e555992602b746d46d7b6809b6bd6ab658ed0b6a1190aa59422d2 else (if page < 16 then 0xfdc2a10a7440159ed67c5a2441d10797d95f6c4d6537d4e1143c52a097c8fe096212392f5eb57a0a52f9f167697e35fce8bde2de82ba4ae9a566968cb652d099a81582d20ada05a818a05e81a9a667df799dfa77ee1fb2963656383b2035989e5ab870dfc983a60f09dc640fa006943 else 0x44a09699a126f29dea3fd963a8cc63f206481896888379eac7ed216c8184f3087584089e08aa92aaa7217bfe58f7c0a02898aa0297c11e369e4201c9e3a9309e31ef877e2902863ced9498d4ce50cd77c59dd4d30e068bf7c361370b202c95a057965e343bb145db253e2829e42410ac))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x94a97dd8dc62e52815ee07155b536f9139c4ce51eb625d9ce6b41a334ce91ec6b45c16626170757893f6673db5045e1be76eada0d683a365243db489e8225c9f227b5a4a53d43089e917b711f07d2a62b7a850a08c8015b44210f843e5be15cdd74e4d243bf518c2a4423012e59bd12f else 0x4621cf443dc2d42a2641693095c427a5903a6094baac108623e1c5f5dfcf9089bccd68739b5a0ab5148451c2ca7cd92c070557c66ba6553033dc35936d9ab5e5481723d429c421eab4095dc2c667265da14c0886d0de6080e510c23ddcd5aadd7cd6d25b566ba9b9e26ae52889349a1) else (if page < 20 then 0x26e12353da17946f8909a4265732274d6368c2562c89ba4d847858b89c7d0fe26382af7ea41517eedd0e72ed85318105d231c88ef72d55a3569221b422575c01ed46a149d4691458945136123b5f2c2395c89b6449ac93a12d82a242d4bc25c0415f90894b56b9896104ae2d00df1cc2 else 0x714e96a05ca96960198077b798096010f6259f669f9b59b7b2f8dcdd8d8d2c78b59c4f2578509144de6971381749c7a9103a260d096c40aa102571c52c8f5e602915485697fb952969c511a17a6bea2b996bdc324244efd52dcf334fe51012cb526430523d44d3c208270129048b947c)) else (if page < 23 then (if page < 22 then 0x570a9688bd9e61817d8b603bc0f65a6433f4ea0ef49381b51a04d19250f04fa6bfa24c9d627eb7fb5cb85ff46a74770afa6d1ce31343cdf640b5e0440b9d319ee5c367ec26987455225735c54e22e64dc54d278f3cd41f17da8d7f880dfa159766cc12929123b5a854a1fc9eb9b5d118 else 0x7ba9da78491fd68091eed825dda22201da9749d3653c7a3197e65f75814a91584417c35f497d052cc51b15614cd51ac521798a62809790ed3639be33f0e0b33f28fd21414ea169c561335e90008539b26955e61e59a97bd8c8e24b73126ed3e064b405a9c293a04c08a45d32882c66b4) else (if page < 24 then 0x72bde8e9321bfc21500928598fa350c5683396436f803929678e5d5d549523d7ea08193ff8fe55d242250f320c93f7cfec3f2df8574ecff08804fd5272a1d49d6620587e9d4262b18b43d359016525d56778d464776dcab8299de20195fd584ba23b2ba93e04ed1da6752deec7f51da0 else 0x3fade1c526dc56805a04e168008d0121d3c4d693f847c44d9308d1fd47e57c53bf9d4974f40df982946f594960b1520f6514e95ff70f5dc578641c66be14b449ba7f57631e1d4920e5792ad67e7cd1f642f866299561ae48350ef3910e2e362f18bb4dfa24a85292376fe1cf83f1e375))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x3ee1f470f22295554c64374b926a7c85f32a48d8f664099344e29f535a7608109bd6055214a0e78d61d7571e81b7ce5719a2d563a608dcc170edc3c096a7d254762f56fb225d6de5cb216b85368cc5d689909cf66339f1d55455027c79fb9837555209b22225ec5d4daab5be9857295d else 0x99fa8e97339ccda56e4f4a3aa9149b024eda3f695a309dcf5986d570aaea9533da52ea4ba67e1884212a257c0668360ff57894beb5754ff309867383f4d53d54f178270c52e54a517ba7015cb300045dd13ac2984e0e98687c63ed4d2910d899c5729dfdc3a6c61229534547178814b6) else (if page < 28 then 0x209e9384a5d542739d897134c253f9e822599949c422d52c7662141303d35b8a69dfd771de2477b5dba9e62992a631d8d78861f674b1e0c7909d2f8e6d9047655e1e69f268c175e4c270ac605a31e4a18a460c8888e2da8e580359c2de57a4066c69b1614f7949e1293ce8dd8d3e597 else 0x641590664018f863f59077e4275d640d0ef5f95aa2583d0ba77ce62c7bca6cd57ed53f90d62a15dad53062a1522546951b541e5fb9e1d5335048b29a0168454cf1c6faa7518118c2a9c49f1cc9482123459da2c214980f775303cd99dcff47a31eab7badd8a8611a68864c0ce4d66200)) else (if page < 31 then (if page < 30 then 0x701db7a103943472622b16aa03f65ea854d4c8569470197796829428527e7ff5abc54c17d04e75c600ee43797b97315d3f28116809cb95f3829523a54bcc5c4655ab41a9513865218fb7b3a1807025b7789f952b2508fa088f5ada05c66463c01c516bad4ae72e5bf67f128643159a74 else 0x49123ca8eba1fe8855c480fe5d74452d2dd885d67a3fa525b0aba2276291aa169557fa6ab8d0c8cccc173064adb06664fa6971e9527517d45a5642c75814212b756170af569b271e13aa2066447b759707b260227bc56455fbe13e49a16dc6bfe06585ccfb55db8dd473597f18095be8) else (if page < 32 then 0x63bc9605d747b27621e054a142b30008b0f3d9807e52b0ef95a81b38392e2247a24a37706501213f143258de89b7b658958cca1529142456877621d773a127357e64d63dde3071618e7645d9475c2a6ae6381bf586e41fd3f158e33b1c31b916152e43b972d5d5149a635e42b51c1481 else (if page < 33 then 0x48bdef47cd61d587f500c48a92305a1d29b4ad450e998d651403500f4006317272cfd9884900e755df013eb90137a2dd4e521a1cd0c5c0627f1d63988d1c1288361f875e417016058ae5dd972c54c54cf813ddc05dd521b5ec8fe6521096e18c93ab35749af8f22688700082231f5733 else 0xaaf4fa97e70fab141060b0ad20383ea84f4182a2d17f4d2573e9cfa636c8e515d64fa887f2121))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8271965540228f7e38c373f243ef3f0167b88cd00a6ad98f37601fd35e10ff955455643f350c68b64fcb5aec0680b3df49458126b0408fca890d9183facf7e3d8a24c63812a478b54be52314548bad399404100d3f09a0f76201375d1176d0190ede184d00b6ba86c95538fc40cad00c else 0x7d29f8b541cc8f1eb4283ac8ab22ac88fda5e547bd3f509c90931f7c1eec1033e0c55b58f40583c30b8b7e55927209cf0a901881c59526ef3c2cf537af103340ad2b36899ddf213e2326d4db3f76feb228936b22ac896d679fa5323d2a026000155c3b49d7752c4f525255dd15534fa3) else (if page < 3 then 0xac8ab22a3498f0ac8842e64cd5097f6d03801f8fc5038dfb453809ec27b6b223fe1807ac88fcc822207530e1fd0ac8960c5279925891192a8a314b4ac8ab225a4a7a7ac8a19a7455f972892b2205a833444f9d614395bbc76b6b227de2b22ac8ab22433c1dcac8a313ac890c03f1e387 else 0x19ab227fa2b227d96b22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22854ab22ac8ab22ac8a2a6ac8ab2246aeb22264eb224ad442d8d1c0c0ac8ab22ac8ab226be2b2225b4fe7ac8ab22192de47769ab22ac88d2a6bb1932ac881567935813ac89249ac884253f951238e3ab22)) else (if page < 6 then (if page < 5 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22a34eb22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab226b9eb225a22b22ac8ab22ac8ab22ac8ab22ac8ab22784eb22ac8a80653bab22ac8ab2280ceb22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22617ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 7 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab225966b22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 11 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22)) else (if page < 14 then (if page < 13 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 15 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else (if page < 16 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 20 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22)) else (if page < 23 then (if page < 22 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 24 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 28 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22)) else (if page < 31 then (if page < 30 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22) else (if page < 32 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else (if page < 33 then 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22 else 0xac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22ac8ab22))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xfe04101f80be080fc05e01ffe04101f80dff810407e03b8203f01d80be080fc0760379d84be7612d9d02e807c03c01d80c805401a9d02e80f403e01e00ec06402abb03d80ec05737097cdc25b3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d6e07701b805edc0ee037013c101880a4023c4082031016c101880b40530406202f014e202f01680a65e12d9784a6f015809c01f2d094eb01780ac017ac07602f015f602f015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca423ba4062029004e90148094013a4062029012e20290128027380dc05e027dc05e027003e701b80a404f780a404e007dc05e029013c08184082021c204101080670810404201d8202100f8076100f805c01f0807c03a01bb603b00e806fb00f8074037900b8054013b807c02e007ae01f00c805e780bc03e00f9e02f007802ef00f803c0177807c02200f9e011007801f481240520099202900c8026480a4012007,0xbc00b920b640b360b080ada0aac0a960a800a1c09b809890973095d08f908950831080207d307a507770749071b06ee06d806c20695067f0651062305f605c8059b056d0540051304fd04cf04a104730446041803eb03bd039003630334030602d802aa027d0250022201f501c9019c016e0140011200e500b8008a005c002e0000) else (0x7d036819409bf40e206d026f1036819409bf40e206d032fd03681ac09be40d2049014f10348124053e40e2069014f903881a4093e40d2065014f10348194093e40e2069033d84283840be05d028ff02f813c03ffc0be05b027ff030817c09ffc0c205f02dfd02e813403b840ba04d00efd030817409b840ba05b00ee102e816c09be40b204900cf90308164033e40c2059024f10308144023840a204f008f1030814409f4409e049008f1028813c093840a204f024d10278134023840a204f026d102781340934d08efd036817409bb40ba04d022cf026812c01749094e7027811c00f9c09e049023e2815409a045c502a812408b34092045002d042774109bd0425f41096d042534108fd0423b4108cd0010004101f00f007003001050018008002080f807803801850018008002080f80780380106082040820318102080c40430204101c808704082039018c0810407a0218102080fc0438204101f80c7f80fc076037,0xb230af50ac70a990a6b0a3d0a0f09e109b309850957092908fb08e508b70889085b082d07ff07d107a307750747071906eb06bd068f06610633060505d705a9057b054d051f04f104db04ad047f0451043b040d03df03b003810353033d0327031102fb02e502cf02b902a3023f01db01770148011900ea00bb008c005d002e0000)) else (if page < 3 then (0x648264122089a904c8244113920910448216a4122089042cc8244112085a904c822410f92091044821ea4122089043cc82441120878103e81c40830207d03c81c6040fe079038c081fc0fa0718103f81f40f37f0bedfc2c37f0a7dfc2837f09ddfc26f7f097dfc23f7f08edfc2337d0bcdf42e37d0a0df42777d09bdf425f7d094df4233fc0f605b01dff03d81ac077fc0f606b02dfd03d816c077f40f606b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b8de42c3790a4de428379097de425b79094de4233fc0ee06701bf903b819c06ffc0f207701bff03c81dc0affc0f2077033dc428371097dc4253fc0de04f017ef033813c05ffc0de067027ff03781ac09fc40de04f017ff03881bc09fc40de06b017c081f40e206d,0x8d708a80879084a081b07ec07bd078e075f0730070106d206a306740645062f0619060305ed05d705c105ab0595057f05690553053d0527051104fb04e504cf04b9048b045d042f040103d303a5037703490333031d030702f102db02c502af0299026b023d020f01e101b3019d018701710143011500e700b9008b005d002f0000) else (0xb705782a414fc20c1050824784142099048e08284132091e10508274123820a104e82470414209f04eef82fc13e097df05f827c137be09f04d823f7c13e09b04bdf827c136097dd04e825411bba0bd04e826f7413a09b046de827413608ddd04e826c12b3a09b04a82376c17609b045ed82ec13e09bdb04f826c1177609f04d822f6c13e09d04ddd827c13a09b9f04e826c117b209904a82266412e095044df82dc13e097d705b825c10fae0b704f825f5c13e097043db827c12e087d705b826412f6e09904b821f5c13e09904bcf826412e087f106882c4123a20b10488226c4142091044e882c412208dd1048823411362091046822744162091047e8824411e089b1048823c113a209104782364411e08d044e7827c12208faf04f824411f3e091047821f3c12208f045e8833412208db1056824411b9a0ad04e82373415a091046d6827412208dad048823410b5a09d046822f3412208d045d6824411a08b9d0488234117620a9048822684132091044e482a4122089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x3fc17e0bb04fdf82ec15e09fff05f82ec16f820bf057827f0417e0bb04fe082fc1760b7fa05f02f01760b2055026be81780bb05902a813403afb05d826c077f60bb05580eeec15609b01ddf82ec15603bfb05f82ec157f60bd05d80eef417609b01dfb02f81700b7059029812dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b82dc12e037f705b829c06f6e0a704b80dfdc17e0b701bdf82dc12e037bf05b829c06fee0bf05b82cefc16e0b3053fb82e416e037b905b825c06f720b705380dfdc17e0b905bdf82e416e0a7f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b10578247c41820b1057d882bc152091af055829c11f7e0af055829fbc17e0b1057df82c415e0a7bf05882bc157620af055829fb41620ad052f682b415608ded05682ac14bd60bb05682aeec15a0ab045f582bc15a0abaf05682ac117760af05682afa41520a5044f482c41520a7b905882a414f620a905382979c16e0a7043f382bc14e087b7057829c10fce0a9053821edc1520a7043d782a414e087,0xcaa0c7b0c4c0c1d0bee0bbf0b900b3a0ae40ab50a860a570a2809f909ca099b094508ef08990843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7e83741b609df906c8324133c20d90648267e41c20d9064f083641aa099f906c835c133f20d906b8327841b20d704cf883841a2091f10688324123c20d10648247c41a20cd048f0834419a091d10668324123e20d10678247841a20cf048f883841a20cfd10678324123a20cf0668247b81bc0d0067832818c08eee06f034019e0ca063013bb81a00cf065031811c04eef06f833c09fde0cf063813f7c19e0c7027f7833c19604fdf067832c09f9e0cb063813fbc1a20cf027ef834419e04fd1067831c09fbe0d1067831f4419e0cb027f6833418a08ddd066831411bda0dd0688337ac19e0cb045ed833c19608beb06d833c1979e0cd065822f6c19e0cd065f4832418a089d90648314113920c70628227a41920c7062ec832418e0c5d7067831c10fce0d7067831f3c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b9a0c90628216000c105f02f01700b00504041820a1020c041820bf020e082fc142041c105f82f4083fe0bf057827ffc17e0b704fdf82dc15e09f,0xc5f0c300c010bd20ba30b740b450b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e2088c083607e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb02bc028d025e022f020001d101a2014b011b00eb00bc008d005e002f0000)) else (if page < 7 then (0x8083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f18083fc1fa0e18083fc1fa0f1ff07b83bc17ffe0fb07782fe020ff07782fe020ff07b82fe020ff07d82fe020fd07a83b7f41f60ed06efe83ec1ea0ed8083f41f60f5ff07d836c177fe0fb075836ff41f60db05dfe83ec1d60dbff07e83ec1b70107c83a41730107c83dc173ee0e706b82dffc1ee0d705bff83dc1ce0b7f907b835c16ffe0f907b839e020f107482c6020f107782c7c41de0e9058c041e20ef076ff83bc1ce0cff1077833c15ffe0f107782bffc1e20ef067f883bc1ce0cffd076839415bfa0f107682b7c41da0e5056fe83b41d60cdf107683ac19bf20e906482a7a41ce0c9054f883a41ce0c98083841b20d18083841ba0d1e106e83641a301070837c1a3c20df06c8347841be0dd068ff837c19e09fdf06b833c13fbe0db067827ffc1c20df04ff0837c19e09fe106f835c13fc20df06b833e020fd0708377f41c20dd066fe83841ba0d5,0xbd80ba80b780b480b180ae80ab80a880a580a2809f809c9099a096a093a090a08da08ab087c084c081d07ee07bf079007610731070106d206a306740645061605e605b605870557052804f904ca049b046c043d040e03df03b003810352032302f402c4029402650235020601d701a80179014a011b00ec00bd008e005e002f0000) else (0xfe06402600fc04800c7c03201300780240063801900980300120031c00c004c0180080018ce060026009c04000c7802e813007001d0063c016c09803800d8031980b604c013006c018f804f02600f001e00c70027813006000f0063c01380980380070031c009c04c0180038018ae04e026005c01c00c660320098048009e702a009c028009e6032012004c02400433c18a0c10278114083c506271408901040fe81f7ec0f7ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051c9024df80fef407b72039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083c41c20c1,0x8b8086f082607dd0794074b070206b90670062705de0595054c050304c7048b044203f903e303cd03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252023d0228021301fe01e901d401bf01aa01950180016b01560141012c0117010200ed00d800c300ae00990084006f005a004500300000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c019c0c00380138081c00ce060018009c040f006603000e004c02067033018004e0260103e01900c003c0120081e00c806001c0090040f007002e80e006001d7f033817407e02700ebe019c0ba03c0138075c00ce05d018009c03ae006602e80c004c01d78038016c07003000dbf819c0b603f013806d9c0b6039813806df80cc05b01f0098036fe06702b80fc04e0177c033815c07802700bb801980ae030013005d9c0cc057013809802efe06002b80fc0400177c030015c07802000bbc01800ae038010005d9c0c0057013808002ee005d02b80c003a0176702d815c04e01b00bbf819c0ac03f0138059f00ce05601e009c02cce06002b009c0400166702e815804e01d00b33816c0ac02700d8059c00ae056018005c02cce05702b009c02e0167f033815007e02700a3f019c0a803e0138051f00ce05401e009c028e006702a00c004e01467033015004e02600a3381800a80270100051c00ba0540180074028ce05d02a009c03a0146702d815004e01b00a3c015c0a803800b80519c0ae054013805c028fe06702780fc04e00f6702780e604e00f7c030013c078020007bc018009e038010003d9c0c004f013808001ece05d027809c03a00f6002b813c040017007b3815809e02700b003d9c0a804f013805001ef806602700f004c00e7f030013807e0200073e018009c03c0100039c00c004e018008001cce057027009c02e00e7c027813807800f00730013c09c0200078039fc0f004c01f80e0018fc07802600f807000c7c03c01300780380063e019c09803c0138031e00cc04c01c0098018,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xfa04101ec101e80b6080f4077e4072029f204101cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015ea039e404bd4067c80cfb01b80cf2809400b6809400b94052025a404a005b4052025ac0473808ea805400b5403a015e805400b54032015e806402bb009dc027b007802eb006802fc01a00b9c01e007b803c00f3802400fe009003c50128016a009002f6a3abf40396ff03f01c007e03e0183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307f03e019c07e03c013be01c00ce03c018009df00e006601e00c004cf007003300e00600267f033819807e0270133f019c0cc03e0138099f00ce06601e009c04ce006703300c004e0267803301900700260123801980c80300130091fc0f006001f80e0040f807803000f00700207f033818007e0270103f019c0c003e0138081f00ce06001e009c040ce06001cc09c040,0xa900a6f0a4e0a2d0a0c09eb09ca09a90988096809480927091308ff08ec08d808c508b1089e087e085d083d081c07fc07dc07c907b607950774075507340715070306f106d206b20694067406550635061705f605d705bf05a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000)) else (if page < 11 then (0xbd052fa82e6e412b720a5bd05cfa82cecc12b660a5bd059dc82ceec16e0b3e505282179415a0a5ad0528217941520a5a90528216b41520a5d504a82175413a0959d04a8217541320959904a821674132095cb04d822eac13608bcb047822f2c11a08bab046822e6c11a08bc704b821e9c12e087a7047821e5c11e087c7044821e9c11208797044821f1414a085c504a82171411a085a504682165411a085a50448216541120858b043c582161c10bf40ea065f2075032fd03c81d7d81cfb81cfa81cfd81ac057b40d602bf606d035ef03681afb819c04fdc0d2067de069033ed0328117981af5819fd816c037640ae017,0x784076f075a07450730071b070606f106dc06c706b20690066e064c062a060805e605c405a20580055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c02fa02d802b6029402720250023b0226021101f001cf01ae019a0186017201510130010f00ee00cd00ac008b006a0056004200210000) else (0x1f60eb055fd83ac197de0eb055fd83bc1d7da0eb055f683ac197de0ed075f3831c14fee0e7063f7839c14fee0ef073fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5052f4839418bd60e7eb072f38397ec1b609bfb06d832f7c1b609bdd06d826fec1ba0dbdd06d832fdc1ae097f706f835f7c1ae0c7d906b825fdc1b20d7df06c835f5418a095f506a8317741aa095dd06a8317641aa095f506c8357641aa0c5db06bed83575c1abc80d4066032018a084e4066032018a0840227203501980c50420113f417a09dc105e82b7f417a0bbbd05d8276f41760adf905c8267e41720a9b90548267e41720b7b905b8266e416e0a9c105c82dfd01780b80590290129ea095f5052d28257d417b7a095,0x88d086b08490827080507e307c1079f077d075b0739071706f506d306b1068f066d064b0629061405ff05ea05c805a6058405620540051e04fc04da04b80496047404520430040e03ec03ca03a803860364034f033a032502dc0293024a0228020601e401c201a0017e015c013a011800f600d400b200690054003f002a00150000))) else (if page < 14 then (if page < 13 then (0x9681d007803801900900296103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eb811bb41c0060db46af06b03500ac054d60687067013ad415fc13801cb5057f04c0063961c5c1cc066e587030720193811b641b405adb06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1c506701038a0ce06071409c040e2830009dc405d710075c405b71006ddac1fc07eed60fc03e73e38beb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004fe07e03c01c20de06e03401800a0ea067033019608a8003e41ec0e506282e27407a01f00f007602a00d7141ca0cde2839419340060020008203e01800838a0cd064dc0100071034013c092030017c780bc03e010007c034016b002000c205e02e0140041bc0be050027c134096f50728357f41ea0d5fd07a8397f41f20f5,0xbd00b790b220af00abe0a8c0a5a0a2809f609c409780946091408e208b0087e084c081a07e807b607840752071306e106a2067d065a0637061405f105db05c505af05990574054f0537051f050704ef04d704bf04a7048f0477045f0447042f03f00380034402fa02a30280025d020601e3017f012800d100880066004400220000) else (0x554017807c01e004a001fc0c204101e00e006002f010710167c505d80ef0008203e01e00e006002f015009804000eff077039c1bc0d705f02ebab1c0c2e0080038819009e04d01800a7201500980448218109c00cc06402e80c003a9d02e80f403e01d80a8035980c805d02600740188003c41dc0e506282c25c03e01b80c005e02a014803bab1c0c1c807903501a4053c50328136740ba01f00ec07202a00d71008203fe806ed03501980c9c40b881d00780290120053811ac7901980c80628257880c5022ff83d81dc0e706f036817c0ba9701b807c03701800bc054029e283e01980c804c01e0031c507e03801980c803e01838a0fc07c033019007c03c7203501980c50548244113dc0be05782a814c08ee006f030017c09f04e026813009601071026c05f02b810404d55001400600268033014009c04882381140880426e02f014009d04d0232aa0214014006fe07d03c813c09a03b01be482c01400910470232f01600ad05502901197004001c40dc04f02680c005b40060020008203e01d80e0061e00e806002e015c0ac0548298148030fd06a82f01700b20520267ab1c0c0e206f03200bf8019806a03301900c004cb802000e206e03401340617c04001f40e806c02e00f25807103280f006002d01575638181c40de064027cb80dc03e01800bc0477c04001f40f407103280f38813608f015c070026010007c0357e04001fc0fa06e02f00ec03fe80d803e01d80c005a02a012006a5807103280ec05e02ddd86afeac70307201fc0de064027f3831c1700b00548293f01c00dd06d0350139cc0ce064031c10dd40da066032c115fc0f807b83981adc80b405602a008802400a0030012f207401e00e006402400a5f40e803c01c00c8048014,0x13f313b41343132d130a1280122a11aa1161111810c11078102e0fca0f710f4e0ef70ed40e950e3e0e260dea0dc70d640d000ca90c520bfb0ba50b5c0adf0a950a6309f309aa0978092308da0891082d07c9074c06f606aa065405fd05a6054f050304b9046203f1038d031e02d402bc0263021a01d101950159011d00ae00570000)) else (if page < 15 then (0xfd07d03d01d80dc05e4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d606a0263e01b20d606a0320131f00e006c83581a80c8e006c83581a80c804c5c028013209604a02225006801800a404c008e006e83681a80cc04e7e03741b40d40660273f01c00dd06d0350199f80e006e835019809cd0058024411c08c0447702c015e0aa053023a000f107703b01d00d0f107703b01d00d00587f03801be0da06b027a000e106e03601a00a0e806c03401920c60446c02e013209604a0223401600a00488238111a00a00488238118088d0058028012208e04658028012208e0460223401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107603a01a00b08003c41dc0ec06802c2000f107703a01a00b0d805c02801320940444001fe0fa077037817dbc0be050027c12c08ebe050027c1340960476f028013e09a04b023b7817c0a004f826811d8c0a604b0238110087b805802a414c0a40447402e01600a90530293e01e00e90720320151f00f007483981900a8f807483981c80c80547803801a20ce0660323801a20ce0660320121f80f007683a81c80ccfc07683a81c80cc0567602f01600ad0520233b01780ad0550290119d80bc05802b41540a4f007683a81c80cc0567502e81580ab04576b08003e81ec0ee06f01fb2f18d42800c004000f8078038018714192085aa801f008803c009ac41aa06102f813fa01c0ef008003c81d00e206701bc001f40e806b01d80c005a024e806c03401920c60624b009a03c01800b4054024e282dc06fb00b8050026412c094,0x121c11d31189113f10f610ad1064101b0fd20f880f3f0ef60ead0e640e1b0dd20d880d3f0cf60cac0c630c1a0bd10b880b3f0af60aad0a640a1a09d00986093c08f308a90860081707ce0785073c06f306aa0661061805cf0586053d04f404ab0462041903d00387034b02f2027f025c021d01de01c6016f010c00c3006c00490000) else (if page < 16 then (0x9600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc01e40ec07403401600717804001e40e806802c00e2f008003c81d80e806801c5300d805c028013408800ca601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c03400eb802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400e8c016007002000c80500111802c00e004001900b005230038010006402c0140046783241600a004c824411dc20dc06b83401920a004fe282f014009d04d02174018a0a0048823810b0007d83841b60d80504001fa0fa07a03b01770007c83d81e80c905c7082e013209604a0223a01b00cd0648318111e80dc06c0354188094dc05e028013a09a04a6e028013a09a04a0233f817e0ba05b02b813dfc0c005f82e816c0aef007783a81cc0ce0577b03781b00d7063025a000e106f03701a00a08c016004001900b0022020fc07c03c01c00c0dc05e028013a0940465e028013a09a04a0232020fe07c03c01c00c08083f81f80f80700302020fe07e03c01c00c08083f81f80f80780303f81e00ef075039815d0007e83d01d80dc05e62029012808c0440217a01700a90530290111d00b805802a414c088e805c02c01520a40447b03b81d00e7063029bd01d80e80728310149d80dc068033418808cca055026811c08c045fd03b81d80eb06502abc01800b105702b0151e00c005882b8158090e8068032418c0c40446e034019a0ca0620233b01b80d00668328119f20f607a03a01b00b8fa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0de,0x1370131912c2126b121411bd1166110f10b81061100a0fb30f5c0f050eae0e570e000da90d520cfb0ca50c4f0c060bbd0b730b290adf0a960a4d0a0409bb0972092908e00897084e080407ba0770072706de0694064a060005b6056d052304da0491044803ff03b6036d032402db02920249020001b7016e012500dc0093004a0000) else (0x12f03b01b80d0067023009ac207402e01600aa04400a4001e20ee074034015be20ee07603a01c20b0fd07c83d81e20e805c6a83141780a004e826bd81e20e7067832414dfa0f107703a01c20cdfe07e03e01c0081020dd82c015a0a4048822f401600a004d82441177804001e40e606801c7283341780ad05502336018a0b8050026410bce0c905b82a4148088ee05f02bc1540a90475d828013a094048822e800bb0400104076020e106482e0132096048cb007602f01680a40190007e83e81d80b9d505b026006c018e505b026006c018fe07b83981ac0b6b605702a014e086e605b02b81500a7e605b02a014e086ba05702b015608aea05d02b81580abea05702b015608ae605b02b814e086e405602a014a084fe07e03ec1d40bada05d027013608afe07e03ec1b40bafe07e03ec1d40dafe07d83a81b40bad605b026012e086d404e026012a084fc07c03d41c80d4df04c025c11f0007f03d01b80bc04101f00f00700300106002000e206e028012408203e01e00a6e00cf04001c40d805f02780c2e0071034018409e041017df010007d03d015408a03cbc02000f207402f815c0717004001c40d806802780c25c06e01f00c005e026005c001fa0f107703a019e0cdcf064829812c08e044021ffc19e0be04f826812c08ea401a00b005002481100114803401600a00490230022f008003c81d80e805801c5f010007d03d01d00d803cbe02000fa07a03a01700791c02e00f003a01a00a00325c06e01f00c005e02600758010006102f01700b0050b002000c205e02e01600412803400e005202601200225006801c00c00520260124b00d803c01800b4054024,0x12e91292123b11f111a8115f111610cd1084103b0ff20fa90f5f0f160ecd0e840e3b0df20da80d5f0d150cd80c9c0c600c240be80bac0b700b340af80abc0a800a440a0809cc09900954091808dc08a00864083507ab072e06ca0673061c05c5056e051704c0046a041403bd0366030f02b80261020a01b3015c010500ae00570000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0xfd07083781b00d00505f810007f039817807db00b704f8274133c20db05d828013a094e2050410007f03700c005e017d5c1c5042eae0e2819758835c0b4054e800e003501980c8060c6c0b605700d805d74c15802cba60a801463706001032f8320091a2419c04ed120cc0265f805600b2fc02a0051ab819c04edb60e003065c06001032e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028e2c0e407001900c1b641c00da030016b43833819804e0266b0067033009c04cf8070036c1b2098c0040016008203c01b807c032014e046af02d01580a9fa0fa07c03d01e20e006e0300177fa0f107083781b80a0048ff03f41f40f807a03801b80c005e4001fa0f4070836c177fc0f807b83981b3ac019c0ae02700bb8a13a03d00f807803b01b806aec13e09d04882178a0cd042cb009a03c01780b4054029ee06f034019e0ca04b821f2c15c0ac055e282e014009904b02165007103380dc0600290127141820b705902bc14c0969401a009203801800a400b2e02780f806002f015009a5006803280e00600290134a00e206501c00c0052026f807001e00d40660320182f808003e81b00b604d01ddf010007d03c81b00d603bb802000e204f02680bc05b1c02e00f003e01d00a0032800c004001040760370184a006e03001680a404c00894012407003001480980491c01e008003a01a0088016f008003c81d80e804901c5e40ec06e034019c08c026,0x10bc107310290fed0fa40f400f1b0ef60ec40e780e390e140def0dca0da50d800d5b0d360d110cec0cc70ca20c7d0c580c330c0e0bcf0b900b510b120ad30a940a5809e809a9093908e30873082907ed07ae074a070e06eb0694063e060f05c6056f051804c1046a041303bc0366030f02b80261020a01b3015c010500ae00570000) else (0x4b007803001680a8012005dc05e0274134094048cb80e206b01f00ec06002f0136b103501980c928038819c0820370148092000fe07e03c41d00d006703301600ae0566b103e81b40cc04dfa07103280f007003201800a404c0148003881b80d806801b80bc052024c705702a014fac40fe05f02a007fe81e80e806c02e00f00700320120053ab9ac758808f58804fab1c0c0fa071036819af808003e81b00aa04d01e7100fe07d0107883ac1760ad05202472f071018009c0200073f01c00da06a02f014009d04d0250123c08d0e0ce03f817c0a97e8ba212805602a006e03001300231a02b8150037013e362e882b8150037013d540138034014009d805b8280132091043e3405702b007602bd620e00305f810007f033815c09e03ed5e0e003f817c0a804fcd05e02c015a0aa0527203201680ac054026012008a01200275638181fc0e206f0327d03781b80db06502ec13fac0cba1c50260122f808003e81cc0d803cb802000fa0710370134060011aa80139400e00600290118023a01bb4047cf8ddb1801c008003201300476a35781a80cc064cc06401a80cc0640260123c41ca0bb05782b7880e406a03301900c5eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0153880e406a032018a084bb050027412808c045cb809e03e01d80c005e02d013702357804f811abc0e7da8e077e04001fc0e604f01f6b102d01580a9ac40fe06102f8153811abc0fe05f02a013f811abc0f206102d01663c06102d80f807602000f805bfc1c20dc06c0340141fe0f1070836013e0918f017807c03b010007c03a016,0x1277122011d71173114110ea105f10200fa40f340f050ec60e4a0e320e1a0e020db60d5f0d2f0ce60c9a0c1d0bd10b5e0b1f0ad30a940a4b0a0c09e70990094408fb087f083307dd079e075406f006d8068e06690651060705c80572053604ec0452040603bc0373030f02ea02c502ad0263023101f201a6015a00f600ad00640000)) else (if page < 20 then (0x26c0b602080ec06e02600b5c0100071033814005e029b001fc0fa06102781340417c03f81f40e807103580f3f81c007e03501980c80609401a006e03001780a40492802480dc06002f0148092fc07f03e81b80bc04101df1426c07602080ec06e016bc02000fe07903a016006f0007e83701980c80628256f008003e81e40b005701bf883341760ad0520247e41ae0cf06482dc13f7e8b4e0f005401c00517803e81e40ec058020fb83c41d20d606482da5007903280c00520268c016008201d00c805a5003701780b4052008f906482a414c0a40444b006002d015007400bf20e50548298111cfc1fc0fc03f01f39f83f81e007e03874107803000e0040ba409e048007802174813009000c0042e9027813801e00e76a03501980c8013e7e0fc07801f00e1c00b6042818006dc00d505b018006dfa0d504e8268123c0c0470006082ec12203bd6255408f03500bc05401f008003e01d00700130010007f03b01b80bc04101f00f0070030c004001b808203e01e00e006002f015003b0010007103701b00a004101f00f00700308003881b80d805001f00c005e0260077403400f007003201800a404c02400a7a01f00f007603001780a804c01a0075e02500b704001e40ca03701800a6fc08003f81f40d605e02780fa2007103080c00400110070022fc08003f81d80dc06b01f00ef5883500fe07b03c81dc0c8054b802000e206e02801240820298e01840b603b01000740291e02f00ec04001f00b003a5007902480c00520240044b00e206b01d80c005a024bc02000fa07902b80dc033b60be05e02ec1640aa01d4b00d804501e00c005a005ba05702b015609bb801c40dc06c034013c092030d6206102f815009f410348194078038019005230038010006402c011002f101f20919600ec06002d0120074017ac41e0070,0x14d2147b142413cd1376132012c91272121b11c4116d111610bf1076102d0fe10f970f4e0f040eba0e700e270ddd0da10d620d230ce40ca50c660c270be80ba90b6d0b310af50add0aa00a06097c08f2086807eb076f06f30682061e05ba055604f0048c043503de0387033002d90283022c01f0018c014d00f6009f007c00250000) else (0x6b032e87140cbab838a0e5d6065d0e280172f87141cbaa0b6057010407fbe0b6057010407fac0cba1c5042e362fc82d815c04101fdd02d815c04101feb10b002000f206102a013c092020bc02000fa0790340160071e20ec074034019e0b0057f883b81ca0d006282c358197438a055d6207902d0164033dac2000fa07602ec0f2075f80700364190098cb80ba05702b0057f20d705c028013e09904a4f824411e065b704001e40ca03c01b80c806002900a6801f00dc06002f01500a404800e9700f807603001780b404c00eb7050027c132088042eb00e282140cbab838a0058003f81f20f407403981c00d6064031416dac0cba1c506aeb102f815009e01fbb05802b41540a40467142000f907803541700a8aa804f017803c0092c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03bb802000e206e03281140616004001840bc05502280831a02d815c04101fe3405b02b8150027d906b82f814009f0477f02e815c09e02080ffa01cc0b805b02c015c0a90526a82d813004101ceaf07f01c40de064017f703ac1820be05782b411dabc1fc071037819009f0007083781b00c90608246000f907a03c01b00c806282e0151d58e060e607201980c980080034010407c03c01800a404c024c003f81c40ce05e028010407c03001076a35785c010007d038813c0920308003e81d00c205e02d8140076020b704001fc0d604101d80dc06002fbc04a010007903b01a00600290136001d008203e01900c004801d00ce001e40e206e028010407c03c014c001f40f407403600f807602a00d7101e80cc06403141780b804cdf025808003e81ac076030016d5408c016006e02000c8028011c404001e40e806701f00a402d2e038819c07c03701800bc0557607f03c81c407603701780a7e81d00e206e0308134078030,0x14f714c514a0146e1449140d13d1139f1353131712a4124d11f711ae117c113d10e410a8106910130fe40f670ef80e940e4b0e190df40d690d370cf80caf0c580c190bc20b280ad10a7a0a3b09fc09b3096a090708cb087f082907dd0786071506c9064c05cf055c04ec047c040b039b032b02bb025701f3018d012900c500620000))) else (if page < 23 then (if page < 22 then (0x7b02f816e0a604b00db58197438a0e5fd07683941780b80590253880e406a033018a084e203e817c0bc047822f0017e06102a8107ab1c0caa812e032013c07c02f01680a4009da8d5e55409701c80c804f01f00ec06002f0025f806802c013e09104701040733a05d00f807803b019003401797017e09f01d00bb0010006102a814008a04101f00c0041c405f827f5883e00c205a02c8153880ff05fe362e883b819e0be055027c05c028eac703037819009e02fc002080f807803801800bc04602000775635783c00fe06f032013f8a0e106a827c1230007c83941ae0c505c7f83f01f40f807b03801bc0cf06002fb5813c09804b822758840418207e038634057027808203fba009000855507002a00c0028ba009800c76a2d381680ac054ba009e00f5d004e0072aa830013c04000f5d02d3808b7819e0bb050027c1360990425d22d4808aec13e09b0430213fc1fa0f40708370177fc0ce05701c40de064f807803901900b805802a4148088fe07803bc19c0aed621c407f03e01e007d9701fc0d603b01b80c005e029d62073cb812e05d02b815806e01f00c001d3a05d00f807803b015004ff41bc0dc06d832817609fbf00ac0540104063fc0fb075037c1754006001e40c204101f00f00412e03700f806002f014807c00fa00c10488238118088be02000fa074036013403b0007c83a01920b80500264123ae0c905c028013e0990444001f40f407903b01b00d003c01c7c83c41d80d006483041611e01f008003e0130076ae0e28356800c002080f80780370180082000f907b03d01d00e006b032018bac0cba1c506603231a02d815c0a804001fc0f205e027805a000f1072834018a0b09b02d80ec03e01d80e006e026,0x13a7135e132c12d6128c12421206117910df107910150fd60f590f360eea0ec70e540e080d8b0d320cf50cab0c2e0bf20bb30b740b4f0b100aeb0aac0a870a620a2309fe099b0976093a08f108a8083807fc07b0074c073406c1066a061405d50599053504d10488043103cd0377030702b10267024201de016d012e00ae00640000) else (0x7602ec1600ad046021b3c13e08f0426803341600a004c824411d920a904502279419a0c905c02a413a08acd056823410da00cd054828012208e04667824411e084afc5550096782bc11e0848a043021300100071037014009a04101f00e005b4006002000fe04101d80e0041ec0de06b833c19209904b6c02801320960447803401800ae054028012208e0446f036c16e0a004f8238117dac2000ff07d03e01dc0e606f035bbc15c0ac05582375885f81a808003f81f40dc06402a013c07dac42fc08003f81f40dc06402f015007dac42fc0d404001fc0f206e03201780a803eeac7030b802000fa071032013c0920309701b807c02f01500a401d4e06701b80bc04f026811801d0007903b01c40d806802c013c06140060018408203e01e00e00612e033813c07c03001780a401df20f107483501980c50427d03b81d80eb0678334155c404001e40d005801480800320140045fa2e882b0150025ba411c04f027013006102d80ec04001ed5e0e003501980c8060e0067027013004e02080876c1780a004e8250119c50700354138098030010404374813809803081040432e01f00c005e0230077020e2833819806102f807f8a0fe06702840fc04ebf01fc0f4079030817807c037b001f40c205e02c010403b74813c09c04c0184043bc0b7050027c13408ed6216006e835813a08002f01600a1d80c105802b41540a4e506282f01600ad0555e010007903b019408a038bf01fc0f407903b01b808203ee283d81700b7059029812d00070836019e09f048f0307801c3f41e20ee0740340161ac42c00f804001840bc05a0280083f81c00df067027b8a04d002f0303901a80cc064e200fc03f3a05d00f807803b011806bf81f00f7074835b8017e0b105601800597e0bb050027c13a09404671017e0af,0x148b1442141313bd138e1338130912b31284125f1230120e1191112d10d7109b102b0fd50f620f260e990e190d8c0d0c0cb50c510be10b7d0b190ac30a6d09ef09b0093008e4088e084507e10795074b06f206a8064405ed05a1055804e5049c045303fc0398034102f702d20289021601da01b70178015500fe00c2007900230000)) else (if page < 24 then (0x1cfc1f00f003c01c2dc13e0990488217880fd06d82a813fabc1c00730304041f20f1008f56381955025c07103200f80760300178038009e20be05782a814c08eed61c407f03f0041c401f80bef008003c81d80da06501c4e80d605b01f00f007602a00fce817403e01d80c805a01a005f703a81600af056029811c08a9d02e80fe07d01f00ec06402af106782f81600af0530213a01b00d0067832415208a0426340570240082031bc04a010007903380dc060029f105c02a414c0a40445c010007103601a00c2030008dd004f02400c2021ba009c0480104043dac2f80fc07c01fc0b803bcb80ba05b02b81580a800600232e02e816c0ae05602a007c03800b00335418a0bc05002741197401300900208086e80270130041010da82aa83801380980300104043a00c5058028013e0910446803301600a004e025c1220880427e83e4138099020808758197438a0cf0580280132091f904e0184082021e2830010007602080ec06e03000b72034419e0c504a8247e41ec0e506c03141710007c83c41920a004c82475418a0b80548280132091e4066032018a0b80500264110084cbe14104001780a804f020eb10e205041fe0e104001c40a8041d621c40408104041ac43880fd070820408397c38a041de06b828013e09c0470228109e20ee06802f815e0a0048821358830010007f03701900bc05402080f006e030e406a033c18a0b00548280122084d621c403e01e00e1a00cf06282c014009104677034017c0b00578280122084ba009801b808802e00a002648244114089d006482c015a0a0048823bc419a0a9050027c123748aaa0f004c01c00315541c00ae03000baaa830015c04001757827c11e084de05f028013e0960448212b412208d0436282a412208a044cf824411e084,0x145d141e13e213a51373134312a91260122111fe11a7114310df107c10180fc20f5f0f200ebc0e730e0f0dd00d910d380cd20c520c090bca0b8b0b250acf0a5f0a1609b00974090308ba0871081a07c4075406fb0688064905fd05d8057505120478040803c90373031002b70288023201e9019d015e011f00f0009a006b002f0000) else (0x5d204f0270130041010ea033c1760b7050027c109c40a0030010004101865d0e283c00e006a0337503841bc0d406803301960c80500260115bc0d6050027c13a098047022ed415541200120087563819550180080037019008203b01c00c005e00e00263405b01c80dc06402080c005e02d014804801c0080026f03581a00cc05b028013e09c04c0244110084eac703358197438a17004001c40dc04f01800b7001760b704001fc0dc05e02080ec06e030017dc41a00a004882380d003c01c00c005a02a014e3405d02b00dc03e01d80c806002f00d003a740ee07603ac1940ba01f00f007603700d6b032e87140dc03e01d80dc05e02d014e0020009204101c00dc06002f01680a78185f81c808003f81f40c805702780fb000fe07103581780a004101f00c0041b60ca06382c415409f0488224109b00d0066828013e099048822010955038814101e00c005e02000f8012000ff07e83e41dc0de06b83141538007d03c81d80b004101f00e0061fc0fa07903b01b80d003e01d80e2000fe07d03d01e40b004f01f00df880ae03f81e409e04101800bc01dac42c008003e81840bc0500248083c819c09e04901f00dc06002f0075f810007f03c81780b603b01beb10e205f02f007d03c81c40c99e0cd06583141400990488213b81bc0be05802bc14009f0424a006e030014809001e007e283f81e00e0037818009f7004001c40ce04f02480c2e007903881b80a0041014c001fe0fd072035019e0bede05d82dc14009f04702137819e0bb05b828013e084e202000f206502080c00532e038813c06e02f014807e000fe070835418a0a004f7100fe07d03c81b00b0038b804f8274132091043e7833414009104582235783800f205a02c8067fc1fa0eb0678334155d80bb05802bc15a0a4d5e0fe030817c0a804ffd06682b41540a404671028004101e00c0041aa0c505d828013e09dfd06d828013e09d04a5f00fa07903601700837c03e81e40d805b020eaf07e01c40da066016f083701b00cf04f82476c1820b704f826411dc409701c40d602f014f4107803800e0060e7e0fe07c01f80f1c40308154082021fd06d827c13a099,0x1883183717e11797174b16c1165e161f156b14b71420138612ef125711ca113f10bf10420fc20f450ed50e650df20d810d110ca20c320bc10b4e0adf0a7b0a1509b2094f08f808a1084a07f3079c074606f00699064205eb0594054b050204b6046d042403d8038f034502fc02b30269021f01d3018a014100f700b80079003c0000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0xe006603201800ba04c00e8043d00b0054825c10f5502f208a04201d00b803c01d80e006402900e8050019c407303341600ad048e5e0e283c01980c806002b8158031e2030015c07802000b8021a00cf058028013a0910430212e008003881b809e04902080a6c014e0a0048823010fa00b0050025c1220878003e41ec0e806c6ed07c03c01c0081020f3f07e03e01e0081020e082b4152041cbc0ba05b02b806602ee283d817c0b7053027c10ff00b604c0104073960bc05802b414808bcb80ba05982b8138098040010406001600476b07e03e00fe07a027813407c03c01be5d0e283f81f80f007001a80c004f01f00c2e8027813003700bf203301900c505e02e01640a4042708324132096048f382f81700b7059025806d8dc38a0c0b805b82c01520a4048821efc08003f81f40ec04f01f00ee020fb07003741a80ccd6217807c02000e8071035019006fc407f030013c03fed46af07801c358871028207d03c81c40c9ac438817103e81e40e20648c00e006e02000f80640280088003f41f40e506282f2fc02a0120041018f283141780b805902538a0f0072838015c06f0304001ba0da06a03301820be05c02c0142091cba1c507281575887100fc07c0385d204e02601200150085f825c0bb05b82000fe06e01f00ec06e030017803b5816c0a704c025fb81ce0de067833418a0910470234109f40ee07603981c80d6065032018e0ba05702b3b584001dc0e406f035017c07e03c7141fc0fc07803901c00810380198083ce0c606282a412c091047022810fc5066827c122031f007002b815806002080c7fc1d80e406f03701b60d0067832815c0ac04f8238114087e805802a414c088ec05802b415408cf006002b81580a8018dd008c027013003801000580119a09f04e82472f02e815804101ee402a014e0980448213b51d04d5f97438a0e003501980c1820b005782a814c09f047716358197438a0e4,0x15e4158115451491144713d4137d131a12b6126d122411e7119b114f112010d4107d10410ff80f6b0eeb0e5e0e1f0daf0d730d1d0cf80ca20c3e0bf40b810b440b120ab90a6009fc09b20973092a08d30848081607d7078b06e606aa062d0596052304a5043503f803a202e402a8026c022301bd018e014f010600e10095003f0000) else (0xed073033415be20ef072033fab81cbb51d040e5fe0f10778393fc1be0d404fff83bc1c80cffd07083741adde0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035ac438808103f01e3e41d40e9054f10067da0e7fc407f83f41ec0e1b002000f206102a814009a020e201c406202ce201c40c00310167e83e81e80ec07082f38419e0b00568264123c406f02c01520a004f824411dc404001e40ec07103280a402955038812e08f01c405e02000f8028009d80c105802b414808cce06002781380610270087880ff067828013e0848f01840ae03e01b807c03a01ae2835c17c0b805b82c814c036ba01c406001040432801b80c005e02900a8022000ff07d03841ae0be05bdd204f02600c2041010dd30e203c415c041018e362e887101e20ae02080c6f808003e81e80f204d01e6b10e201ec0e00660326362e887101e202e0165fa2e884b01580a802680f006002ae200f75887101f207c0306b10e2038010207c03871015a0a9048f101800ae04c810005c01c0086b108f015009e03b01b808003e00eba011805e028013c09a04c023007003701000234383f01e00cc03801b405bac43880fe07e03e01e1c404e8264123b40d906482675785c01f808003881a00cc05001780b78812e03700c005e02d01371015a0a90520246e8155038811802c00e005e02000c805801ffe0f8077833c1800b9d621c409781f40f20710327f83e01de0cf06002e409fac438814104001e40e206401800bc053ac4cba170066032010007903881b80c804f0186340a082d815c0a804201b809e03e01c00c3fc1a80cf05b828013e084b802000f2071037013c092030,0x12f812c9129a1282125d122e11ff11d011a111721143112110ff10b510761047103110190fdc0f780f480f0b0ec20e790e150db10d310ce80c920c480be40b800b410aea0a930a4709fb09a2094b08ff08b30840082a07eb079f076f070b069805fe05a50559052904fa047a042303e60359031002b7026101e1014700ba00640000)) else (if page < 28 then (0x1abc25c072037019007c03001780b405202200700134019c0c5057028013c091042f203501a00c5058028013a0910476602c01580a004e026412208e0450213b583f81f00b604001b80bc03e01c00dc064016ff06a030417c0a004f827411c084cba1c50428197b587141fc0fc07c02000dc03b01b806ae80278120041010fe83e81e80f10730314183ac42f00c504001fc0f206a02a8114071c40a00200082030cba0f8070834412204802080c005e02901300931b17443880b00488104063e20e405f02dc1600af0470213841820b704f825811dc509d00f807803b01900a8035ac42e008003c81c40dc06402800c005bc406082b4123c407a02e014809c04d825c109c507f03e41c80de06b834019a0c0050027c1380910427703501a00cf05f028013e084e406f035019e0ca064031818a0af0488213f81f20de06002fc16e0a9050027c1380990488212000ff07b03841ac0d405f02ef880ff07e83e7880ff07e83c7781a80be05d828013e08e0426a033c17c0bb050027c109c4060027c132091da06a033c13e09d04c823810c084d406782f814009f04c8212000f107703501a00c505802a4109ac0b8050027c13609904b0218109800be05b828013e099e7e0fe07e03c0102041ee072030417c0af0568238109a80cf05f02dc14009f0427703901bc0d406783241220840277e83b41cc0adba01c400f0070021c80cf05f02bc1540a604ff032e815540d40660325d00e2027403c010e106e835819bc20dd06b0277880af0568247841ac0bb0500274119c404f8274123f20da06a02dc14009904a7101c20d404e82675781c80d406603200880140060025d02d81670007883a01a80cf06282c0109fe0e106f8353fc1de0e4057f883bc1c80afd406782f814009f04d023b901bc0d0067832818c0af0426a033c17c0a004f8274109c20df06a027f841be0d4067ef83741a8097ea07202dc1520a7,0x15c5151e14bb144b13ce133412c41292121211d3117d10fd10c010260fcd0f6a0f210ebd0e3d0e0d0da90cf70c940c0a0b660b020ad20aa20a3f09e909ac093c08e60875080507bc0770070d06b70647061805d90583053704f804c9049a046a042103f1039b035e02eb02c902650236020701d80182011f00c9009a006b003c0000) else (0xe7e0fe07e03e0102041ed60fc07c0204083bb41fc0fc0700204083bb41fc0f00700204083bb41fc0f80700204083dac1fc0f80408107e01c00d406402e014009904a0222000f907a035c18e0b8e7e0fe07c03c0102041d004d01e00e006002d01500a404d97438a17e072838010007f03c81b807dc5072032415e0910276b132e87142fc0fe066032010808003881900c205401f00de5806f03580f006002d0127203501a20cf0628244109960ba05602aef816c0b005782a815008e0437c83c41dc0d00648304161ac428207d03c818408203b01bf1409c0318003f41ca0e006a033018a0bc04e7883b01d00cf05802bc123ac410007f03e81e40dc064030815008203e01e63605702b0150041018f883901a80cf06483141820b0056824410804e020e082b8120041018eb107e83041500a40480230082031bf40ac0540240082031bf40a804801c40820318003f81f20d506282e016c0a98003fc1f80f607703a817c0babf45d105602a0082031e201c406202fd621c40bf05f023808003c81c00b602000e8067fc1f40f6078837817dc40bc8307ab1c0c2e008003881980c805001800bc05bac40f207103501a7589740aab7e8ba21c407880b00517e03880c10140043b51abcba0555d5e0f803881a80d2066014eb10e202040f2071e204b009a02f01680a71a07102580ae056013405e029bc02000f20760308154071c40788304123ac4d5e0fe04001fc0e206e02f014008a03e01800bc05a02a007756381955025c0ae042019009e03e01d80c005e004c8054026012e08904265e06a82e816c0ae05602a013003e01e006803000cfd07a03c41b80c1056e08104043c506402f01700a004e8264122085d706282e0140099042e2827412208d0436f035017c0a004f827411c084d0064830415a0a004e824411fa1c38a0ce06601a80cc04eba04f027013608fba012e03901b80c804f01f00dc06002f0168048009ac02e00cc06402000f2071037013c06002de406a034019e0c50580280132091,0x16f016a41665161915cd1581154214d21488143c13cd134d1303124211eb11951166110310ad104710240fb30f5d0ec30e770dd30d970d240cd80c8c0c280bc40b780b480aae0a650a4209b509760951090508c60894083b07fc07b2074c06f506c505f7055005070460041703f50384033b02ff029c023901e001a400fd00700000))) else (if page < 31 then (if page < 30 then (0x38a0fe070033019007e0306b00e283940ab2c03600ec06002f01680335785f81fc0f803e81e00c806102a010405fabc38a0fe066032015c071037f883b81ca0cf06282c0123c5070833c12204ecb80ba05702b013c09c01f00c004000cbf40ac04e010407b9701740ae056027813806e01f00f006403000755506702b009c02cf806702a009c04101ceb10e203fc0f8060be02000fa079035817008203cce066030409c04cd6217e06a02000fe07903201780a803e017c001f20f606c03501980c506082e01080410184001fe0fa07c039c1bc0d605f50419c0c906082e812207f037018409c04101d75632e97e025c0ce06081fc0c804e02080bc01d8d838a09e02700b803c010c6c5d008f04601fc0ce05b02b813004e022810405c02000f803afc08003f81ac0bc04f01f00eebf04e825c0ba037013c07c03c01d80bc0540290025f8074030412208801680973807bda8e7e0f00387883901a80c506082b413a09104402138817809402000f2071014805ef008003c81cc0b00388003fc1dc0e406f02f81760b7e0617e04001fc0e406e032017807c03b01bf8834015e0a004f8244119abc2f012807e03e010007c035019006e030014e362e88710122041018f101800ae04c824405c01e00e6362e8871016002e0147c82e409dda8aaa0900087030e205e010007903901c40d4029013e362e887102800f107001077687101e20e00408107d01aa0bc05c02c815a085e203b81bc0d0067831811dd041fc0e003f01835887102f00e003c81d80abc405782a41239703880ae048810406374023809e04e013407602000a65c0e204001e20d006002b81580a80107101bc0d4067828013e091f006603200c2051027eb00e283301900058003f41e80f007203701980bc0564001f40f206c02e010407c03001065d0e28330190065d6207f02f815009fac4cba170066032010007903881b809e0450187141fc0f006603200fc070e283c01c00cc06401c00c1ca0c505c02c01520888003c41dc0e50680316e8027813805b00df1410204e,0x175616ff16cd167615e91583152d14f01470143113971358130f12d0126c123011a3110b10a7100f0f750f1c0e4e0dea0d430cea0cd50ca30c260bc20b780b140a870a310997094b08e7089b0879084707c7076e072206cc0675063605dd05ad056104fb047b042403db039c032b02bb027c023d01a3014c00f500ac006200230000) else (0x1abc2e00f80660320100071037014009e04101800a7c01980b90570267c01980b90570280133e00c905c82b8140099048c001fa0e106f033c132091e283c01980c803801970010006c02080f807003001780b404800cd0058027413209104702132e0710122040013e340e2024405c02c8003f41c20de0680264123ac438817804001e40e006802c00e35897483880f105782701300910208086f008003f81e40ca037014dfa2e884a01580a801c00c004c008e406a033c18a0b005002741237e07e038019c0c104202000fe06e03201800bc054027010758197438a0b004c824409dc00ce04f01fc0be05402763605b02b813c04101ff1413e04ed625d22aa82700398e0b604c025e740ba01f00f007603701780b4035978bf213a05d02b807c03c01b80b4035c504f821009c018aa814101d80c005a02a010007400d0007f03c41d00e106f03381980c906282c015c0ac05070033815c07f03781900c004ecf06282c0140091042e362e8871426c0ae054010407603700b73f35785f81fc0fc07c01e00dc064030815007df00e00540180082039ea066032c137a80ca064031c1740ae056027c12e08e04602131a071416c0a804882100dc04e01f00e005f748aaa0ce04c0138031ac428208003f81e40dc06403080f806f2803281140700300148022fd02a013004101ce362e884d816c0a801f00e006402f00b6f030413e09a04b023b5707141980c8f107703a81d00e406803301600ace2835410b9741980c8062815408b8a0c105782b4154085fc07d03801bc0db06a03301940ba04f0270115fe0d606a033c17c0bb05b027c11c086ff07b839017c0bb05b82bc11c037c103f810407ffc0f7070033817c0a004f825811dac4cba5d006082ec15a08f03f810407e029e406082ec15e0ad04f8210075ac40fe06f032013f701560a004e8250117e20cf05f02bc15a0aa04765c2e803e81ec0d405d821006c021a082000fe07d03a01ac0bc03e01e5fa0608278120041018807bab1abc0e7bc0d406782b814009f047021008203fe283a816e0af053822b8a0e006603200ca060,0x17e1173a16fe16b5165f160815be153414de149f146014091396131612bf124c11e9112a10d1107b102f100c0fcd0f9e0f2d0ead0e700dfd0d4b0ce80c9f0c1f0b850b3c0b0d0a7609e9099d091d08c60887080707be078c071c06f906ad066405cd055004e004b1044103b40351031202c902730200018f013601110094004a0000)) else (if page < 32 then (0xdda1c407c03c01ca0b704081068208003881940a003c01c00c8060014ff06782f81760af053027c12c03bf803c0104042011e406f034019e0cc065031817209904702138419e0c505d828013e09d04c82138a14009d04d81c80de06002fc1740a004f823808203b01b80c005e02d0154a00ca03801b80c005e029004480110060024010005002400c004e201fc0f202f014807c03a019e205041e00cc038013004155023c07f03080ec06e02000f8038009abc2e00fe07802000fc06c028013c08a030d5e0f006002000fe06d03201840bc050027810407c03001063605b02a0082039f906602400c2051e2018404201ff106782c01520a004e8247880fc07c02c015a0a004c8250122085ba01c40488070031ac438817c0bc01f40f207003301872e07101800219703000fc07203801980c804e02080f807803b01c00c005e026010003b8187102fc17807f03e00f2058024810405fdac2f00fe07c02000e805801bf083681b20c9e806c03401920c6042f6a2aa8300081d00e406c03581a80d0066031818a0b604c025ff81ee0de06b034019e0ca050027c13408ee283e41c20c004f8277e41e20e1067827c13bc506f03741ae0d4068033c17e0af050027c13a098048f703781ba0da06a034019e0c5050027c13a09b048ef03741a00cf058028013e09d0488213fc1c80de06c83501a00cf066031414009c048823a000e206e0278134078030016809003bf80f00768330159bb41f80f00700204083c507f83b81bc0d0065031817e09f04265d0e2833019006a0336ed0e20380122081020f142000f107703b01d00e406a032417e084020f142000ff07e83e81f00f1072035019a041ba055509d02e80f403e01e00ee000ff07703901bc0d405b82be040fe041e283c01a20cf04881c00c1c507283301820af05682701212e03f813c07c03001780a400fc508003c41c209103e01e009e041010f1010207f020f100d806502080bc05a020aa81c40940460070030014808003200a8003f41c20de068027c13b9703880f104881040638d8ba21c409703c409e03e01800a004dd58e066af0bf038010007f03e81900a804f02080efab1cb42f80f107682b410007d03c80eefc85001800ba05b0200082030d5e14107803801980b904f82640e2041dd06b03141374107f03e01e00e0066030016c0af054028013e09d038810407c0380186af0a083f81f00f007003301800b60540274100071030810407c030,0x1bd81b721af41a841a4819be194e185b17f71788172416cd164d15c014ff14c01484145413fe1380134112ce129c11b6112910c31094104b10190f820ef80eae0e650db30d0f0c920bee0b710b350ae90a6b0a1f09d3093b08b0084a07e607c4076d070906a5062705f705a0052004c9047d03fd035602d6027001f001c100db0000) else (if page < 33 then (0xed46af0e20300100079034013c08202f014f101f80f6070837819e0be0568280132096048821bc01a00cf06002b81500a004c824410f0007083781b00bb05b82b414009904b02478810007f83841ae0ad0500264123c20ad04f0260122021d5e1c40a083f01f008003e01c406002f014eb10e2038418007c03c810405e029e201fc0fa07903601a00712f03e81b80d604f02680ec055d58e060f107502f015a09103200ec05e02bd621c407c02000fa07101800bc0520260074001fe0f107403401600ad8003c41a00b005681fc0fa07903b00f807803b01c71415a091010f141c00cc0640300138098010e5e0600270130061010ea83141700a004c825b8a0f807803801980c806002e816c0ae054019008203e01e00c002dc507803801aa0cc06402b81380990488224108041010fe83841a80cf06682b4132091ba009e04e0260043fc0f006f03681a80d006783301900c606282b811c08a0427782b81500a704365d2fd07142000fe07e03e81f00f607803b81ca0e006f03301900bb05b02a013004f02080f8060021e28338043c507803301780ae0500274132091042f2035019e0cc062828012208e046022810997438a0fe07e03c01c006002780f80615a0a004e8268128091c681c5096033c14009904881c80d806a033019008203b01b80b404e012005634067828013209103901a80c80370138048014004e706c034019e0c90548222e8046013c09c04c016006fb60cb05c8274123abcaaa1c50700330190060e506282c0152099048e782bc1520a004c82474019e0b0054828013a09104702132e87141980c8002f141980c8048013c03e00fd620fe07e03901a20cf05d024409e041fe07e03941a20cf06002fc1740ac054024409e04101e6af0bf03f81f80f003801900a804f02080eefd07141e00cc06402b0150041018f142e00fc068833c15809104001900c004f0186f02dc14009f04e8238117c506a83441980c805c02d813a09904882138a0fc07a03501a20c005d02e016c0b005602a013a099048821009e04101e6af09403f01980b603881b408202d014f141f80cc06402b008203dba41c5072838013c0900208086800ff06002fc15809f04c020008203e01871010007903a01a005202400c805c02b9783880c002000b8058010e203381800ad038013808002ecbc1c4060018404201de205c026c08003f01c80e206a034014009c03e01c00c005c02d011005b8810007f83b81bc0ad04cf102000ff07e838415bd041f00e003c018388041018804758974038811e07081e408202000e5f00fa07903601ac08203b,0x1d701ce31c3e1bc11b361ac51a7c19ef197c192518c1183417a7175016ab167b161715cb158214a913f7139413551297125b111810f510770fed0f6d0f240e2f0d880d320cd90c9d0c440bfb0bb20b420b030aac0a2c097b08ee087b07e3078d0702060f058f053804d2044703c90370030c02c001da0183013900fa00ca00570000) else (0x7102000fd07c03841b20ce05d82c415a0a004c8244077fa0e106c033815a09e0488200052021e203f41b00ad05002781380990444041fa0e106702b413c09101480877683f81f00f006703301800bb05b82b815009e04e02000cc04902000f807803b01b80c005e029010803b880fe07c03c019c0cc06002b810005802480f806002e0148084021cfc3880f8078030010004902080f806002f01480237c1b60bb055023811808bfd07082c015a09e04880a4043fc0f006802c015a09c04881800be04f024810007c02f014808403e00ee203f81f00f006703301800ae04001d80d806002c012407c02e01600a4042010e106d02dc14009904b02526412208a044e5d07f03e01e00ce06603201800bb057012007c03c01d80dc053fc0f007083401980b0056827812206602f0124052021e203f81f00f006703301800ae024810407c02e0148087f81f00f006002ec13c04001d80dc05e02900f71025207f03b017809e03e017809803ffa0f807883841760ad054028013209101dfe038415a09e04881f0052021e106482c015a0a004c8247401600ad050026412208e,0xce30c310bb40b430ad2098208a9080207ac074906640564050e04df0411036002ae02170199010f00ac00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2134 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10941 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000012100000202004000080220010202000000000000000000000800000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10942 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10942 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10942 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10942 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10942 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10942 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10942 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10942 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10942 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10942 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10942 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10942 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10942 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10942 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10942 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10942 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10942 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10942 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10942 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10942 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10942 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10942 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10942 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10942 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10942 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10942 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10942 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10942 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10942 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10942 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10942 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10942 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10942 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 22, refAt (2112+i.val)<10942 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2134) : refAt i<10942 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10942, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2134) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10942, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2134
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x985000dc358400370d2d000dc19040037063f000dc0e8c0037038f000dc18bc0037001b000ec0e34003b00b7000ec404c003b0673000ec18a4003b0625000ec2b14003b001d0181c003c060704830181c19ac0607047f0181c147c06070a570181c281c06070d0d0181c302412f100b7811c802de032e00b781d3802de20c600b7831f802de09da00b786ed802de1faa00b78318802de0c6a00b78349802de125a00b78322802de0b3600b78693802de1b4600b784c2802de1a5a00b78321802de073200b786a0802de0d6200b78312802de129e00b7804e802de014200b78094802de029600b7833c802de13e600b7884f802de09ce00b7826a802de070e00b785b0802de05ce00b7805b80c0e00d60303809b80c0e11360303833580c0e198a0980805bc2044016f080f005bc0f2c016f00b70181c1c7c060708c50181c0e841135001b83178006e0b0a001b831f8006e09da001b817b8006e0c8a001b82cd8006e1a5a001b83218006e0036030386a080c0e0d620303831280c0e013a0303805080c0e02960303833c80c0e13e60303837380c0e09ce030381d080c0e00d60303838f80c0e07960810800dc1614003702f7000dc3f5400370631000dc18d400370693000dc34b400370643000dc18fc003703a3000dc404c00370673000dc2564003710ad000dc009c00370629000dc189400370ac5000dc006c060703030182c0c14065f07e30197c2954065f09ab0197c044c065f04d50197c04dc065f03070197c41a4065f060f033540c1e0912030784e680c1e023a06dc8182c0e44060b05850182c18d4060b06930182c1914060b059b0182c3584060b0d2d0182c190c060b06410182c18fc060b03a10182c011c060b071f0182c0f2c060b03050183c1224060f09cd0183c0474060f0a57036e40c160c7e0305801380c1620d20305833580c16104203058089830b20607063f0181c0e8c060710130181c009c060710ad0181c13b4060706450181c166c06070d2d0181c190c0607004f0181c0e840607006b0181c1c7c060703cb0181c2a4c060704890181c120c060700c30181c041c135d02f7858580bde17de02f7836f8107204370637010dc238c043706d9010dc259c04370981010dc244c04370b53010dc32f40c9d004f831f8013e09da004f83218013e0c5e004f80278086e1a82021b83588086e0c4a021b80508086e0dce06788027c18fc009f10130027c42b4009f00270027c1f8c009f01130027c013c04370127010dc285404370489010dc183c090501db86d381e5a02cf039900b3c418c02cf064500b3c376c02cf0da300b3c349c02cf107500b3c155402cf022300b3c16bc02cf023900b3c065c02cf03a700b3c155c02cf058500b3c05a402cf108500b3c346c02cf0fd500b3c18c402cf063500b3c1a4c02cf092d00b3c166c02cf098500b3c1bec02cf064100b3c18fc02cf038f00b3c086c02cf01db00b3c1c7c02cf027300b3c0f2c02cf03af00b3c2b8c02cf025100b3c347402cf07a900b3c334402cf063700b3c194c02cf02f700b3c0e3402cf01a700b3c153402cf0b6300b3c0ee402cf010d00b3c001402cf0da700b3c1e2c02cf0867048e404360c7e010d82768043619ce010d885680436021a016780b58059e02ce0c048086c1224021b106f0245400161faa00058318800161a3a0005832e800160cd60005831f8001609da0005831a800160d2600058496800161a5a00058322800160c86000583208001621420005801380016021a0005835880016213e0005804e80016022a000580a58001602ba0005800280c0e11320303830780c0e12be10288086c42b4021b10a30086c311c021b0b490086c0434060704890181c044c0d4d02f7810d80bde047202f780cb80bde16c202f7884e80bde039a10788111c08e4044701970111c0b840447107b0111c2dc404470b6b0111c086c044702b50111c076c0f290169883a805a620c601698693805a61b46016986ed805a6130a01698322805a60c86016981cc805a6210e0169884d805a6032e016980b48088e05c20223883d8088e0606022381828088e05ee022381788088e05f60223882b8088e1ad6022381aa8088e0446030782aa80c1e039a030785b881d4a044701970111c1904044705910111c19140447059b0111c1bec044702230183c161c060f06030183c0d84060f09230183c1c7c060f021b0183c424c060f07a305b54088e1aaa022381118162a060b03030182c0c14060f02e10183c065c060f06410183c1644060f0d1b0183c1914060f059b0183c1bec060f10a70183c23fc060f01770183c05fc060f0d850183c155c060f06050183c1ab4060f07c70183c088c060f0a0d0183c31040f110303880480c0e1eee0303818380c0e1b0a030386b880c0e0aae0303830280c0e05ee0303861581f1a02d3109b00b4c065c02d303a700b4c0e6402d3106300b4c190c02d3064500b4c261402d30d2700b4c41d402d3108700b4c346c02d30ddb00b4c3f5402d3063100b4c18d402d3069300b4c24b402d3059b00b4c368c02d30d2d00b4c190402d3063f00b4c0e3c02d310a500b4c402402d30cc300b4c2ac402d310ab00b4c429c02d310a900b4c0e1c02d3017f00b4c06d402d301a700b4c424c02d30e6f00b4c3dac02d3075b00b4c086c02d303bf00b4c427402d3030100b4c35c402d3030300b4c360c02d305c500b4c171c02d3109100b4c425402d3058500b4c1c7c02d3032f00b4c36c402d3072f00b4c1e6c02d3039d00b4c42b402d3076f00b4c42bc02d3108900b4c33d402d30169022c442260c6a1089834984226125a1089873784226198610898322842260c861089831f842262112108a8857c18d4215f06930857c24b4215f0e6f0857c330c215f04550857c4224084510ad8079842b601ea04888844c18d4211306930844c24b421130e6f0844c18fc2113004f0844c42b4211304890844c122c2113047f0844c046c211110ad831f842b6185a10ad8241842b61c52066a8855c190c215706450855c26142155) (ReplayFast.packedGroup 3 0xb781e5802de12c200b78809802de0e3e00b781d082812003b0555000ec155c003b0d1b000ec2614003b0641000ec18fc003b0633000ec2394003b0637000ec0bac003b02fb000ec05fc003b0cd1000ec2abc003b094b000ec2414003b0b61000ec06fc003b0251000ec2dac003b0da7000ec1dac003b05cd057b4006e0472001b81d38006e0722001b80b48006e210a001b88318006e130a001b86968006e0036001d8319800760c6e001d8471800760436001d84c0800760a46001d826a8007601f2001d8075800760db60820800dc08e400370197000dc0e9c00370391000dc161400370169000dc421400371063000dc41d400370d1b000dc376c00370da3000dc0bdc00370fd5000dc18c40037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3990075c0bac01d702fb0075c334401d7094b0075c06fc01d70b6b0075c35ac01d701670075c0d6401d707a903e8402de072200b782c2802de0c8a00b782cd802de1ac200b78696802de0c8200b7831f802de074600b7836c802de12ce00b784c0802de122600b78327802de01e200b7852b802de197a00b78686802de197e00b78410802de1bd2) (ReplayFast.packedGroup 1 0x1d702390075c41d401d705550075c155c01d701690075c418c01d70ddb0075c261401d706450075c190401d7))))
def a0 : List (Nat × Nat) := [(2,0x7101fc0fc07c03c019c0cc06002b815009e04e02000fa06c02c012407c030014808402000e), (13,0x38419c0b1056827812a0910400124052021), (14,0x197c3880fc07803841800bc05702a014009904a82440fa048), (39,0xcbc1c407c03c019c0c005702000ec04901f00c005802a014808402000e), (91,0x35899783880f8078030015a09504602000fa04f01f00c0052010), (117,0xe106482c415a09e04a8244052021), (134,0x39f87101fc0fc07c03c018008103e81b0092029), (180,0x3f41c20ad04f0244052021), (237,0x3b01c20d6068033418808c), (269,0xd121c407c03c019c08003e8190092030), (273,0xe106d833c1800bb05882b815a0a80500264122084), (379,0x1c406002b813c03f), (387,0xdda0f807803000ee0700350190080037), (2134,0x3e01e00c00348124080029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f84968013e1a5a004f83218013e00d6004f807a8013a00d70c050035c043c00d7006b005bc0154016f06b1005bc02841015006b8209801ae084a006b806d801ae111a006b8071801ae02a606988027c18fc009f04ed0027c147c009f106f0027c1fd4009f107f0027c1054009f014f054c400c60c7e00318276800c60c9e0031831e800c601ea106e8007c18bc001f10130007c34c41a810005883a8001620c600058320800160732000582aa800160b0a00058322800160036000584368001616d6000584a580016077200058841800161aa6000582ab800160722000580b480016210a0005868d800160782000586ed800161b460005817b800161faa00058318800160c6a0005834980016125a000582cd800161a4e000584c2800160c860005831f800160746000581c780016009e0005868e800160c6e0005832980016001e000581348001612820005838e8001607960005808680016000a00318013800c600ba10968007c41d4001f05850007c418c001f06450007c006c001f086d0007c424c001f01690007c166c001f03990007c003c006305d70018c176c006300310035c1c8400d7074d0035c0b9c0e490031883a800c60aaa003182c2800c620c600318322800c6003600318436800c616d600318320800c6001e00318105800c62126003180de800c60df6003182c8800c604c2003182f7800c60e6a003181c6800c607a6003181e2800c6073200318841800c61bb6003187ea800c602d2003184c2800c61b460031817b800c6210a003181c8800c60aae00318027800c61a3a0031831b800c60ca6003186a9800c60c6200318335800c61296003181dc800c61a36003181e0800c60c6a00318349800c6125a00318693800c60746003181c7800c60326003180d2800c6211e00318018801ae19ce006b8086801ae0202006b822a801ae213204228007c0e64001f10750007c006c001f10830007c418c001f0ddb0007c3f54001f01690007c2614001f0da30007c0bdc001f10850007c1614001f03910007c155c001f05550007c1914001f086d0007c2dac001f004f0007c3474001f06370007c194c001f06410007c252c001f03b90007c06f4001f0d530007c1624001f05910007c346c001f03c10007c166c001f0d270007c1bec001f03a30007c0e3c001f072d0007c33e4001f08b30007c2834001f02610007c0e74001f00050007c0f2c001f071d0007c1e64001f021d06b4400160c7e00058276800161faa00058318800160c6a0005834980016125a000580028003e17fe000f84e78003e01ea106e8002c3f54000b06310002c18d4000b06930002c24b4000b010d0002c3474000b066b0002c1974000b00bb0002c18fc000b04ed0002c0bdc000b0d610002c34b4000b0d570002c03cc000b09710002c4284000b00050007c2ad4001f096f0007c0034001f000f0035c26c400d704d30035c2b040ca9004f88318013e0c82004f81cc8013e1296004f81788013e1ad6004f83228013e10da004f88498013e1aa6004f82cd8013e1b46004f84c28013e04f6004f86c98013e06b2004f8027801ae2016006b876e801ae0f7a006b810e801ae0be6071c8027c418c009f06410027c0e64009f094b0027c0ee4009f01bd0027c420c009f0d530027c1644009f03c10027c349c009f0da30027c376c009f0fd50027c2614009f06fb0027c0e8c009f038f0027c0f64009f031f0027c4204009f074d0027c0e34009f05410027c064c009f02610027c0f4c009f00310027c194c009f06370027c238c009f08e10027c1b64009f09810027c03f4009f09130027c355c009f064f0027c03c416990031831f800c609da003187ea800c60c620031831a800c61a5a00318322800c60c86003180188013e1aae004f80798013e016e004f83278013e0956004f84898013e1e0e004f836c8013e0c6e004f83358013e0c66004f850d8013e009e006b808a801ae0222006b8089801ae029a006b8035803ae1bd200eb844e803ae0d3a00eb822b803ae1f920af0805bc03cc016f063f005bc13b4016f0d2d005bc147c016f0d4f005bc1fdc016f0c51005bc086c016f0129005bc04bc016f0633005bc1c54016f1013005bc2544016f060f005bc41a40cd50031831f800c609da003187ea800c60c620031831a800c60d2600318496800c61ac200318696800c60c8a00318321800c61302003185ff800c6162e0031831b800c60cd60031832e800c60a3e0031807a800c60fee0031848a800c60c660031805d800c6029e00318095800c60d06003186bd800c61a6a0031826a800c60cb600318035800c6026e00318027800c60dba00318018802de015a0814800dc41d400370555000dc155c00370169000dc418c00370d27000dc368c00370ddb000dc261400370645000dc190400370399000dc065c00370239000dc006c016f02e1005bc41ec016f0d85005bc2dc4016f0223005bc1d4c016f0d6b005bc0734016f01cb005bc1d24016f07a9005bc09ec016f0349083e4006e01d6001b811c8006e074e001b883a8006e0aae001b81c88006e02d2001b88428006e20c6001b831f8006e09da001b86ed8006e1b46001b817b8006e1faa001b83188006e0c6a001b83498006e125a001b84c28006e1ac2001b86968006e0c8a001b83208006e0732001b800d802de07b200b78673802de016e00f98856803e601f20165822a805960912016584e68059608460165823f80596004e0165828f8059602ca016780078059e135a016782458059e188e0167826a8059e04f6016786c98059e20ee0167836e8059e2016016786e78059e0792016781a381ef201f3016b007cc040401f30457007cc109401f30483007cc041c01f30c2d007cc044c131900b7823a802de02d60476800dc03ac00370239000dc065c003703a7000dc05a400371085000dc41d400371063000dc376c00370da3000dc0bdc00370645000dc166c00370d27000dc3f5400370985000dc0e640037038f000dc006c016f001d005bc194c016f0637005bc02dc11c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b83fb801ae024e006b80a7801ae16a2006b8609801ae1a4a006b85c5833ea009f06450027c1904009f03a30027c0f2c009f032b0027c013c00d7027b0035c0dcc00d70d930035c35dc1d85004f831f8013e09da004f87ea8013e009e006b8329801ae0c6e006b836c801ae1226006b8327801ae1852063c8027c3f54009f06310027c18d4009f06930027c24b4009f0d2d0027c00c4009f09130027c1b64009f06370027c19ac009f065d0027c18cc009f00bb0027c003c009f004f0035c39fc00d70fc90035c19cc00d709590035c18a400d700db0035c189400d70ac50035c223400d700b90035c1fbc00d707f10035c02cc00d700a7032a4013e0c7e004f80138013e0062004f82768013e0d26) (ReplayFast.packedGroup 2 0x14f0fd50053c18c4014f06350053c190c014f063f0053c244c014f06d90053c18dc014f066b0053c1974014f06330053c194c014f000f0053c009c014f0b510053c41b4014f09290053c02b410fd006b831f801ae09da006b86b0801ae1a5a006b8322801ae0c86006b8327801ae14c2))))
def a1 : List (Nat × Nat) := [(2,0x78038415a09e04a8244052021), (7,0x32f07101e20c001700b0042010), (13,0x7082c415a09e04a8244052021), (24,0x3b587101fc0f803e81b0092029), (39,0x1c407e03e01e20ed070835019c0cc064030015a09e04e022810807d02c00f805202100a004001c00c), (53,0x76b0e204001f40f8076030015c09904502100fa07603701b00d005c02c00f805402900a004001c00c), (83,0x1da83880f106703301900c003e81d80dc06803200f805802a014808402000e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e3005dc16ec124500b58765802d61b0e00b58186802d6139e00b5835c802d60c7600b583028355201630ecb0058c166c016305870058c159401630b810058c30cc01630d870058c0c34016309cf0058c1ae40163063b0058c3554016303010058c09bc016307a50058c1cec016303190058c386c16c100398826800e6003e003986cf800e61bb6003986e2800e615ce003987ea800e60c620039831a800e60d2600398496800e60c8a003982cd800e61b46003984c2800e60c8600398320800e60c7e003981cc800e60746003981e5800e61d9a0039807f800e60a4a003980ce800e6038200398619800e60e76003981df800e604d600398137800e60e3a00398649800e60af2003982c3800e60736003981c5800e601620039801c802d61d9600b584c0802d6162e00b58335802d60cba00b58337802d6061a00b586aa802d6139e00b5831d802d6010200b5809a833620073104d001cc2b9c00730399001cc1cec00730397001cc191400730641001cc30cc00730d9f001cc371400730985001cc1bec0073038f001cc0f2c007303b1001cc0e7c007300a7001c402c6209a00b1831f802c609da00b1882f802c60c6600b1831b802c611c600b18470802c60db200b18060802c6122600b18327802c601ea00b18066802c61ed200b18096802c6101200b181de802c601ae00b183bf818ea014f03090053c0c34014f02ef0053c1d54014f0c890053c0984014f0b070053c1a1c014f05eb043c400e6209a003987ea800e60c620039831a800e60d260039831f800e609da00398766800e60cde003984a3800e60e1a0039831b800e60cd60039832e800e6200e00398319800e601760039807a800e6001e003985f7800e6004e00398053800e601a200398001800e601b600398402800e615860039801c802c6016200b58261802d6101a00b5805a8205a014f09470053c18dc014f06330053c18bc014f03f90053c2b24014f0d37050f4007e209a001f86ed8007e1faa001f83188007e0c8a001f83218007e0c82001f81cc8007e0796001f81d88007e014e001f805b8007e01ea001f805c8007e162e001f811c8007e01d6001f807f8007e01c6001f80668007e01a2001f81dc8007e1296001f81f48007e07da001f800f80fe201c7104d0071c191401c70ddb0071c02e401c70b170071c08e401c700ff0071c0e6401c706430071c03ac01c709130071c02dc01c70da30071c0bdc01c7059b0071c18fc01c704ed0071c261401c706fb0071c190401c703a30071c3b3401c700e30080c1644020301bd0080c252c020300fd0080c16d4020305850080c1624020307750080c256c0203071d0080c16bc020305bf0080c1704020302690080c09b40203076d0080c38ec020302610080c22ec0203063d0080c082c0203063b0080c04d40203011b0080c313c02030d690080c3134020303c30080c35241e8d00e3805c8038e162e00e3805b8038e05ee00e3831f8038e09da00e381c78038e20aa00e3806d8038e0c6600e3831b8038e128e00e387b48038e165200e380948038e0c4e00e380718040611ce062a807fc2e1416fd00fd82c8803f602de00fd80de81dc201f30411007cc3f7c081500eb82cd803ae032200eb8390803ae192600eb82c2803ae04d610448071c3f7c01c702f70071c18fc01c704ed0071c008401c70b4b0071c34e401c700550071c3ae41a7500db83128036e0c5200db831f8036e09da00db81cf8036e0c5e00db80078036e0ce600db84a78036e00aa00db87578036e143e00db80948036e09ce07f4805cc3f5401730631005cc18d401730693005cc1b640173066f005cc18dc01730fdf005cc18cc01730ac5005cc18bc0173100f005cc18940173062b005cc18a401730627005cc19cc01730d3b005cc346c138d00b787ea802de0c6200b7831a802de0d2600b784c2802de0c9e00b78489802de0db200b78337802de0c6e00b787ef802de0c6600b78212802de201e00b78011802de081a00b7868d80fba0167092d0059c2ffc01670b170059c03340cdd00a788268029e1bb600a786d18029e05ee00a784c28029e0c8200a781cc8029e079600a7831a8029e0d2600a784968029e20ea00a780b48029e000a00a782c88029e210a00a780568029e130200a785ff8029e162e00a78053802ce0cba00b3828f802ce122a00b381dc802ce01ee00b3807f802ce1af600b38380802ce0cb600b381c9802ce140e06dc8056c1904015b05910056c346c015b09850056c1914015b02ef0056c08e4015b10810056c3f6c015b001b0056c05bc015b01a305bf4029e0c8200a782c88029e0c7e00a782768029e0c6a00a783498029e125a00a784c08029e17fe00a7858b8029e0cd600a7832e8029e0a3e00a7807a8029e14d600a7848a8029e01ee00a7807f8029e017600a780958029e1af600a7832d8029e0dba00a780568029e140e00a7840a8029e072600a781c381dc200d702fb0035c05fc0e81004f83278013e1852063c800dc2f0c0f95000580b480016210a00058831800160c820005883a800160b220005868d800161bb6000586d18001605ee00058322800160b360005869380016130a0005837d800160c86000581cc80016071e000582c2800160722000582ab800160aaa0005800d800161aa6000588418001610da000588498001616d6000580de800161296000581dc8001605e2000586b580016000a004f81778013e13ce004f84ad8013e2102004f83a68013e0c3a004f81c68013e0a82004f81c58013e009e006b838e801ae0742006b8134801ae04d6006b8136801ae04c2006b80358029e0d0e00a785838029e0bd608788035c0f4c00d7063f0035c13b400d706450035c190400d703a30035c0dcc00d710670035c364c00d703470035c1d1400d703c70035c1e1400d7072b0035c0f3400d703bd0035c0f0c00d700a70035c193c00d70a610035c01ac016707f70059c049c01670b510059c003c016706330059c2394016706370059c238c016708e10059c25cc0167002b0059c02b41101) (ReplayFast.packedGroup 3 0x1f88268007e0c7e001f83208007e0c86001f83228007e0df6001f84c28007e1bb6001f87ea8007e1b46001f82cd8007e0c62001f831a8007e0d26001f84968007e003e00398573800e61b8a003986cf800e6007200b180cb802c6047200b18765802c6130200b185ff802c6162e00b1831b802c60cd600b1832e802c6122a00b18319802c61af600b1882f802c60cb600b18337802c6016200b5838f802d6043a00b58135802d604da00b5805a80306164e00c1830480306035600c1852c80306170200c180d380306038a00c1812c80306048e00c1805d803061d5600c186aa803060eee00c1831d803060e9200c1807b803060f5200c1836e803060f0600c181e281ef201770589005dc1e8c0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1831f8034609da00d180688036e000600db85a18036e09ca00db82748036e202a00db83fa8036e024207b6802ac015413e500c181b784022016b063f005ac18d4016b08db005ac18c4016b062d005ac3a84016b0f6d005ac2544113500b1813b8372200730645001cc190c00730feb001cc217408f5001f81e58007e0762001f81cf8007e0732) (ReplayFast.packedGroup 0 0x34601ea))))
def a2 : List (Nat × Nat) := [(2,0x38415a09e04a8244052021), (13,0x7083401980b8058028013809904a0244110084), (15,0x19c0cc05682441000700368124052021), (28,0xe203c01980c004001c0098020), (39,0x3b587101fc0f803e81b00b0038), (42,0x4a009204101b80bc052024), (53,0x3841920b80500264128091), (83,0x3e01e20ec070837c1900be05c02dc1640b0054028013e09804b024411c084), (86,0x7101f80f107603841980ad0500264128091), (88,0x6f03501820bb050027c11c084), (89,0x1bb41f00f007001c00b2049), (90,0x1ab838812e06702b815009102080f805802a), (91,0x7101c00c004f02440f0021), (92,0x1c083880e00600278122021), (93,0xe203d41980c80520230110085), (96,0x1c407f83f41c20ad), (104,0x71010007902480a4040019), (117,0x7602ec1600ad050027412203b), (124,0xe2038018009e04e010004201c), (126,0x16e0a004c8250122087), (127,0x1d80bb05802b4122086)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd4100d3c18c4034f062500d3c19d4034f094f00d3c2314034f067900d3c2224034f004b0713405ee1f96017b857c81c1a024b063f0092c238c024b06330092c18bc024b062b0092c06cc024b0fd50092c040c024b0d410092c18c4024b06250092c19d4024b066b0092c2314024b06790092c1b64024b0e270092c244c024b012500bdc39d41f9d00158190800560bb6001582eb8005605da001581e7800560b12001581e880056049e0015832380056130a001584188005607ae001586e580056162a001581d380056047a0015811a800560472001580d3800560a4e001580bd800561f9600158422800560f1a001581dc80056002a025180d9809460732025186fe809461b3e025186e28094617f6025187e682cea002b03b9000ac191c002b063f000ac238c002b0633000ac235c002b0673000ac114c002b0487000ac11e4002b0435000ac120c002b00150128c18c404a30e250128c13e404a3011b0128c0bec04a3066b0128c049404a30d290409406ce1d9a01b3860c806ce013e01b38094806ce00ce01b38032806ce087601b3822f806ce092601b387138112a00cf04610033c113400cf043f0033c389c092d0065831f801961f3209ec800ac191c002b0d61000ac18fc002b08e3000ac18cc002b0ecd000ac19cc002b0453000ac121c002b0449000ac11e4002b0435000ac120c002b03f7000ac2544002b0bef000ac3894002b011b000ac1344002b04f9000ac012c002b0067000ac19fc002b0065000ac005413b101a781d38069e0c8e01a784c28069e0c8a01a784718069e0c6601a783178069e1d9a01a7857c8069e0e0e01a783c68069e077201a781c38069e02fe01a785ca8069e035a01a780d3806ce03660251848d8094604d202518128809b608a6026d84ac809b6090e026d821a809b60906026d81fb809b61fda04208134c191404d306410134c2b9c04d30c330134c361c04d30a3303bc409460c7e02518315809460c4e0251863f8094618320251804b80946013a0251881e80946129e09528127c0c84049f05d70127c0bb4049f023f0127c3974049f0b1504184066e0642019b82ed8066e0bae019b81768066e0662019b814e8066e04a6019b80cd8093e04a2024f81ee8093e0e26024f83238093e0c92024f811f8093e1c9e0f2880cdc0bb40337032100cdc0a740337025300cdc0cc40337057500cdc161c0337058300cdc176c033705d700cdc18440337064500cdc26140337024f00cdc279c0337083100cdc372c03370b1500cdc21c40337081d00cdc08d40337035b00cdc066c04d302730134c09a404db026d013bc0b5c04ef0d6d013bc16fc04ef05d103ae409b604d2026d8158809b6055e026d85ca809b61ad6026d83c6809b60b7e026d8148836ca04d30fcb0134c1f2404d30b710134c2e5404d302b1016a4094e0b66025382dd81c1a04a3024f0128c261404a306450128c0a7404a303310128c15d404a305830128c0c8404a305db0128c175c04a302ed0128c20c404a30b150128c08d404a302390128c066c04a3023b0128c09cc04a3035d0128c0d6c0ec1023b879e808ee04760251816a80946034e075880cdc22940337084500cdc066c05a9024f83208093e0c7e024f81298093e049e0872811dc3cf4047702d7011dc16fc047705d106b5408de049202378122821ca043b08bb03d64084e0eb2021382d881e3203ff0abf00ffc188c03ff063f00ffc004c03ff0b9700ffc3714158901fb83ce807ee0eaa01fb82b082dc20207062f0081c18ac020708df0081c19dc020706290081c35040ce500e586b0803960c7e00e58327803960c7a00e582788039602360064806ac035401cb09130072c3f7c01cb06430072c005c01cb0b0b0072c34b401cb063f0072c351401cb0d4d0072c22f401cb0ac70072c3acc01cb06350072c188c01cb06310072c004c01cb0b6f0072c18b401cb060d0072c271401cb06290072c03940207097b0081c040c03f70e2f00fdc26c41edd0013825f8004e002601fb85b781b020397023700e5c08ec1195008186e68020607ae008184c2802060c860081831f802060db200818695802061226008187f0802060c7a008180408072e121a01cb83f68072e02c2060a80dfc1644037f01bf00e5c0d140397075700e5c1e1c0397052d00e5c084c039705df04204049e0996012786b08049e1a5a0127843e8049e095e067c808ec18fc023b04f1008ec049c023b0145008ec388c023b011d07eb4071e076a01c782648071e098a01c785618071e1b360ac880dec190c037b063f00dec1c441fd1019d80fd8067605f6019d842d806760e96019d81c980676077e090080cac131c1339019385be8064e15ce019383228064e0626019381998064e1032019387548064e053e0ab880c8c18fc0323011b00c8c2cb4032307ed00c8c142c1a65016f85ed805be0f1e073280b5c34b402d7009b00b5c028402d70c5500b5c2a3c02d70b3300b5c2dbc02d70abf0311400260012016b831f805ae09de016b8696805ae1516016b856e805ae012e016b804d805ae157e016b84c3805ae151e016b8311805ae16de0c5480b3c34b402cf064500b3c190c02cf069300b3c24b402cf0ce700b3c217402cf0e2d062a405960df60165832080596038e016581a58098202a7019500a9c157c02a7064100a9c163c02a7064500a9c167402a70b7900a9c2ddc02a7086300a9c35a402a70d7f00a9c08740e3d014d8322805360c82014d8431805361ad2014d810e8306a025f06d90097c38a4025f064f0489404ae0df6012b8320804ae0c7e012b81c9804ae19aa012b82c880982024309810090c38a41ac9010d825b80436096609a48080c1914020306410080c09ec020306430080c07fc1ff500cb80658040617b20101828581f9200330d2d000cc190c003300190442403de1c7200f78094803de1a5a00f7831f803de0dbe00f7880282a2a01eb04e5007ac138401eb0c2303ef4038e09ca00e382708038e0c7e00e385668038e1b5e00e3865d83f6201b70d5b006dc24341625) (ReplayFast.packedGroup 3 0x9f0127c019c049f0f990127c093c04a308cb0128c10ac04a304370128c00ec0e09024f80948093e013e024f828c8093e1af6024f82738093e0c86024f87668093e078a024f82eb8093e049e025182208094611620251822d8094608be0251836c809461ed20251838280946008606e48127c0284049f009f0127c0274049f04e70127c13a4049f0d610127c190c049f063f0127c3b34049f0aad0127c27d4049f09890127c25e4049f066b0127c230c049f06310127c18b41c4901b38471806ce0c6601b38317806ce0c5601b38312806ce0cee01b3833a806ce0c5201b3833c806ce0c5a01b38713806ce118a063080d3c18fc034f08e300d3c18cc034f062f00d3c18ac034f0fd500d3c040c034f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3950127c3714049f0d1b0127c1e0c049f0fd90127c3a7c049f03bf0127c1254049f0b2b0248404960772012583228049611b60125834980496125a012581e780496024a024f8127809461bd2025181ec809461cfe0251875680946116a0fcc8127c139c049f063f0127c13ac049f06430127c238c049f06330127c18bc049f062b0127c3b34049f) (ReplayFast.packedGroup 1 0x49f0d410127c2b8c049f03b90127c2614049f06450127c190c049f08c10127c0d64049f))))
def a3 : List (Nat × Nat) := [(4,0x2e8071018004101f00c005e02000f806402c011), (9,0xafc03700f805c014004), (10,0x3d41e20ee073835019c0cc064831812204e), (12,0x71023805b0100074022005), (50,0x7102f007f03c81d00b0041), (51,0x38812c07f03381980ae05602a00fc04e), (64,0x1ac43880fd07c833010007603701700a8020), (101,0xb802000e206c0338184060011), (106,0x76a0e204b823c08003881b00cc06403081740a803801800bc05001f00e8040014004), (109,0x1ac42c00f804001fc0f206102d014009a020), (113,0x2e807102300250100070020008), (114,0x3b5871026c0fe07c00f804c016), (122,0x6af08c03800f205a0128080032008), (123,0x1c40bc8104040011), (128,0x7101fe0cf05782a413e096), (129,0xcbc1c406002b0058021), (134,0x8801c40c20300138080022007), (142,0x6b10e204bc10007d03c81c00c2055), (144,0x6b10e203c010207e), (146,0x1c407f03e01e80f1073836419c0cc064830015c0ac0540138082030), (147,0xe205840e805c02c0154070005), (149,0x17403880f605f029813c017), (151,0x6b10e203e0102071), (166,0x3880fd07203341920ad0548290118088), (169,0x71019a0c905682a413a08a), (178,0x7101ce0d705f02e014c087), (179,0x76a35797403880fc07c03c0082030017808003e004), (181,0xba01c40a080f806002f010007c01c004), (183,0xc005c02b81580a90530290120088), (189,0x1c407403901b00d406803301920c6), (200,0x35887102fc08003f81e40e006903201840bc03e), (201,0x1c407f83c41a00cf064827c12c084), (202,0x4700c205b01d808003a005), (205,0x3d41e20e7067832412204e), (206,0x11e07083701a00c905c026412203e01d808003e01d), (211,0xe203381980c005702b015004e02080c0042008), (217,0x5d10e204b019c0cc05702b015004e), (222,0x5540e204780fe061010007c022004), (223,0xf907a03601ae0b70560294132094), (227,0x5d00e203840aa015), (229,0xbf40f106082c4058028), (253,0xe8068033c1700b00548280122088), (255,0x2e80710180091011005c014004), (265,0x1d00d5068032418c088), (270,0x2020fe07d03e01e80f107003701800bb), (283,0x3c41ce0cf06482e416e037), (285,0xee07503a01a80d006783301920c6058826c12204e), (295,0xba01c40b004701fe0fc07b03b81c00db06c83381980c00488138082014), (297,0x1ea0e806a83401920c6)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd70092c1944024b045f0092c127c024b049d0092c3be4024b015d037e4035e07b600d781ee8035e0c9600d787718035e015600d783718035e1d0200d7872c8035e1eae00d783268035e209a00d7846d8035e1d9a00d7806c8035e122600d7831d8035e0c7a00d7828f8035e1e3600d787ad8035e012a00d787498035e1e1600d7806b82cf201b3064b006cc3b8c01b30e81006cc396401b30f57006cc193401b3104d006cc236c01b30693006cc3b3401b306d9006cc19bc01b3066b006cc18c401b3062d006cc18a401b30acf006cc189401b30095006cc2b1401b30ac3006cc026c01b300e7006cc2cc401b300d90092c1fa4024b08070092c3a0c1211001784898005e00be0017849b818ea002b08e3000ac18cc002b062f000ac18ac002b0321000ac0f14002b02ed000ac18fc002b0641000ac190c002b0985000ac3884002b0017000ac0e8c002b0da3000ac08e4002b087b000ac2c54002b075f000ac0f64002b03cb000ac0054024b00330092c222c024b009d0092c04a4024b014b0092c04940283062500a0c38c40283062900a0c18b40283063100a0c19ac028306d900a0c2aac0283091300a0c193c028309a9002f404960c7e012581768049606420125800b8049610f6012581ec804960c860125871080496002a012581e2804961b460125811c80496162a01258019804961116012580a58049601ce01258051804960ebe012581e5804961a4e012582eb8049602f6012581dc80496130a0125846d804960d2601258496804961abe01258766804961a8201258092805060c9e014183288050608760141822f805060926014184898050612ba014184498050612be0141801380506180a0141845e8050606e601418361805060cde0141806b8201a024b0e210092c0054024b0d410092c18fc024b02ed0092c0c84024b00170092c21ec024b03d90092c190c024b03c50092c368c024b02390092c2c54024b00330092c222c024b014b0092c04a4024b00e70092c0284024b009d0092c025c024b00990092c13ac024b06df0092c1d7c024b03cb0092c349c024b05d70092c05ec024b03b90092c2614024b06410092c236c024b06930092c24b4024b0ecd0092c0f3c024b0ec50092c00dc024b08b10092c19ac024b08c30092c18c4024b062d0092c18a4024b09510092c2374024b09dd0092c017c024b012500a0c3af402830a1700a0c274402830fd300a0c0d1c0283037300a0c0e340283079b00a0c09540283020b00a0c093c02830b8500a0c34fc0283038703b2404961822012584f48049612be08bc802fc244c00bf0b0d002fc22440c7500378321800de0c7e0037836c800de1226003785f8800de0c76003781b9800de1cb609468019c0f6400670e210019c2614006706450019c190c006708e30019c18cc0067062f0019c0f3c00670d370019c3e4400670d410019c18c40067085d0019c19ac006701290019c052c006706d90019c244c0067064f0019c2fc40067063b0019c3f5c0067037304a34005605da0015819080056002e0015811c800560ebe001581e58005610f6001581ec80056162a001586d1800561a4e00158322800560b36001582eb8005602f6001581dc800561c42001584c2800561ac20015837d800560c8600158320800560c7e0015800a800ce11c600338319800ce1d9a003381e2800ce0bb6003381e7800ce11ae00338339800ce08a60033823c800ce09020033821a800ce090600338242800ce0c6200338314800ce12a2003385f7800ce1af60033827c800ce0a3e00338614800ce0cd600338312800ce090e0033836c800ce15c6003381a3800ce06e6003383cd800ce08fa00338122800ce04160033806b800ce170a00338352800ce0282003380a2800ce029e00338535800ce102600338076800ce00be00338835800ce1a6600338507800ce072e00338092800ce0fc600338019800de006e018384b48060e0722018382c58060e0aca0183810f8060e15f2018381398060e0f1a018386638060e02fe018384be8060e20be0c8e8092c238c024b06330092c19cc024b06290092c1894024b08d70092c18c4024b066b0092c38cc024b038d0092c1adc024b07650092c0e64024b01830092c344407ed001787108005e130a001783218005e0c7e001784718005e0c66001787668005e0642001781e28005e0bb6001782eb8005e05da001781e78005e1e52001781d38005e047a0017811a8005e002e0125846b804960ce6012582298049608920125823c8049609020125821a80496090601258318804960c52012584a8804961292012585f7804961c4e012586bd8049609f201258268804960cd601258312804961cda012580258049600a20125836c804961c66012580768049613b20125868a8049614a601258372804961a66012581c3804960a2201258258804960d2e012583c680496097a0125835d82be2002f05db000bc0c84002f02ed000bc175c002f0f29000bc08d4002f023d000bc0e9c002f017b000bc0ee4002f0e21000bc2614002f0d61000bc1914002f0643000bc1904002f063f000bc0054002f08db000bc1b7c002f04eb000bc0494002f0ae3000bc372c002f0347000bc1c8c002f079b000bc1d84002f039d000bc0954002f03d9000bc0dcc002f088b000bc0264002f0097000bc026c002f009f000bc028c002f00e7000bc06cc002f0d41000bc093c002f04e5000bc13a4002f0391000bc0944002f03bb000bc16bc002f08c1000bc0d64002f0395000bc3714002f0783000bc3f64002f0ac5000bc0efc002f04c9000bc005c04cb069b0132c233404cb091f0132c230c04cb00d90403409461ad60251868c809460ed2025182df8094615920251871d809461426025181378094604ca025184be82b0a049f0e210127c3504049f0dcb0127c2b8c049f063f0127c13ac049f03b90127c1914049f06430127c3b34049f038f0127c093c04a30d6b0128c346404a305bf0128c2b2404a30e3b0128c1f7404a308bf0128c09bc04a30cd50128c36a40d89) (ReplayFast.packedGroup 3 0xac900a0c24c402830f9500a0c2afc0283062305b7404961c42012584c2804960c7e0125846d804961d9a012583278049609060125821d804960806012584898049609d60125836c804960cd601258318804960c5a012587ea804961f22012583148049618320125831280496012e0125804e804961c5a0f94806bc236c01af0693006bc24b401af0d5f006bc3b3401af0321006bc0f1401af05db006bc175c01af02ed006bc0f6c01af03dd006bc413401af064d006bc192c01af0e59006bc39a401af023f006bc3b8c01af0e5d006bc3ca401af0743006bc2c5401af075f006bc1b8c01af00ab006bc339401af0375006bc0e0401af028d006bc0f2c01af0ee9006bc2e4c01af038d006bc382c01af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf804d8033e012e00cf804c8033e159200cf855f8033e125600cf83118033e16de00cf85048033e1f2a00cf80678051611ba0145821c805160c5201458316805160c62014583358051614c6014585d5805161c7a100280a0c02740283009700a0c236c028306d900a0c245c0283066b00a0c18c40283062d00a0c18a40283062500a0c23740283) (ReplayFast.packedGroup 0 0x33e0c7e00cf82788033e028200cf84dd8033e02ba00cf80a58033e013a))))
def a4 : List (Nat × Nat) := [(10,0x7101e20ee073835019c0cc064831812204e), (11,0xe0617c07e02000f206c033019007803b), (25,0x7102020fc078833815c0910330138082031), (27,0x6b10e205042020fc07881e4082020), (47,0xe0617c07e02000f207203601980c803b), (103,0xba01c40a0833815009803c81c009c0410180080014008), (107,0x1c507883b81ce0ce066032412204e), (108,0x1c0838a0e0067033015c09c03c813807000e), (146,0x1c4078833815009804881e009c00a), (160,0x38107102820ce054026009c0380180080014008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2784718009e0c66002783178009e11b6002783498009e125a002781908009e078a002781768009e071e0027836f8009e09d60027806b8009e019e002780a08009e004e00ed87c8803b61bca00ed8318803b61a8200ed8335803b610ba00ed836c803b6025200ed80ae803b6122600ed8327803b60c7a00ed85f8803b6023600ed8196803b6134600ed807f803b612f200ed8292803b602e600ed858f803b6042600ed82d281e32004f03a30013c3884004f09850013c175c004f0d770013c363c004f03cd0013c238c004f06330013c0f14004f03cf0013c0e3c004f00270076c003c01d9002781768009e06420027846d8009e0d26002784968009e0bae002786bb8009e130a002780a08009e1bd2002780ae8009e0252002780508009e0c7e002782758009e0dbe002787108009e0c8a002783218009e0c82002782f68009e079a002784718009e0c66002783178009e0c56002781e28009e0762002780138050e11ba0143833a8050e08760143821f8050e0c52014386a08050e12ba014386548050e18d20143850b8050e0236014383168050e087a014381c68050e0c62014381968050e0cd60143807f8050e0e8e014384bc8050e02e60143839a8050e06f2014382908050e0426014383ac8050e0b86014387528050e104608cc80a0c0f6402830e7f00a0c0cb40e8d002783218009e0c7e0027836f8009e0142002783688009e008e0027801380506103e01418405805060d3e0141804e8050609d6014184c2805061ac20141846d805061d9a014181c7805060246014184898050612520141848b80506185e0141826a805061fe20141844c80506024a0141861e805061312014181ca80506095a0fee8091c028c0247063d0091c23dc01c900ed8766803b6183200ed80ae803b60dbe00ed831f803b6116200ed8215803b608c200ed822f803b6175600ed8617803b6023600ed869982c72019f06df0067c18fc019f08e30067c18cc019f062f0067c3b34019f03cf0067c3944019f00ed0067c3064019f00cf0091c027c0247015d0091c0f64024701b30091c019c0247012300a0c22c40283042b00a0c117c02830c2f00a0c046c02830d33058e4048e1d9a0123860c8048e0146012380508048e0dbe012383218048e0c820123831f8048e11c6012383198048e0c5e012383158048e11b60123834f8048e142e0123847b8048e157e012383118048e0246014184658050608960141861780506004e01418072824a2024700a10091c027c024706430091c18fc02470ecd0091c34540247003b0091c00b4024700270091c0f8c024704370091c2dbc024707050091c3d2c024704d70091c31541b5d00ed8471803b60c6600ed8317803b61ca200ed831f803b61a8200ed8081803b60c4a00ed84a7803b6036600ed833c803b600a20d14806bc388401af063f006bc0f3401af08e3006bc18cc01af062f006bc0e9c01af0239006bc0cfc01af00cf006bc350401af0103006bc189401af094f006bc06cc01af0679006bc01441a2900cf831f8033e09d600cf836f8033e11c600cf83198033e0c5e00cf83158033e1d9a00cf81e78033e183200cf874e8033e013e00cf80948033e02ba00cf83188033e00ce00cf83358033e12ba00cf87cc8033e173a00cf808d8033e163a00cf86998033e185e00cf85f68033e085600cf87cb8232a002b0ecd000ac0c84002b03c5000ac176c002b05d7000ac0bb4002b00d7000ac18fc002b0e21000ac0054019f03b50067c084c019f03870067c0604019f017f0067c2e54019f03890067c033c01db00ed0091c1b7c024700330091c0e9c024702350091c08e4024701a70545400ce1e52003383a1800ce162a003386d1800ce07b200338019837a201db063f0076c0e2401db01250076c13c401db0e210076c358401db06450076c190c01db08e30076c18cc01db0ecd0076c0f3c01db038f0076c235c01db06730076c11e401db04810076c10d401db03f70076c18c401db06290076c35ec01db066b0076c189401db06d90076c244c01db004b0076c3ca401db07430076c2c5401db086d0076c368c01db059b0076c404401db03d90076c18ec01db039b0076c254401db0bef0076c147c01db01230076c050c01db01490076c053c01db06810076c201401db09950076c130c01db00ed00a0c1b940283090f00a0c36bc0283106b05f54048e0ebe012381e58048e0e86012381ec8048e162a0123836c8048e09e2012380a08048e002e012380918051601da08048025c18a40097063f0025c0e9c009702350025c08e4009708d10025c254400970e250025c237c0097004b04444033e024a00cf87108033e0c8600cf831f8033e11c600cf83198033e013e00cf80948033e029600cf80678051611ae014583398051608f20145821a8051607ee01458318805160cd6014580a080516046a0145811c805161c4a08d080a0c1b640283091300a0c1d0c02830b1500a0c1d7c028303d900a0c18ec028303cb00a0c26540283089304874033e019e014181d3805061e52014183a180506162a014186d1800ca019f01250067c3884019f09850067c238c019f06330067c18bc019f062b0067c236c019f06930067c3b34019f00cf00a0c3f5402830d4100a0c18c40283062500a0c19d40283066b00a0c2314028306d900a0c244c0283014100a2c3ab4028b0ba9073e405060db201418489805061556014180a58050602520141805080506013a01418321805060c820141831f80506079e014184d480506161a01418699805061a6a01418656805060c760141855680506162a0141811a819e2019f014b0067c04a4019f00a10067c0274019f063f0067c0494019f04f10067c190c019f06410067c238c019f06330067c18bc019f062b0067c3b34019f03cf0067c0504019f09130067c033c028b062500a2c19d4028b062900a2c18b4028b063100a2c19ac028b08c500a2c2aac028b0bab00a2c26a4028b0b0d00a2c34cc028b0d3500a2c32b4028b063b00a2c2ab4028b0b1500a2c08d40cf1) (ReplayFast.packedGroup 3 0x2781908009e019e002787108009e130a002783228009e0c860027831f8009e002a002786bb8009e1b1e002781e68009e11c6002783198009e004e005383398014e08f20053821a8014e0906005382298014e090e005384a88014e09f2005385f78014e0236005380298035e01ae00ed8224803b61c4a00ed80288345201af0ecd006bc08e401af00ff006bc0cb401af033b006bc419409090053827c8014e11c6005383198014e0ce6005383148014e1d9a005381d38014e00a600d7846f8035e01fe00d781968035e067600d7883281212019f05250067c05cc019f02130067c2be40f19002787108009e130a002783228009e0c860027831f8009e0bae0027800a8009e1aee002786c78009e079a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed87ac803b6012a00ed8050803b602ba00ed80768050e01ae014383278050e08760143822f8050e0896014384948050e007e06d08076c236c01db04610076c10fc01db063d0076c113401db06d10076c00fc125100d7811f8035e023600d783f68035e077e00d787ad8035e03fa00d781c083d2200a701810029c08f41929002781768009e0bae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xed8325803b61dc600ed8055803b60dc600ed8740803b61cb200ed87ab803b6209a00ed8471803b60c6600ed8317803b611b600ed8766803b6064200ed81e2803b60e06) (ReplayFast.packedGroup 0 0xed8326803b61dd200ed81ed803b607ba))))))
def a5 : List (Nat × Nat) := [(10,0xf1077039c19c0cc064831812204e), (19,0x3880f107383381980c906302a012204e), (25,0x7102800f107703a81d00e406803381980b0048819809c041), (37,0x6340e203c41620a80488134052008), (41,0x1e20e806482a414c091), (103,0x1c407403901a00cc0648318122087), (107,0x17e07f03c41d00ce066032418a0c105702b013c09104001fc0f206e02a013807c037), (118,0x7141fc0f8078839c19c0cc06482b81580a804881b809c037), (145,0x1dac38814107f03e010006e01f00c005e026), (160,0xe7e0fe07c03c41d00d005802b4102041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118325800460bae001183898004607ba001181ed800460526001181e6800461b1e001186bb800460bd600118176800460eb2001181dc80046001600118764800461dc600118055800460dc60011858780046047e00118740800461cb2001187ab800460c9a001188268004611c600118319800460c5e00118315800461d9a001181c78004600220029837c800a60052002d875a800b61522002d817e800b605e6002d81bf800b60f9a002d8798800b61ad6002d82c3800b60aea002d8436800b616d6002d80d3800b6071a002d829f800b61636002d87ac800b6012a002d8016807e6012e01f9804d807e60cf201f9876b807e60c4a0ed480d3c1684034f0b9300d3c1d94034f028900d3c08841325002981dc800a607b6002981ee800a60526002987ab800a60c9600298326800a6071e00298774800a60286002981c6800a6005201a780168069e1e3601a7803e810a2005b0e810016c3964005b064b0016c1934005b104d0016c238c005b06330016c18bc005b0ecd0016c0254005b00970016c0284005b080b0016c00b4034f014900d3c0624034f046506bd400b61eae002d80168069e129e01a784a88069e0d8201a787198069e207a01a787ae818b2031308e300c4c18cc0313062f00c4c05240313067b00c4c234c0313046700c4c3b640c59002981c6800a61eae00298325800a60c9a00298826800a611c600298319800a60c5e00298468800a60cf20029876b800a6116200298215800a608c20029822f800a6081e00298316800a60c4a0029878b800a612d60029801e800a61c66002980aa826da002303210008c0054002305ed0008c014c002300270008c192c002305d70008c1c4c002303dd0008c0f6c002302930008c0f3400230d8f0008c35dc002305eb0008c0bb4002307590008c0ee40023000b0008c3b2400230ee30008c02ac002306e30008c3a0400230e590008c3d5c0023064d0008c413400230ecd0008c0e3c00230a310008c060c00230ee90008c02540023015d0008c00440053003d022f4004605da0011800a800460bda001181908004600a600118013800460c96001181ed8004607ba0011814980046047e001183ac80046079a001182eb800461b1e001186bb800460bd6001181dc800460016001187ab800460e2600118764800460306001180a180046071a0011832680046146200118771800460dc600118587800461cb20011846d80046078a00118050800460d3e00118008800a6084e0029820c800a6083e00298405800a60fc20029801480626008e0d9880c1c16840307023f00c1c0c84030705db00c1c0bb403070eb500c1c21dc030702f900c1c0bcc0307037f00c1c1f340307083f00c1c1d9c03070b1100c1c35ac0307058700c1c060c03130cdd00c4c0624034f078500d3c381c15350183830e83c82002300a10008c0c84002300150008c17b4002300530008c009c00230f570008c175c00230d8f0008c193400230d770008c28c40023064b0008c1c4c002303dd0008c0f6c002302930008c0f34002305eb0008c0bb4002307590008c0ee40023000b0008c3b2400230ee30008c1b8c0023023f0008c3964002308db0008c0f14002305db0008c3ba4002301430008c0e34002307e10008c00440307064f00c1c11bc030700470494400461eae001183268004614620011804d80046209a001185478004611c600118319800460c5e00118315800460c4e0011872c8004601420011834f8004615760011809480046012e001181dc8004607b6001181ee800460c96001187718004601560011858780046047e00118740800460e2600118176800461d8a001186bd800460306001180fe800462106001187e6800460e9a001181dd800460312001185c2800460caa001181c28004616de0011879b800460d0a0011833480046002209da80c1c3964030700a100c1c3d5c0307064d00c1c28c4030707e100c1c192c030705a100c1c3b8c030706e300c1c03640307091300c1c41ac0307063d00c1c3b6c08d9014385c98050e0eca014380fe8050e03f2014385c28050e0ef2014382e181cd2001703db0005c0f740017064b0005c3b8c001700ab0005c1b8c00170b0f0005c08fc001702930005c3a0400170e590005c3d5c0017064d0005c4134001703210005c014c001708e30005c18cc0017062f0005c18ac00170ecd0005c0f14001702ed0005c0e3c001701a70005c3ba4001701830005c28c4001700950005c02740017009f0005c0284001701290005c0574001701430005c3b140017003d0005c1a7c0017000b010fc0514043f0675010fc0f8c043f0431010fc232c043f0419010fc2afc043f003b010fc188c043f07e1010fc2dbc0dfd003d8740800f61eae003d8471800f60c66003d8317800f61dae003d8458800f608c2003d84b582d52001708e30005c18cc0017062f0005c18ac00170ecd0005c002c007b003d010fc0114088d000b86978002e0fc2000b800582b120307032100c1c014c030702ed00c1c192c0307023f00c1c069c030700ed00c1c193403070ee900c1c3b8c03070e8100c1c396403070f5700c1c4134030708e300c1c18cc0307062f00c1c3b3403070183010fc0524043f0f59010fc19ec043f044f010fc1114043f0095010fc3b3c043f003d010fc027c0e0901a7875a8069e10ee01a781bf825d20307064b00c1c3b8c030706e300c1c2c3c03070e8100c1c396403070f5700c1c19340307104d00c1c0c840307005300c1c238c0307063300c1c18bc030703c500c1c03b40307014900c1c10bc0307044f00c1c111403070f5900c1c3ba4030708db00c1c3b340307009500c1c02740307009f00c1c02840307012900c1c050c03070ec50026405260b1a014982b58052604ea025e80a2c236c028b0ecd00a2c0134028b0eeb00a2c106c028b0a9d0360401360d3e004d8268801361152004d86ff80136009a0145801f805160ff60145825883662028708db00a1c3b340287064f00a1c10ec0287045f00a1c112c0287092900a1c00fc1151) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2981ee800a607b600298149800a6077200298005800a61d920029811f800a61d020029872c800a61eae00298326800a6209a00298190800a600a600298471800a60c6600298317800a60c5600298766800a6078a00298176800a6071e0029875a800a615220029817e800a605e6002981bf800a60f9a002980c1800a61e62002986b5800a61372002982ba800a6034e002981c6800a60a7e0029858d800a61eb20029804a800a6012e0029804d800a6014200298014800b61e72002d83f0800b60c5a002d8024800b61c1206308014c3d5c0053064d0014c4134005303db0014c238c005306330014c18bc005306790014c3b5c00530625076a4004606420011800a800460bda0011802980046004e) (ReplayFast.packedGroup 2 0x60e0e06018382c68096a005b0e810016c3964005b0f570016c1934005b104d0016c238c005b06330016c18bc005b0ecd0016c3d64005b0f390016c0254005b062d0016c0284005b06310016c1f84005b00490704400a60e26002981c4800a616d600298325800a60bae))))
def a6 : List (Nat × Nat) := [(5,0xe283f81ec0f107383381980c905702b014c09104401b80b004e), (8,0x1e20e706703301920c6048822009c00a), (20,0x1c507f03e41ec0f1073836419c0cc06482b814c09104401b809c00b), (22,0x71419c0cc05b02b815009104201b80cc04e01c00bc01c00b), (30,0x38a17e07f035019c0ae03c81b80c805402700f805c010), (38,0xd5e12e09604a00e406e033019009a03e01e00e006002f01680a4014004), (161,0xf806c83501a00c906303041600ad053024411c088), (162,0x4b825812806702b013c07203701980c804e02680f807003001780a4014004), (164,0x1ec0c105d82dc14c036), (193,0x7141ec0c105b82c814c096), (196,0xeac12e07f03d819c0c105d82980c804e02080d805e00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2d004bc07cc012f0219004bc28a4012f05f3004bc20f4012f05470649402561b02079e803ec0f7400fb03db003ec361400fb0ef3003ec0f7c0c3d004980fb801261c1e0da0801ec0c84007b029d001ec21cc007b0759001ec0f4c007b03b904f04009e0642002782ed8009e0bae002780c08009e047a002786c083252002b05110800400460c5200118312800461f32001180948004601460011804f80046013a0011831f8004609d6001185f7800461c42001184c2800460c86001184898004617e20011858a80046047a0011811c8004611ba001184a88004612920011846f800461eca00118072800460dee001184ec8004610b2001186d580046096a001184bf80046097206c08005c238c001706330005c18bc0017062b0005c3b34001703210005c175c0017038f0005c0054001703cd0005c363c00170d770005c17ac001705ed0005c014c001700270005c0f6c001703dd0005c41340017064d0005c192c00170e590005c1c4c00170e810005c0a4c00170ee30005c1b8c001700ab0005c002c0023017f0008c0aac00230f310008c00b400230011001ec1184007b045f001ec3c6c007b003d0024c05740129001181ee800460c9a00118325800461cb2001183898004607b60011814980046055600118016800460642001180298004611c600118319800460c5e001183158004602fe00118798800461d02001187ab80046209a001187668004600520011800880252005b0eb50016c0dfc1dbd0029878d800a600fa04288008c0574002303210008c014c002308e30008c18cc0023062f0008c18ac0023064d0008c05fc00230f310008c0f74002302ab0008c2e54002303db0008c192c00230ee30008c02ac002306e30008c0a4c00230e810008c1c4c00230f570008c176c002302ed0008c0044005300290016c3ce4005b062d0016c18c4005b066b0016c1b64005b09130016c193c005b063d0016c3b84005b03bf0016c3d6c005b03810512400a602ba002981c3800a607b6002981ee800a60c9600298771800a6015600298371800a6047e00298740800a61cb2002987ab800a60c9a00298826800a611b600298349800a6125a00298381800a60b1a0029857f800a604be002980a4800a6072600298569800a60ade002982ba800a60b5e0029841b800a60052002d80fa800b603fa002d8597800b6051a002d8658800b619b6002d87ad800b60ef6002d8318800b60fd6002d83f6800b61ebe002d8335800b613420f408014c16bc005305730014c15bc0053009b0014c025c005300990014c08fc005308e30014c18cc0053062f0014c18ac005306270014c21ac0053028f0014c0dec005303810014c255c00530cdb0014c323c005306310014c18940053066b0014c18a4005308f10014c251c005306710014c241c167d0011805080046013e0011804e80046172a001181c4800460642001180298004611c600118319800460c5e00118315800460c9a001180bf800461e6200118325800461dc60011837180046161e0011811f8004607b6001181ee8004605260011872c800461eae0011882680046078a001182eb8004605da00118145800460512001183a380046079600118008800a6071a002985c9800a60d6e002986fd800a601da002981c5800a60052002d813a800b61de2002d8318800b61c12002d8283800b6028a002d8218800b61df608ca8008c19340023064b0008c0a24002300a10008c027c0023009d0008c2e54002303890008c0c84002300530008c238c002306330008c18bc0023062b0008c05fc00230f310008c3b8c002306e30008c2c3c0023023f0008c396400230f570008c0f14002302ed0008c1f84002300110016c2e4c005b00ed0016c00a4005b02750016c2aa4005b06310016c3824005b05070016c011c005b01450218400a601420029804f800a6013a0029846d800a61d9a00298222800a6085e0029823280132002300a10008c39640023080b0008c2e540023064d0008c192c002302890008c21ac002302870008c025c002308e30008c18cc0023062f0008c18ac0023017f0008c3cc4002303870008c3b8c002306e30008c1c4c00230f570008c4134002301a30008c004400530f390014c1f040053062d0014c18c40053066b0014c259c005301890014c253c1a41001180d1800461cb200118050800460fc2001185ca800460c9a00118325800460512001184358004605160011814380046012e001181ee800460556001180bf80046070e001187ab80046209a0011813a800460022002980c1800a6072600298569800a6105e002983a4800a60052002d8318800b60c5a002d8554800b60c52002d8705800b60c4a0c8e8014c0f6c005303dd0014c192c00530ee30014c02ac00530e810014c39640053064d0014c413400530ecd0014c38240053066b0014c011c005305170014c23c4005309470014c11c4005300dd04164004607420011872c800461eae00118766800460ae2001182b98004607520011835a800460f6200118776800460c620011870480046008e0011801f8111a001703210005c0054001705ed0005c014c001700270005c0f6c001703dd0005c192c00170ee30005c02ac001706e30005c08fc001702930005c3a04001707130005c39640017064d0005c4134001705eb0005c175c00170d770005c363c001703cd0005c3b34001703c50005c0bb40017038f0005c1d64001703b90005c002c002300110014c0e2400530b6b0014c00a4005b0ee90016c050c005b038d0016c14fc005b002d0024c1c0c00930aff0024c0524009303af0024c0254009300a10024c0574009301a70024c1f840093004900fcc011403f30e0900fcc18c411a901a7801e8117a005b064d0016c3ba4005b03db0016c0f74005b064b0016c3b8c005b00ab0016c1b8c005b0e810016c3964005b0f570016c4134005b08e30016c18cc005b062f0016c3b34005b038f0016c3d64005b002d00d3c0254034f0ed700d3c22c4034f046100d3c117c034f015d00d3c25ac16a9) (ReplayFast.packedGroup 3 0x1630076c01b401db04df0408403760db200dd8489803760c7600dd86b480376130200dd86c78037612ce00dd831480376174e00dd804c803760ce200dd813c803760c5e00dd831e8037615a200dd86ba803761c8600dd8650803761f4a00dd837a8037607a600dd87c5803760a3e00dd833d80376119a00dd80a380376029e00dd8409803760a0209ee804dc09e401370b8906db4026607ba0099837c80266042a0099879183c52012f064b004bc1634012f03dd004bc025c01330b89004cc3c9c01330f23004cc35ac0133022f06a14025e0c960097804b802661ad600998793802661492009986f182602012f058d004bc0714012f0de1004bc0974012f0ccf004bc171c012f0f19004bc35a4012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f006ec020c01bb0e59006ec0e9c01bb0ecd006ec0f7401bb03db006ec22ac01bb0713006ec3c9c01bb0a73006ec37cc01bb0f23006ec159401bb0533006ec3c9401bb06d9006ec259c01bb03a1006ec086401bb0e4b006ec1c8401bb0913006ec198c01bb063b006ec0f2c01bb0659006ec04dc01bb00dd0076c3a3c01db09a70076c056c01db) (ReplayFast.packedGroup 1 0x1bb0cb7006ec18a401bb0ba7006ec192c01bb0e4d006ec18bc01bb062b006ec392401bb0099006ec19c401bb062d006ec168401bb0089006ec391c01bb))))
def a7 : List (Nat × Nat) := [(5,0x78839c19c0cc064831812204e), (8,0x38198d038814107f03c41dc0e806802b812207f03c81a80cc04101e00c005e020), (10,0x5f00fa07903781ac08203b), (19,0x1e20e706482dc152091), (20,0x7f033818209e027010407e02f), (22,0x7c83d81e20d806a033018a0c10420138082030), (30,0x5e01e20e7068033c1920a604401f40f2041), (36,0x3841ac0c505d8274122086), (62,0xe283f81f80f007083701a80d00678280122041), (74,0x7503a01c80b805b82c0152088), (75,0x32e87141fc0e406d033817c0ba05b82c81600af056827c0e0036), (76,0x7141c80c105d82bc15a09f), (77,0x3b81c80c105782b413e084), (110,0x1c5072033815009f0480214082031), (211,0x38a17e07f03e01a80ce05701b80c805402700f805c010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38f006fc18b401bf0629006fc189401bf03dd006fc235c01bf0bcb006fc2f5401bf0ff5006fc3f0c01bf08d5006fc3fe401bf04f703584037607ca093e8069c3e8c01a709430069c3f94019306930064c250c0193066f0064c316c01930a1d0586403160a3e00c580a580316022a00c58680803160fce00c584fc80316126a00c580748249a017f0693005fc24b4017f063b005fc270c017f0913005fc24a4017f090b050e402be018a00af805f802be0cba08ce8048c0e9c01230a6905ef4022607b2008983238022607b6008981ee80226052e008981e1802260db200898489802260c7a0089878980226011200918316802460c520091831280246159a009185fb802460c9e0091827b80246015e009180488032601ce00c9809480326029600c980ae80326017a00c984a38032606f200c9831d8032616b200c984128032602620dea805ec3c4c017b00df005ec28e416a900af836c802be122600af8044802be0c5a00af8314802be0c4a00af8566802be17ee00af8327802be07b200af8323802be07b600af81ee802be052e00af81e1802be09fa00af827f802be09f600af846f802be0c7600af846a802be06f200af8492802be128e00af85ef802be11a200af806f802be019200af8309802be15d200af80ae83b82011306470044c0f0c01130f130044c1b64011309130044c0f64011306150044c185c01130caf0044c3a3c011300890057c13fc015f063b0057c0de4015f03770057c251c015f064f0057c39ac015f01610057c29b4015f06530057c2384015f00bd0057c036c015f00d30305402260c8e00898657802261d1e008981e1802261e260089836c802261226008981ec8022607b6008981ee80226052e00898044802be06fa00af8327802be09ee00af85aa802be02ba00908044c191c01130caf0044c3a3c011303c30044c3c4c011306d90044c244c011303d90044c1854011306170044c251c011300970044c193c01130bf70044c3f84011303770044c18ec01130b570044c058401130c490044c27ec07c10083865b8020e0c52008385d38020e0c5e008383158020e1c92008384928020e0ce20083827d8020e1cb2008383168020e195e0083857e8020e0106008981ee802260bc2008982ee80226074e008985348022605be008984a3802261316008983138022607b60089814b802260532008986ca8022607b2008981d9802260db2008984898022607be008981e1802260bb20089880c80226011200af831e802be00f200af8789802be012e00af8327802be17ee00af81bb802be159a00af84e5802be0c7600af833a802be0d3200af8279802be02ba0b66804bc2bf4012f0947004bc2a7c012f015d07354023e00f2008f827d8023e16ae008f80ae8023e02b6008f80488023e09ba0be48044c13ec011303d90044c1b64011309130044c2db401130ba70044c18bc0113036d0044c0dc40113063b0044c193c0113051f0044c28640113090f0044c2c4c01130ae50044c039c0113012d0044c27a401130a9f0044c19ec011303af0044c2f8c01130f0f0044c085c1e05008385d38020e0c5e008383158020e1c92008381ee8020e0bca008382f08020e0c2a0083830b8020e1cb20083865b8020e074e008388268020e0c96008380038020e0106008987cf802261a9600898591802261e12008980c680226074200898817802260112008f81ba8023e066a06e88044c2494011306290044c18b401130afd0044c1b64011309130044c0f74011305e30044c32bc011303c30044c1764011305d70044c18f401130f130044c0224011f063b0047c37b4011f0e170047c1734106d00898523802260c52008985d3802260ce20089827d802260c5e008984f880226026a008980aa8022602b60089869180226133600898036802260cf6008981c9802260752008987818227a000f0cb70003c18a4000f062d0003c2e9c000f062f0003c18ac000f0e490003c192c000f0e4d0003c391c000f008f0003c020c000f0e590003c0e9c000f0ecd0003c0f74000f03db0003c09e4000f00070044c175c011305d90044c0f0c011306170044c185401130f9f0044c2bf401130caf0044c159c011305e10044c0a5c011302990044c178c011301f30044c1b64011309810044c307c01130b890044c383401130df50044c244c01130aa10044c361c0113063d0044c37b4011309470044c1c9c01130f130044c18ec01130e530044c2a0c0113037f03274001e196e000783148001e0c5a000783188001e0c6a000783498001e125a000783258001e174e000783178001e0c56000787248001e0b42000780448001e1c9a000787238001e011e000780418001e1cb2000781d38001e0c4e0007804c8001e0ce20007806e8001e17120007804d8001e079a000786c78001e1b22000784c08001e162e000784e78001e14fe0007853d8001e1902000785328001e12aa0007848a8001e1af60007832d8001e09520007851e8001e02a2000780ac8001e02b6000780af8001e01da0007863c8001e0cae0007810c8001e0be6000786418001e0e3a000786498001e073a000782b88001e000e0097802d8025e0c42009781038025e0cf60097808f82a0200b70627002dc32dc00b70629002dc18b400b70631002dc18d400b70693002dc391c00b70b17002dc245400b70d7b002dc196c00b7092f002dc2aec00b70917002dc31cc00b70b6f002dc016c012f09e303114001e0c960007804d8001e1b1e000784c08001e14ca000783188001e0c6a000783498001e125a000786c88001e139e0007858b8001e12aa000781e68001e17120007804c8001e04f2000788268001e070a000780578001e16ea0007872f8001e16d60007832e8001e0e060007804b8001e031a000785a78001e181600078003804de09620137825a804de13920137865581f6a01db0b890076c192c01db02790076c3b3401db05050076c04f401db06650076c17ac01db05ed0076c320c01db03a10076c085c01db006d0076c2dac01db04db0076c33840cf5) (ReplayFast.packedGroup 3 0x3dd0076c178401db05dd0076c29f401db03c30076c0f3401db00ed0084c385402130def0084c191c0213010f0084c2b6c021308d10084c08d41de900ed81e6803b61af600ed8826803b60c5a00ed8314803b60c4a00ed8349803b60c9200ed846b803b6021600ed8084803b6021e00ed856d803b6161a00ed8468803b6046600ed843c803b61caa00ed85eb819ba01d306290074c189401d3038f0074c2f5401d30bcb0074c154c01d307ed0074c244401d303990074c197c01d309f10074c3b4c01d300e90076c244c01db0ec10076c2c3401db063b0076c234c01db01170076c300401db0d9d07fc403a60fd600e9809f803a6147a00e98330803a6190e00e98600818ea01bf104d006fc0e6401bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8df0076c237401db04fd0076c13cc01db04d10076c024c01db009f0076c045401db015d0076c23f401db0d7b0076c03b4023f07ed008fc1fac023f010f008fc042c023f0513008fc145c1001010f82878043e0a1a0a1e8085c1b740217065b0085c1acc02170cf1049340426046a0e548076c35ec01db104d0076c18b401db06290076c189401db) (ReplayFast.packedGroup 1 0x1db0fa30076c29e401db062f0076c18ac01db06150076c185c01db10270076c385401db06470076c29f401db06930076c0f0c01db062d0076c18a401db))))
def a8 : List (Nat × Nat) := [(3,0x71419c0a804f8240082031), (45,0x17e8aaa0f00540240082031), (65,0x1c5078839415e0a804f0240082031), (68,0x1ac438a10107f03c41ca0c0048010407c020), (71,0xd620c005d02000fe07d03701900bc05402080ec054020), (72,0x63407883b01d00d00678240082031), (75,0x65d0e283941c00c004001fc0f206e02080f8078020), (87,0xd600cc064014409e011), (94,0x6b10bf05801a808003f81e40c8061027811407c020), (95,0x1abc1f80f006001fc0f806a03201500a004f02080f8060020), (98,0x5041980c804001fc0fa07903881b80c805002780f0060011), (100,0x1abc1c00c003f81c80e206403001500a004f02080f8060020), (105,0x35783c01c00c003f81c80e206d03201500a004f02080f8060020), (110,0x33019007203201680ac054026012008a004), (111,0x32e07142800e1060027c10808001f00c0042011), (116,0x6af31a05f81a809f04001fc0dc06402f015009e04101f00ec042011), (118,0x32e07141e00e505602a013c07f02f010407c021), (132,0x1e20ec074033c15e091), (133,0x3ab1bb42e00f0066032010006e03501980c804f02080c005a029), (135,0x18008003b819c08203e01e00c0052024)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15900adc070402b701e900adc06e402b7053900adc3f8c02b70ba300adc33fc02b7075300adc29dc02b7015500adc0e2c02b70023070c405661b3e015981ee805660b62015981ed8056605260159856c8056620c6015985d38056619160159870a805660c96015980d080566073201598171805660fa60159809f80566199a01598315805660c4e0159832380566191a0159839e80566075e015980a8805661e620159867f8056602aa0159801180566159201598312805660cee0159833a805661c82015983148056601260159831680566013e0159805080566014a01598543805662062015987488056616120159836c8056612c6015984b3805661576015983338056616de0159832a8056615e6015980208056617d20159833c805661a5e0159826d80566050203f080aac367c02ab03dd00aac0f6c02ab029300aac2b6402ab0a8d00aac418c02ab0ba700aac322c02ab0e1500aac192c02ab01a100aac0e6402ab02e300aac1f4c02ab013f00aac191c02ab0c8d00aac251c02ab103900aac292402ab0e9700aac195402ab062d00aac18a402ab08df00aac237402ab0aa300aac010402ab04d100aac024c02ab009f00aac028402ab07ff00aac022c02ab038b075f4054621260b6280a7c18ac029f062500a7c19dc029f0f4f033d4051e11a20147856f83412027b062d009ec2974027b08d1009ec28d41135008b85468022e0d26008b81ee8022e07b6008b81498022e17f2008b84a38022e2072008b83778022e1e02008b83378022e1af6008b85248022e1d2e008b870e8022e0c5a08d08043c3854010f0d9f0043c192c010f01a10043c418c010f06470043c0f74010f03db0043c3234010f03990043c0f64010f00870045c022c027b008d009ec3e8c027b0025009ec0214027b0143009ec251c027b013d00a3c0b8c028f013f00a3c1f4c028f014700a7c1a4c029f0bf900a7c19bc029f0d7b00a7c1c34029f091300a7c3a9c029f033300a7c0c4c029f014f00a8c054402ab0d6b00aac292402ab029300aac305c02ab062d00aac235402ab103900aac3c0402ab0e9700aac18a402ab08df00aac055402b3039700acc073c02b30b6b00acc056402b7073d00adc0a1402b7028300adc234402b709bf00adc387402b7007307a8405660626015980f480566114e0159839f805660bfa0f3c80aac1cdc02ab073900aac2c9c02ab028500aac0e4c0289015181ec805461b3e015181ee8054605c601518742805460342015183e980546191a015182d680546182a015180e9805461cfa0151839c805460f86015185a3805461c1e015183b080546114e015182fa81c8a029f03d900a7c367c029f03dd00a7c0b8c029f033300a7c3a14029f031300a7c0684029f07d300a7c3234029f05b700a7c3e14029f0d6b00a7c340c029f05a900a7c1ce4029f0c1500a7c172c029f0e7d00a7c0b64029f0bb507a94051e027e014781718051e0342014786cf8051e07ba014786468051e0c6a0147853e8051e151a014787958051e0c62014786be8051e1ec2014786b68051e1ad60147811a8051e03a60147839c8051e164e014781c98051e028a014782e58051e05b2014784538051e05520147870781d4a028b07c500a2c1f0c028b059d00a2c0e2c179d013d81cc804f61c2a013d86cf804f60c96013d81ec804f60286013d8012804f6011a013d80d0804f620c6013d81ee804f607b6013d8646804f6027a014583498051611e60145853e80516151a0145847a805161e5601458731805161ec201458464805161ada014586b5805161b120145831c80516182a014580e98051619ce014586dc805160e720145859380516050a014586b9805160f220145836480516064a014582cb805160ea60145854b805161c1e0145865380516114e01458357805160b96014582bf81f1202870d9f00a1c2b6402870d8500a1c3694028702e103dc404fe047a0fdc809ec0f64027b0ce9009ec3ecc027b0601009ec168c027b0c15009ec35ac027b05b7009ec0a5c1d2901378646804de1c2a013786a0804de0c96013780d0804de20c601378323804de07ba013781cc804de070601378389804de1e4e0137847a804de1e8a0137829a804de115a013783e9804de1ada01378349804de074e0137811e804de046201378170804de058e0137809a804de15920137867f804de09ea01378011804de1f42013784a3804de207201378780804de17f201378337804de150e013786bd804de0d4201378316804de11a201378520804de18e2013781ec804de19d2013787d9804de1cf201378629804de182a0d6a809ac149c026b08ad009ac192c026b03dd009ac3d14026b0231009ac2124026b0647009ac0684026b07d3009ac0b1c026b02bf009ac0b0c026b02e1009ac0ecc026b0ba7009ac322c026b023d009ac0e9c026b08f5009ac1a4c026b03db009ac0a64026b0535009ac14cc026b0179009ac3c9c026b0713009ac3234026b0ccd009ac2ff4026b0595009ac2194026b08a3009ac412c026b0a6f009ac3844026b0e73009ac0ee4026b0393009ac168c026b0d6b009ac3ed4026b0fb3009ac074c026b0d8d009ac1f0c026b07bf009ac1734026b0793009ac35a4026b0d63009ac0f14026b0343009ac1e6c026b039d009ac04d4026f0093009bc3e24026f04e1009bc138c026f04eb009bc237c026f08d3009bc23b4026f062d009bc19c4026f0faf009bc2464026f003b009bc1c24026f0051009bc1c1408c501358537804d6174e01358050804d601460135809a804de113601378468804de11da013784ff819c2026b0115009ac039c026b0a5d009ac2a1c026b0faf009ac2604026b0b25009ac145410510131882e804c61ada07388096c1654025b01b90096c05d40ee10105827e8041609e60105850f8041601260105804e80416013e010583fe804161002010583fc804160976094c8055c041401570f750055c2b6c1e5500a98795802a607ba00a981ed802a6162e00a98485802a6015200ab80558123a023f0513008fc145c1001) (ReplayFast.packedGroup 3 0x16100b1c0d9402c70e8500b1c16a402c7072300b1c277c1f55016183c0805860682016181b9805860f36016184a38058615fa0d6880afc2e9c02bf062500afc18a402bf067b00afc3d0c0ce1015b870a8056e1b3e015b83258056e0342015b81cc8056e07ba015b81718056e0fa6015b809f8056e199a015b83238056e07b6015b86468056e15b2015b81498056e0116015b867f8056e0046015b85648056e1e86085480acc385402b30d9f00acc192c02b301a100acc0e6402b303dd00acc0b8c02b307d300acc04fc02b3106300acc2e9c02b30ccd00acc0f6c02b30c8d00acc0e5c02b301cf00acc074402b301d300acc2dac02b30c8b00acc35ac02b30ad900acc0a4c02b3029700acc35f402b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73900a2c2c9c028b07c500a2c1f0c028b03af00a2c0e4c028b0fe300a2c15dc028b03ad00a2c168c028b059d00a2c383c028b0c2700a2c33b4028b054300a2c1514028b03a700a2c08d4028b009300a2c1efc028b014500adc028402b700a300adc0ccc02b70fb100adc056c02c70d6b00b1c0acc02c705d300b1c057c02c70ac900b1c008c02c7) (ReplayFast.packedGroup 1 0xa2c3854028b0d9f00a2c192c028b01a100a2c0e64028b03dd00a2c0b8c028b07d300a2c04fc028b008700a2c418c028b0ccd00a2c3234028b015900a2c1cdc028b))))
def a9 : List (Nat × Nat) := [(67,0x6b027c13a0940488204082021), (69,0xe284b81c00d506602e815c084030013c07c030), (84,0xe283c01980c803f81c00be04f), (85,0x3ab07141e00cc06401fc0de04f), (130,0x155018008003601a008203e01800b4052024), (143,0x4b00f606b01e00c005a024), (150,0x1520a004f8264128087), (152,0xcf06282e014009f04d026412c08e), (154,0x7141800ac054828013e09d04c824410a041), (155,0x2e802a413e09d0488214082021), (158,0xcb812e05d02d815c0ac054013c07c030), (159,0x1e20cf054828013a091), (161,0x8003841ac0cf050027c13a091), (162,0x1e20de06e035813e09d04a0244082021), (163,0x75638198d02820b605702a010806402780f8070030), (167,0x1978c6c5d109d02e816c0ae05600f807801a), (168,0x1b00a004c825812208a), (170,0x1e20d505d027c13a09104502000c004101f00ec070021), (175,0xc6c5d10e284d81740b605702a0082016), (176,0x65d0e283fc1f40f607883b81d40de06302c414c060)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62500adc19dc02b7067500adc21640cf10159870a805661b3e01598325805660342015981cc8056607ba0159832380566058e015983e98056600c20159803c80566010e015988318056602b2015b80ad805d61ad6017586c4805d603a601758031805d604560175839c805d60f22017580dc805d6030a0175870781d4a02b703a700adc385402b70d9f00adc191c02b7064b00adc0b1c02b703cd00adc01e402b7008700adc333402b7062b00adc189c02b701a100adc418c02b703dd00adc0f6c02b70c8d00adc0e6402b703b500adc2a3402b70ad900adc0a4c02b7029700adc35bc02b70d7300adc1e4402b7018500adc1d4c02b70e0f00adc04b402b70ac900adc1bac02b7062500adc19dc02b7062900adc19e402b7062d00adc01dc02b7003b00adc292402b7103100adc1b6402b7096300adc259402b7098100adc251c02b7098b00adc244c02b70abb00adc031c02b7063d00adc199c02b70e1f00adc2dbc1481015981d3805661c2a015986cf805660c96015980d0805660732015981ee805660c8e01598163805660fa6015981e68056620c6015981ed80566191a015981ca8056609ea015980118056618ea01598031805661ad60159814b805661ade015986b98056615b2007f81ee801fe07b6007f8149801fe151a007f85d3801fe1916007f8323801fe128e007f8524801fe2072007f874b801fe0c5a007f852e801fe0caa007f877f801fe11a2007f8006801fe00fe09b28031c31d400c70b6b0031c0e9c00c705ad0031c074c00c70d890031c1ce400c70b270031c08ac00c70ca70031c14e400c707bf0031c1e4400c70d730031c274c00c705dd0031c179400c70d0f03574018600f200618043801861c2a006186cf801860c96006180d08018620c6006183238018607ba006181ed8018607320061837c8018610be006180e880186182e00618456801860b3a006186e38018616060061813f8018616d60061839c80186164e006186b58018612fa006181d78018604fa006180dc801860a860061829c8018607260061847c80186182a006182e6801860b96006180ac801860c2a0061816e801861bf6006184538018616c2006187e280186074e006181e68018616b600618138801860ae2006182b6801860752006184eb801860d5e0061866f80186078e00618191801861ad2006181e48018602b6006185648018600460061882380186160a006187868018609fa006180498018601460061808a8018600c600618030805d60a1e017580b1805d611e60175844a805d6023609f680b1c1a4c02c70b3d00b1c19bc02c70a3b058b4056e075e015b86668056e0c56015b85d38056e0c8e015b83128056e0cee015b83148056e0cf2015b833d8056e09fa015b83168056e0e2a015b83188056e19ae015b808a8056e0c6a015b857a8056e183a015b84138056e1bee0cc080acc367c02b303dd00acc0e6402b30c1700acc22b402b30e1500acc192c02b30dc700acc09fc02b307ab00acc068402b301d100acc1ce402b3039300acc2dac02b3053900acc151402b301b900acc09f402b303af00acc2c9c02b3059d00acc1be402b30ccd00acc18ac02b3106300acc2e9c02b3064700acc323402b305a900acc406c02b30cf700acc175c02b305d900acc0f0c02b305dd00acc179402b305e300acc214402b307a700acc211402b30a4b00acc0b6402b3027100acc337c02b301b100acc15b402b303a900acc024c02b3079d00acc028c02b3011500acc413c02b3102500acc2bac02b3002300acc3cbc159100798043801e61c2a007986cf801e60c96007980d0801e620c600798666801e60c8e007981ee801e6191a007981cc801e605c60079809f801e60fa60079803c805660b6e015986d2805661f0a015986b6805661ad6015986c4805660e7201598593805661f760159860a805660b96015981d7805661fc6015981d380566046a015980a28056610be0159813f8056616d6015987e28056603720159845380566079a015986be80566067a0159819f805660c2a015982f1805661512015980aa80566203601598011805660126015984a3805661a0a01598543818b202ab061500aac0f0c02ab0ccd00aac3f8c02ab062b00aac2e9c02ab0ac900aac189402ab067700aac19d402ab085300aac18a402ab067900aac13f402ab0c5f00aac0ff402ab062d00aac1c5402ab03ff00aac0fec02ab0f35057e405161b3e01458325805160342014581ee8051605c6014583e9805161b12014586b6805160f7e01458199805161f6201458453805161ea601458707805160ea6014580bf83cea00f30e15003cc367c00f3064b003cc068400f30399003cc0f7400f302e3003cc1f4c00f3013f003cc021c00f30ccd003cc18ac00f30627003cc418c00f30ba7003cc191c00f303db003cc323400f30145003cc35b400f3030b003cc0b4c00f30293003cc16c400f30c17003cc322c00f3007900aac073c02ab01ef00aac07ac02ab0ba300aac054402ab0e5100aac3cc402ab0cff00aac055402b3002300acc2b2402b3062500acc19dc02b3067500acc18a402b3067900acc18b402b3007700acc00ec02b30a4900acc40c402b30e9100acc024c02b306d900acc259402b3096700acc028402b300a500acc2b7c02b30abb00acc199c1da1007986cf801e620c6007985d3801e607ba007981cc801e61c2a00798325801e61ada0079860b801e61916007981ed801e6052600798546801e6076a00798185801e606260079809f801e6199a00798315801e60c8e00798646801e60f8a007983e1801e6137a007982bb801e61c1e007980c3801e6184e00798798801e619fe007980aa801e6004600798564801e60c4a00798720801e60c5200798316801e6149200798748801e60db2007984b3801e612260079831d801e60c7a0079803c805661f1a015980ae8024a02ab0d9f00aac0f7402ab039900aac385402ab064b00aac35b402ab0c1700aac0f6c02ab029300aac0c2c02ab031300aac323402ab015500acc01e41dfd) (ReplayFast.packedGroup 3 0x28100adc18f402b70ba1042a401060082015b86668056e0c8e015b833c8056e00ee015b85208056e1c3a015b86388056e00a2015b80398056e09ba015b82708056e15da07fe80acc367c02b3106300acc2e9c02b3006100acc322c02b3007900acc021c02b30e1500acc333402b3062b00acc192c02b301a100acc191c02b303dd00acc0f6c02b30c8d00acc0e6402b303cd00acc0b1c02b307d300acc056402b70b9b00adc3dc402b70bc500adc33cc02b7103300adc33b402b7038b00adc061c02b70b9500adc2e1c02b7102700adc3cc402b7073900adc0ebc02b7009300adc074c02b7009f00adc35ac02b70ad900adc0a5c02b70cff00adc35bc02b70d7300adc01fc02b7002300adc2b2402b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccd0020c18ac008306270020c191c008303990020c31d400830ac90020c33fc008306250020c19dc008306290020c18b400830a490020c40c400830e910020c1b64008309630020c2594008309670020c2604008309470020c262c008309130020c2aec008300590020c1a84008306670020c2dbc008306550020c010402b70c3f00adc0a1402b7) (ReplayFast.packedGroup 0 0x20c0f74008303db0020c0a4c008303b50020c2e9c00830c8b0020c38540083))))
def a10 : List (Nat × Nat) := [(32,0xe283c01dc0e006f03581aa0cc05d02c015809f04e826011c0840400104042018), (48,0xde06b02ec13e09d04a0244082021), (49,0xf007783781b60d606783141800ba05882b014009f04e826011c084), (60,0x78835813e09d04a0244082021), (63,0x1c507f03801aa0cc06002e815c0ac045021010006e0300104070030), (162,0xf106a03281800ba05b02b81580a004f827412e091), (170,0x1c507f03e01ca0e006002d815c0ac054026010006e02080f8060018), (172,0xef06f035813e09d04a0244082021), (177,0x1abc2e00f007002000dc06a033018008a030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18986cf806260c96018980d08062618ea0189802080626074e018980ac8062600c20189803c80626010e0189811880626031201a386b58068e1e4e01a385b58068e034601f38140807ce0382073c80d1c323403470d9f00d1c2b6403470e1500d1c0f74034703db00d1c0a4c03470cff00d1c33340347062b00d1c3cc40347106300d1c2e9c03470c8b00d1c068c03e7039700f9c07d403e7088b00f9c323403e70d9f00f9c2b6403e70e1500f9c0f7403e703db00f9c0a4c03e70cff00f9c07d403e7007500f9c0a5c03e7039900f9c192c03e701a100f9c31d403e7106300f9c2e9c03e70c8b00f9c029403e701f300fbc1cf403ef0ca700fbc36b403ef071900fbc398403ef05f70631407d6137e01f580118215203e700a500f9c027403e70c8d00f9c367c03e70ad900f9c385403e703dd00f9c0f6c03e7029300f9c33fc03e70ccd00f9c18ac03e70f3100f9c418c03e70ba700f9c322c03e703af00f9c0a1403e7017500f9c008c03e70ac900f9c215403e7062500f9c2d0403e7067500f9c136c03e708af00f9c18a403e70ddf00f9c145c03e7062d00f9c3ebc03e70a4900f9c25dc130101a386cf8068e07ba01a381ed8068e052601a3856c8068e151a01a381da8068e1c2a01a383258068e034201a383238068e191a01a381cc8068e0e6e01a384de8068e10ea01a381d78068e050a01a383d58068e0aee01a380498068e148601a380ae8068e1f0601a387ba840a203130e1500c4c367c03130ccd00c4c18ac0313004100c4c08c403130f3100c4c0e640313064b00c4c068403130c7500c4c0e9c0313106300c4c2e9c0313006100c4c322c0313007900c4c021c031303dd00c4c0f6c03130c8d00c4c16b403130c1500c4c074c03130d8d00c4c1ce403130b2700c4c0ebc0313039300c4c20d40313009300c4c14940313038500c4c02740313009f00c4c028c031300a500c4c06240347002300d1c2b240347062500d1c19dc03470b4100d1c19d40347062900d1c19ec0347062d00d1c19c4034704db00d1c2eec034709ff00d1c18c40347051b00d1c043c034704cd00d1c18d40347018d00d1c2644034707f900d1c20040347038b00d1c2bb40347004300d1c4124034703c306cc406360c6a018d880e8347a03130e1500c4c367c03130ccd00c4c18ac0313004100c4c08c403130f3100c4c0e9c0313008700c4c418c03130ba700c4c018403130c8b00c4c192c031301d300c4c06840313039900c4c16b403130d8d00c4c0ebc0313009300c4c027c0313073900c4c2c9c0313083500c4c14940313039300c4c0a1403130c1500c4c31d40313015900c4c01e40313064700c4c0f74031303db00c4c32340313015b00c4c398c031305a900c4c4124031308a700c4c0e2c0313103b00c4c172c031302b300c4c01f4031307c500c4c35a403130b0500c4c1eac0313104700c4c160c031303c500c4c18b4031308d500c4c18a4031308d300c4c237403130bbb00c4c134403130a3f00c4c146c031303d300c4c1ffc0313050900c4c145403130d7b00c4c1f34031308ef00c4c3e0c0cb5015b841a8056e050a015b81d78056e1c2a015b86cf8056e199a015b83158056e1e62015b81cc8056e0c96015b80d08056e18ea015b88318056e174e015b86458056e0c8e015b81ee8056e191a015b82eb8056e0bb2015b830a8056e0bba015b82f18056e2056015b84288056e114e015b863b8056e1d12015b83d58056e15120f828020c0564008300610020c01e4008300870020c385400830d9f0020c192c008301a10020c418c008303dd0020c0e6400830f450020c010402b7039500adc13d402b7002300adc31d402b7015b00c4c30fc0313028500c4c0a04031303af00c4c05d403130d6b00c4c3d84031301d300c4c17640313073900c4c329c17cd017586cf805d620c6017585d3805d619160175870a805d60c8e017581ee805d607b601758646805d6076a01758546805d615b201758149805d60d260175867f805d6128e01758744805d617f20175861d805d61dfe017584df805d61e0201758337805d61492017584a1805d61d8201758316805d602ba01758314805d601260175802c8237a02b7004100adc008c02b704f500adc0e5402b7006100adc01e402b7008700adc367c02b7106300adc385402b7064700adc0f7402b703db00adc323402b7015b00bac35ac02eb0a8d00bac2b6402eb029300bac1a4c02eb0cff00bac251c02eb0c9900bac40e402eb0e8900bac2fe402eb0f0100bac19bc02eb0a4900bac3a5c02eb0d7b00bac18b402eb06a100bac234402eb0a4106384056e1c2a015b86cf8056e0c96015b81cc8056e07ba015b87a28056e0342015b80208056e072a015b863a8056e16d6015b80118056e00c2015b803c8056e010e015b88318056e174e015b83238056e191a015b82d68056e182a015b80e98056e1b12015b87b08056e1e0a015b839c8056e164e015b81e18056e0c2a015b86768056e0f7e015b867b8056e204a015b808a8405a008301590020c0184008300790020c021c00830e150020c367c0083064b0020c0684008310630020c2e9c00830ccd0020c0f7400830c8d0020c0e640083004100adc35ac02b70f6100adc305402b701d300adc176402b7061500adc177402b7073900adc2c9c02b7039300adc056c02eb0c7500bac2b2402eb06eb00bac214c02eb0ca700bac20d402eb0be700bac33f402eb0cf700bac057c02eb00a304454056e1b3e015b81ee8056e1c2a015b83258056e0732015b87b08056e0bc6015b87a28056e1b12015b88318056e174e015b86458056e0342015b83238056e191a015b87b88056e206e015b880f8056e2056015b814283dea00830e150020c367c0083064b0020c0e64008303dd0020c3d14008301590020c0184008300790020c021c008301a10020c418c008303db0020c323400830ad90020c0a4c008305b70020c16c40083004100adc3dc402b708fb00adc408402b7057700adc3dec02b7097d00adc30fc02b701cf00adc07a402a1) (ReplayFast.packedGroup 3 0x1a386cf8068e15b201a3870a8068e07ba01a381ed8068e052601a3867f8068e1e4e01a388318068e174e01a386458068e199a01a383158068e0c4e01a383258068e034201a383238068e073201a385938068e040601a380e08068e072e01a3839e8068e0e6a01a381d78068e058601a383a98068e071601a380388068e012601a380508068e014a01a380458068e161201a380118068e157601a385648068e0cce01a383128068e0cee01a383148068e0cf201a383168068e007601a385248068e206201a387488068e154e01a3836c8068e12ce01a385b78387200e3062b0038c138400e304f50038c2b2400e306250038c19dc00e306790038c00ec00e306e10038c01c40ffd018981cc806261c2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64700d1c0f74034703db00d1c323403470f2700d1c2b640347029300d1c2dac03470cff00d1c068c03e70a7700f9c07d403e7088b00f9c028403e7011500f9c022c03e7002300f9c3a6403e70ac900f9c189403e7067700f9c18a403e7067900f9c18b403e7091900f9c292403e70e9100f9c00bc03e706d900f9c259c03e70e3704c04068e191a) (ReplayFast.packedGroup 0 0xd1c385403470d9f00d1c33340347062b00d1c418c0347))))
def a11 : List (Nat × Nat) := [(32,0xde06b02c013e09d04a0244082021), (56,0x63605d02b815809802080f807803b01c80c003400c), (173,0x2820fc07803b81ca0de06b035017e0ba05b02bc15009f04e826012e0910300104060021), (186,0x3f81e00d505d02d813e09d04c024410006002080f8070021), (196,0x1bc0d6057827c13a09804a0244082021), (198,0xd0e12807e03c01980b6036810405a029), (209,0x7803781aa0ba05702a413e09d04c02441140880400104060021), (250,0x3801aa0b604c010406c021)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8315801fe0c96007f81cc801fe0f22007f8798801fe1736007f81c5801fe00fe01ad8011806b6159201ad8312806b6031201ad833c806b6013e01ad803b8024a00ff03dd003fc0f6c00ff0293003fc2e9c00ff0cf7003fc191c00ff0c3b003f406260c5601898312806260cee0189833a8062610b2067880bac323402eb0d9f00bac0f7402eb03db00bac0a4c02eb0e1500bac0e6402eb0c1700bac33fc02eb106300bac2e9c02eb0c8b00bac0a5c02eb0ccd00bac18ac02eb064b00bac068402eb086100bac1b1c02eb102700bac3cc402eb020900bac081c02eb053b00bac35a402eb01f500bac1d4c02eb007500bac222c02eb038b00bac05d40313009f00c4c02940313002300c4c318c03130ac900c4c0f2c0313067700c4c2d040ff1015981cc8056607ba015983e98056616d60159883180566174e01598645805661c2a0159838c805661092015982ed805660bee015985cc80566074e0159811880566044a0159839a80566035a015985e6805660ade015982bb805660b46015983d580566148601598343805661636015980fa8056600ea0159844580566014a0c62808dc323402370e15008dc367c0237064b008dc01040237030b008dc0f74023703db008dc35b402370293008dc0e6402370c17008dc16c4023701a1008dc191c023702c5008dc1f4c023702cb008dc16dc02370061008dc068c02370cff008dc2dac02370a8d008dc0ed4023702cf008dc0b4c02370313008dc01e402370087008dc33340237062b008dc418c023709bd008dc21d4023707c3008dc1eac02370577008dc046c02b3084900acc0564031303a700c4c06b40313023100c4c089403130f3100c4c290c0313073500c4c0704031301f500c4c01d40313088b00c4c057403130f8300c4c3dd420510159870a805660f5601598646805661b3e015981ee8056607b6015981498056607320159860b8056619fe0159883180566174e0159864580566151a015981da805660c96015980d0805660fa601598666805660c5601598323805662066015985cc80566204e01598798805661486015981d7805660502015980498056602ba015987c1805661eea1028808dc0e2c02370d9f008dc0f7402370e15008dc192c02370d6d008dc0e6402370875008dc15fc02370577008dc305c02370313008dc0c3c023709bd008dc20ec02371063008dc323402370fb5008dc0c2c023703db008dc0a4c023705b1008dc068402370647008dc0b14023707d3008dc068c02370cff008dc2dac02370ba7008dc322c02370297008dc0b3c023702d3008dc0b2c02370ccd008dc18ac02370793008dc056402370cf7008dc046c0313103300c4c33b403130f3100c4c1cec031303af00c4c024c0313009f00c4c02840313008b00c4c008c03130ac900c4c18940313067700c4c19d403130859033c4046e1c2a011b86cf8046e191a011b88318046e07ba011b81ed8046e0c96011b86b68046e0526011b85d38046e0c8e011b81698046e059e011b814b8046e0342011b81cc8046e058a011b83e98046e16d6011b87da8046e0596011b860b8046e0626011b81878046e1076011b83c98046e02b2011b867b8046e1ad2011b81e28046e0616011b83d58046e0b62011b80d18046e19fe011b86458046e151a011b86668046e0c56011b80d68046e0f22011b81cf8046e193a011b81028046e0726011b80e08046e03e2011b83d08046e14ea011b85168046e02ea011b80fa8046e1c8a011b81e38046e0126011b80118046e1d32011b85dd8046e0d9e011b808a8046e1592011b808d806260cee01898570806261a2e0e8a80acc35a402b301a100acc082402b30dad00acc2f9c02b301f100acc06b40e69006180c380186039e0061878881e52008300790020c021c00830d9f0020c0f74008303990020c01840083004100acc05640313013500c4c062403e70d6b00f9c3c9c03e705b700f9c16c403e701a300f9c061c03e701cf03e14068e02a201a380dc82daa0313023100c4c0e9c03130d9f00c4c418c03130ba700c4c322c03130e1500c4c192c031301a100c4c33340313064700c4c0f74031303db00c4c0e6403130c1500c4c074c0313073700c4c1ce403130b2700c4c0ebc0313022700c4c0a14031301b900c4c3f8c03130e0f00c4c024c03130b3900c4c1f0c031300e700c4c04540313057700c4c0ef4031305cb00c4c1e540313109300c4c2dac0313074100c4c1d4c031308f500c4c0a64031303b900c4c0ecc0313102d00c4c293c0313102500c4c2bd403130c1d0404404d61c2a013586cf804d60c96013580d0804d620c6013581ee804d6191a013581cc804d60f22013587be804d6030a01358096804d6026a018985d9806261c1e018986e18062616d6018983a98062603a60189815a806260f2a01898731806260bb2084680acc010402b303a700acc05640313006100c4c01e40313008700c4c385403130d9f00c4c192c031301a100c4c418c031303dd00c4c32340313039900c4c31d40313018900d1c1e440347018500d1c068c03e70d6b00f9c305403e701d300f9c1cdc03e7073900f9c2c9c03e703af00f9c1efc03e7039300f9c329c03e7083500f9c405c03e7052500f9c027c03e700a500f9c045403e701f700f9c16a403e709d300f9c1ddc03e701f900f9c07cc19fd01f986d28303203e70e1500f9c418c03e7079100f9c061403e703dd00f9c16a403e709d300f9c1efc03e703af00f9c0e9c03e7064700f9c07cc03f30ac900fcc008c03f3094700fcc2c1403f30e8900fcc32cc03f30e0300fcc1acc093501f7830a807de05ba01f78453807de207601f782e5807de056601f783e2807de1ad201f782bf807de064607a080f9c418c03e70ba700f9c322c03e70e1500f9c333403e7062b00f9c192c03e703dd00f9c0e6403e7062500f9c19dc03e7067b00f9c19e403e704db00f9c2eec03e7003b00f9c0f4c03e7006d00f9c0f5403e7078100f9c1ed403e709d300f9c16a403e7104900f9c275c03e7038b00f9c0e6c0ffd) (ReplayFast.packedGroup 3 0x451003cc223c08e50061848c8018619c60061822e80186171a006185f480186161e06c08020c385400830d9f0020c192c008301a10020c191c008303dd0020c0f6c00830c8d0020c0e64008300870020c01e4008300410030c0c4c00c302c50030c35b400c3030b0030c0b2c00c302d30030c0b3c00c307d30030c0a4c00c305b70030c16c400c302970030c305c00c30061003fc2dac00ff01a3003fc33fc00ff011b003fc0e5c00ff01ef003fc07ac00ff0159003fc05d400ff007f00d6c2e0c035b103300d6c1d4c035b073500d6c0784035b020f00d6c080c035b020d00d6c365c19a5007f870a801fe20c6007f81ee801fe07b6007f8149801fe174e007f867b801fe19fe007f8645801fe199a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xccd003cc191c00f303dd003cc323400f30399003cc1f4c00f30dd5003cc40cc00f30f05003cc0e9c00f30185003cc1d4c00f30e0f003cc0e1400f301c3003cc0a8c00f30739003cc1cd400f30397003cc0e7400f30203003cc1efc00f31017003cc028400f300a5003cc045400f3014f003cc2b2400f30023003cc2c1400f30061003cc11ac00f3) (ReplayFast.packedGroup 1 0x3cc367c00f31063003cc2e9c00f30c8b003cc385400f3064b003cc0c4400f305ab003cc068400f3))))
def a12 : List (Nat × Nat) := [(32,0x35813e09d04a0244082021), (48,0xcbc1c509d04b81c00cc05d02d815c06002780f80760300168098034006), (60,0x3c01dc0e006b83401740ae054827c13a0980488200082021), (154,0x3c01740b1057027c13a09904a0244082021), (196,0x31b17442580ae05602a007600c), (209,0x36014009f04c8244114084), (251,0xe283b81bc0db06783241520a6050027413409704a0244110087)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93008dc168c0237009d008dc05740237008d008dc008c02370af5008dc307402370ac9008dc1b3c023709b5008dc2d0402370675008dc266407fd008d83668023619920efe803cc367c00f3064b003cc068400f303dd003cc0b8c00f307d3003cc362400f3013f003cc323400f30e0f003cc370c00f30b6b003cc1d4c00f301cf003cc408c00f306f1003cc0aac00f307c3003cc1ec400f307bf003cc240c00f305a303b4400360732000d870a800361b3e000d8325800360342000d8020800360622000d8036800360b5e000d82d5800360c8e000d81ee8003600f2000d804380036001a008d809a802361e8a0dc28043c367c010f03dd0043c383c010f01a10043c0b1c010f02cd0043c1f4c010f007f05b5401e61b3e00798831801e6174e007981cc801e61c2a00798325801e6034200798020801e6062200798036801e61916007982d7801e60b5600798666801e60c8e007981ee801e6191a00798292801e60a52007980e1801e60546007986c4801e61e0a0079839c801e600ee00798006801e6058e0079803c8021e1e560087867b8021e0b52008788298021e0d26008782f08021e06ce008781b48021e06d6008786818021e0f76008786cb8021e010e008d8685802360aee008d81d58023610ae008d87e1802360b2e008d83b48023619fe008d87d98023616c2008d83d9802360126008d81c3802360716008d804f802360312008d85e8802361592008d854380236004609468043c2b5c010f0a5f0043c32d4010f01e503dc401e60c8e00798325801e6058e00798294801e60c2a007985ca801e61036007986b9801e616c20079810181efa00ef0c8d003bc3df4184d006d842f801b603a2006d8456801b60e72006d80e182daa001b0e150006c367c001b064b0006c0104001b03110006c16ac001b01a10006c418c001b06470006c0f74001b0c8d0006c0e64001b006d0006c0f64001b008d0006c3e8c001b00250006c0214001b00770006c1494001b05290006c070c001b0d890006c1ce4001b03970006c01e4001b02e10006c0b74001b0e630006c251c001b0f2b0006c33fc001b0eff0006c32cc001b0a870006c3a5c001b10390006c340c001b062d0006c1954001b08d10006c234c001b000d0043c136c18c900798151801e60a5200798292801e60b560079816c801e61e7a007982ec801e60bfa007982d4801e61bf6007985ca801e61036007983c8801e6042200798101801e617c2007983df801e60b820780803bc385400ef0d9f003bc192c00ef01a1003bc418c00ef03dd003bc0e6400ef0e0f003bc01dc00f30b9b003cc1d4c00f3018503c8401de1b3e007781ee801de1c1e00778012801de1f46007781ec801de1c2a00778325801de0622007780d0801de20c600778323801de191a007781cc801de05c20077815f801de05ba007787d0801de1dfe0077803f801de1e56007780b6801de16d600778349801de0d9a007787a2801de19d20077862981e4200db0e150036c367c00db064b0036c010400db03110036c16bc00db05ab0036c068400db10630036c191c00db03dd0036c323400db03990036c01b400ef0791003bc3d1400ef0f61003bc176400ef0077003cc0afc00f300790043c383c010f007f05b5401e6191a007986cf801e60082007982d5801e607ba0079870a801e60c96007981cc801e620c6007983c8801e61ec20079830a801e605c20079867f801e60c8e00798161801e6199a00798315801e61e6200798648801e6174e00798645801e6034200798188801e61e8a00798782801e6012600798073801e6014a00798050801e61b12007980e1801e60e72007981cb801e600f2008786778021e00de0087809e8021e029e008785438021e1592008780118251a00df03990037c385400df0d9f0037c192c00df01a10037c0c4400df07390037c0e5c00df02e10037c0ecc00df03dd0037c16ac00df10630037c1e4400df0f610037c178c00df05e10037c185400df05d90037c3d1400df0f050037c362400df0ba70037c322c00df05af0037c191c00df03db0037c323400df0d030037c20dc00df102b0037c168c00df077f0037c32e400df03bd0037c1ebc00df03450037c164c00df0bb70037c2c6c00df03b90037c0ea400df006f0043c2974010f0a870043c3c94010f09470043c262c1011007982eb801e6035e007980f0801e60e6a00798426801e6048200798125832d200ef0f45003bc2d8400ef0b9b003bc33cc00ef053d003bc061c00ef0689016c401b61c2a006d86cf801b60c96006d8188801b60b5e006d82d5801b60342006d81ee801b6191a006d81cc801b600da00778170801de0fa600778819801de030a007783a9801de1c1e007780e1801de05460077839c801de05b2007787de801de1e7a007783eb801de0bb205a88036c367c00db10630036c2e9c00db0c8b0036c385400db0ccd0036c18ac00db06270036c192c00db01a10036c191c00db03dd0036c0f6c00db0c8d0036c01e400db02bf0036c0b7400db0cf70036c33fc00db00610036c383c00db007f0036c2dac00db03830036c04dc00db06250036c19dc00db06290036c19e400db062d0036c00ec00db0a730036c37cc00db0f250036c1b6400db09630036c259400db09670036c260400db09470036c23c400db0adf0036c2aec00db00230036c199c00db0b6f0036c290400db0c710036c01dc00db04dd0036c2fd400db00730036c1b8400db05030036401fe039e07948030c323400c30d9f0030c385400c3064b0030c0b7400c30f2b0030c1a4c00c30cff0030c191c00c302c30030c418c00c30ba70030c322c00c303110030c16ac00c301a10030c333400c303dd0030c0e6400c305250030c0e1400c301c30030c05c400c30d890030c3c1400c30e630030c1ce400c307350030c0f0c00c303970030c0e7400c302030030c1efc00c310170030c028400c300a50030c053c00c30ac90030c008c00c309470030c40e400c30bf90030c018400ff066f003fc3a5c00ff0d7b003fc38740885) (ReplayFast.packedGroup 3 0x11b809a8046e0236015983dc805661632015987c980566077a015981dc805661cfe01598049805660252015980a58056602ba0159809b8056602b20175846a805d6150e01758792805d61d1e017585ab805d616aa0f9a80acc244402b30a7d00acc0f0c02b30bd300acc35e402b3091300acc1b6402b30efd00acc242c147901378349804de125a0137873f804de0c7a01378602804de13a201378643804de1dca013784f0804de14d60137828681b7202370ba7008dc322c02370e15008dc33fc02370a5f008dc046c0f75013582c982b5a02370a7d008dc1a4c02370e15008dc33340237062b008dc3cc402370647008dc0f74023703d3008dc090c02370345008dc093402370e77008dc32d40237))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b803c8046e0546011b80e18046e0a52011b81ee8046e05c6011b83e98046e1e0a011b86c48046e20c6011b87288046e174e011b86458046e0c8e011b81ed8046e191a011b85cd8046e0ea6011b88248046e070e011b85ca8046e0bb2011b81e18046e14fa011b83448046e0d26011b816c8046e125a011b81e68046e0666011b819f8046e0f7e) (ReplayFast.packedGroup 1 0x11b81cc8046e1c2a011b86cf8046e0c96011b809f8046e199a011b83158046e1e62011b80208046e0b56011b82d78046e0622011b80d08046e00da))))
def a13 : List (Nat × Nat) := [(6,0xf005702a813e09d04a0244082021), (48,0x3801ae0d105d02b815209f04e82601220870400104060021), (54,0xde06b82ec14009f04e825012208e), (55,0x2c013a078035c1a20ba05b82b81500a604f827412c0910400104076021), (59,0x3c015c09f04e8264122087), (60,0xf106f03681a80c005d02b814009f04e8250122086), (63,0x32815409f04e823811808b), (67,0xef06782a814009f04e824410c04f), (70,0x1c50bf03f81f80e00660320100076030013c07c03b), (141,0x1e20ae04f82741300940488230082021), (154,0x2000f9072835c18a0b7), (155,0x6af0be05e01fc0fc07c01f80c805c02c0104078038)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e58170807960b5601e5803c8079605ba01e58795807960d2601e5873c807961e8a01e581d380796075e01e5883180796174e01e5864580796199a01e5811880796050201e587f180796012601e5808a8079603c601e583ea8079603d201e581cb807960b5e01e58299807960f6601e583b480796077a01e580ae80796014a01e581148079607b601e5814c807960a4e01e5832380796058e01e5815f80796058601e581d98079603e201e5867f8079603ca01ef81e5807be1fce01ef8488807be1af601ef8055807be136201ef87d0807be162e01ef87ba807be015201ef832d807be15ea0a3c80f2c385403cb01e500f7c07bc106d01f18073807c61c2a01f186cf807c60c9601f18170807c6191a01f1816e807c61e5601f18349807c61cf201f181d9807c60c8e01f181cc807c602a201f187c3807c6077201f187d0807c615ea01f1860e8202203df0e1500f7c33fc03df0c6300f7c270403df067b00f7c008c03df06250564407960f2601e586b48079610ae01e583d780796069a01e581a781e6a03c70e1500f1c192c03c7039900f1c0f7403c70f4500f1c0e9c03c703db00f1c0a6403c702dd00f1c418c03c7064700f1c15dc03c705a300f1c384403c7102d00f1c2a1c03c70a4f00f1c18b403c7102500f1c18a403c7002300f1c1894159101e1870a807861b3e01e18323807860c9601e1800680786023601e1815f80786034201e181ee8078603c201e387078078e00fe0b6a80f0c0e6403c30e1500f0c367c03c3064b00f0c068403c3004100f0c0c4403c3006d00f0c003403c305ab00f0c362403c3028500f0c16bc03c3011b00f0c0f7403c30e6300f0c176403c3083700f0c178c03c305e100f0c191c03c302c300f0c418c03c30ba700f0c322c03c301c300f0c1ce403c3017300f0c06d403c30229039a405ce058e0173870a805ce0732017383b1805ce040201738677805ce2056017380f1805ce03c2077e808dc0e6402370d9f008dc0f7402370e15008dc192c02370041008dc16ac02370079008dc418c02370ba7008dc068402370311008dc01b402370c8b008dc16bc02370ccd008dc18ac02370c8d008dc1f4c02370d89008dc0ebc02370285008dc0a040237011b00b9c14a402e701c300b9c0a8c02e7073900b9c0e5c02e7017300f2c3cac03cb05a900f2c1a4c03cb05d900f2c0f0c03cb05e100f2c178c03cb092d00f2c1a2403cb083700f2c0b6403cb022b00f2c3dc403cb103300f2c1d4403cb0fbb00f2c2f1403cb0f3100f2c409c03cb01e100f2c1dfc03cb038700f2c01f403cb0db900f2c33fc03cb009300f2c027403cb00a500f2c057403cb01ad00f2c18b403cb062900f2c234c03cb062500f2c237c03cb08dd00f2c136c03cb08af00f2c2b2403cb088900f2c377c03cb051700f2c008c03cb002b059e406b61e5601ad8349806b6125a01ad86dc806b6078601ad870a806b60c8e01ad81ee806b607b601ad8823806b6150e01ad8792806b6004601ad84c0806b61cce085280b9c16ac02e70d9f00b9c0f7402e7061500b9c038402e7022906fd4046e0b56011b80d08046e1b3e011b81ee8046e0fa6011b86c48046e0622011b82d78046e1c1e011b85b58046e039e011b86e18046e1f7e07c28070c070c01c30173039a401e605c60079819b801e6046a0079853383d82001b03990006c3854001b0d9f0006c192c001b01a10006c0104001b03110006c01b4001b05af0006c16ac001b03dd0006c3234001b000d003cc0b8c00f3013f003cc1f4c00f30d89003cc01e401c301170070c1efc01c300fd00704045e0342011781888045e03860117839c8045e0546011782948045e05c6011783e98045e0b56011781998045e1a060117816c8045e1e7a011782ec8045e0bb6011782d48045e109a011785ca8206a01c3011b0070c0e2c01c303990070c385401c30d9f0070c192c01c3013f0070c333401c3062b0070c3cc401c300410070c16ac01c305af0070c0c4401c301a10070c01b401c300790070c0a8c01c301c30070c0f7401c302e30070c1f4c01c30f050070c362401c310630070c394401c30ba70070c322c01c303b70070c191c01c303db0070c323401c307bf0070c06b401c301170070c18c401c300e100f2c18d403cb0b4700f2c279403cb034500f2c164c03cb05a900f2c33fc03cb0a8700f2c3c9403cb0e9100f2c2b5c03cb087700f2c1b6403cb096700f2c251c03cb03d900f2c244c03cb0b4b00f2c18f403cb063b00f2c05741f19011782948045e199a011787288045e174e011786458045e0c8e011783168045e11aa011780ba8045e0c52011784688045e013e011780288045e11be0117848c8045e0126011785a58045e073a011787d18045e0e6a011785ca83bfa01c30e150070c333401c3062b0070c3cc401c305290070c418c01c30e510070c2e9c01c30c8b0070c192c01c306470070c18c401c306350070c1a4c01c30e770070c024c01c3009f0070c070401c30ac90070c008c01c309470070c19bc01c30bf90070c2a1c01c30afd0070c29fc01c30a650070c1c3401c30d7b0070c2e5401c3081b0070c247c01c30ea70070c401c01c3020b0070c0384022f0691008bc2884022f011704da407060c4a01c180c4807060ce2062880d6c0e64035b0e1500d6c367c035b064b00d6c0684035b004100d6c0c44035b05ab00d6c16bc035b006d00d6c01e4035b01c300d6c1ce4035b011b00d6c078c035b038b00d6c04fc035b0ccd00d6c18ac035b0f3100d6c0a8c035b052900d6c0f74035b02e300d6c1f4c035b0f0500d6c418c035b0e5100d6c2e9c035b0c8b00d6c191c035b0c8d00d6c3f04035b07b900d6c1f5c035b08b900d6c0f64035b05a900d6c024c035b05d900d6c0f0c035b009f00d6c0574035b068900d6c0b64035b03cd00d6c05d4035b0a8700d6c0564035b06d900d6c18f4122501758316805d611aa01758314805d611a20175846f805d610b208dc80acc0f7402b303db00acc2a1c02b30f2500acc3a3c02b30b5700acc2d540d95) (ReplayFast.packedGroup 4 0x1b03990006c3854001b0d9f0006c192c001b01a10006c0104001b03110006c01b4001b05af0006c16ac001b0ccd0006c191c001b03dd0006c3234001b000d00f0c01e403c3011b00f0c0b8403c302dd00f0c0b1c03c30f2b00f0c1a4c03c301e100f1c149403c70f4500f1c0e9c03c7023100f1c078c03df073d00f7c1b1c03df039300f7c071403df01bb00f7c172403df039d00f7c212c03df0cff00f7c1b4c03df0e7900f7c079403df088b00f7c028c13fd01e584e0807960cf601e58011807960c4a0ac880f1c003403c70e1500f1c367c03c7064b00f1c0e6403c703dd00f1c078403c70f4500f1c08c403c703a700f1c14dc03c7053300f1c323403c7011b00f1c0b7403c70f2b00f1c1a4c03c7092d00f1c0b8403c7004100f1c16ac03c7007900f1c418c03c70ba700f1c068403c7031100f1c01b403c70c8b00f1c0edc03c705af00f1c333403c7064700f1c0ebc03c7028500f1c0a0403c70e7900f1c365c03c70fe300f1c024c03c7011500f1c057403c701e300f2c1ecc03cb076900f2c079403df0e1300f7c162c03df0cff00f7c180403df0f8300f7c2ffc03df0fa100f7c2c5c03df09cf00f7c02a403df002300f7c2bd403df08bd00f7c311407e501e580f0807961b3e01e581ee80796073201e5864680796008201e5870a807960c9601e580d080796062201e5803680796001a01e5808d80796050a))
def a14 : List (Nat × Nat) := [(6,0x2a813e09d04a0244082021), (60,0x78835019e0c5057828013a091), (112,0x6b832418c0a604f824411c087), (139,0x7f83c41ae0cf066031415c0a8050027c122087), (141,0x6802bc13e09d04a0244082021), (172,0xcba1c50bf03f01f00d4066032010007f037019009e03e), (185,0x1fc0fa07a03b01ca0d106782fc1740b005782b015409d04d824411c0870278104078021), (186,0x19702580ba05702b015000c), (214,0x65d0e285f81fc0fc07803941c00cc06402d813008402080f8060021), (224,0x65e31b17442580ba05702b015000c), (242,0x31b038016c098042810406c021)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117829e80b62011b0d9f0046c0f74011b0e0f0046c01fc16d5008781cc8021e1c2a008786cf8021e20c6008780068021e0082008782ac8021e0c96008780d08021e07ba0087804380236011a011787078045e00fe0b6a8046c021c011b0d9f0046c418c011b0ba70046c01b4011b0c8b0046c0034011b055b0046c3854011b064b0046c0e64011b05590046c3624011b03af0046c35b4011b05530046c15cc011b057b0046c3334011b062b0046c0684011b06470046c0f74011b0c8d0046c14a4011b00630046c070c011b02a30046c1ce4011b02d90046c0774011b01df0046c0f34011b0b9b0046c1d4c011b10490046c0e9c011b03870046c2e0c011b0b950046c14ec011b0a7d0046c1e44011b0f310046c1a4c011b033f0046c045c011b09eb0046c1ee4011b0ad70046c1efc011b0cff0046c39ec011b0b1b0046c1ac4011b03d30046c0274011b015d0046c0234028b002300a2c2bd4028b0ac900a2c1b3c028b0c1d00a2c2d04028b067500a2c2664028b09b501ff4018e1b3e006383258018e1ada006380d08018e07ba006386b58018e03a60063839c8018e164e006380a28018e19da006380318229a010f006d0043c0034010f055b0043c3854010f0d9f0043c192c010f03990043c1564010f0d890043c0ebc010f0d6d0043c154c010f057b0043c1614010f05810043c0684010f10630043c2e9c010f0ccd0043c191c010f03dd0043c0b24010f02cd0043c021c02ab011b00aac35ac02ab01d300aac174c02ab05cb00aac0acc02ab073900aac2c9c02ab06bd00aac0e4c02ab054300aac33b402ab053900aac1efc02ab038b00aac0e9c02ab015500b0c177402c307a100b0c1e4402c30fe300b0c3a1402c30bcf00b0c0f6402c3036500b0c0584030b101700c2c008c030b009f00c2c07041591015582ad805561b3e01558325805560ab2015586c4805560aa6015582bd805560b0a015581ee80556191a0155836b805561ad2015580a1805560f220155819181e8202870d6d00a1c068402870d6b00a1c074c02870b2700a1c1ce402870d9f00a1c0f7402870c8d00a1c21cc0287032100a1c0d940287034300a1c3f1c0287014303bc4046e0a52011b82ad8046e1ada011b82ac8046e0342011b86cf8046e07ba011b86468046e0b5e011b80e18046e0d12011b839c8046e0bb2011b80ee84122010f0d9f0043c192c010f01a10043c0f74010f0e0f0043c33cc010f0b6b0043c1d4c010f01cf0043c31d4010f10230043c0adc010f01850043c1ce4010f05c90043c1e44010f06f10043c213c010f06150043c21cc1ad1006d81cc801b61c2a006d86cf801b620c6006d8006801b60082006d8325801b60ab6006d86b6801b60ab2006d86c4801b60aa6006d82b9801b60b02006d80d0801b60c8e006d81ee801b6191a006d837c801b603a2006d813f801b604fa006d839c801b604e2006d80368021e059a008782e98021e0bfa008786b58021e1072008783448021e0386008782e18021e11fe008780c38021e19e6008783a98021e0d7a008780c28021e198e008781af8021e0f22008783788021e055a07608036c003400db05530036c156c00db03990036c385400db0d9f0036c192c00db05590036c31f400db01a10036c35b400db01d10036c1ce400db0f530036c418c00db00410036c1be400db05730036c160400db02710036c362400db027d0036c09fc00db057b0036c161400db06470036c0b6400db00870036c17e400db01c30036c150c00db0ced0036c14e400db0d6b0036c3f1400db03550036c01b402370d7d008dc35a402370791008dc179c0f41006d81d3801b6079a006d8006801b60ab6006d870a801b61b3e006d8325801b60732006d82ac801b61b12006d813e801b618fa006d813f801b6075e006d82a9801b60af6006d82c2801b620c6006d8666801b60c8e006d81ee801b6191a006d82eb801b60c2a006d853e801b60bba006d83d3801b62036006d8349801b60f42006d819f801b6125a006d87f1801b60286006d830d801b61cfe006d8049801b602aa006d8682801b60046006d8316801b6128e0a868020c367c0083064b0020c156c00830d6d0020c156400830d890020c154c008301a10020c010400db0d6b0036c31d400db01d30036c2dac00db07390036c33b400db05390036c089c00db07530036c212400db08a50036c079c00db0267049d401061b3e00418325801061ada004186c4801060342004181ee801060082006d80e8801b618fa006d813e801b60e72006d8452801b60386006d87a9801b61c1e006d8679801b605b2006d83a9801b6030a006d83c8801b60de2006d830a835f200830d9f0020c192c00830d6d0020c3984008300410036c2dac00db07190036c212400db02a30036c17641b1500418730801061b3e00418325801061ada004186c48010603420041829480106030e004180e780106204600418679801060ea60041839c80106044e004180c280106028a07908006c3854001b0d9f0006c192c001b01a10006c418c001b03990006c0104001b05ab0006c16bc001b03110006c01b4001b000d008dc3984023701e1008dc3624023701e3008dc046c03cb084900f2c263c03cb084700f2c14a403cb102300f2c1ce403cb05fb00f2c370c03cb07bf00f2c3d4c1f6101e386cf8078e07ba01e386468078e05c201e387318078e0bb201e3838c8078e030e01e380e78078e1e2201e383d88078e0b46076880f0c367c03c3106300f0c0e6403c30e1500f0c192c03c301a100f0c010403c3031100f0c01b403c3000d00f0c398403c30ba700f0c322c03c305ab00f0c333403c303dd00f0c0f6c03c30c8d00f0c149c03c3071300f0c23d403c30f4500f0c0a6403c307d300f0c1c6403c3084900f0c1a4c03c303a700f0c08d403c3023100f0c089c03c30d6f00f0c0b8403c305f700f0c17fc03c30d8d00f0c1cf403c3039700f0c071403c301bb00f0c172403c30fe300f0c33fc03c301e500f0c1e0c03c3007500f0c318c03c30e7900f0c02940125) (ReplayFast.packedGroup 3 0x155802080556028a0155808d805561ad6015580e9805560e72015586768055604620155879880556074e01558159805560b96015582e9805560a520155832380556059a015582ac805561b120155814080556050a015581ee8055600f20155803680556075e015582c4805560b0201558646805560bae015581e1805560c2a0155853e805560bba015582f08055610a20155863b805560d26015583bf8055619fe0155873d805560ee6015583d5805560d62015586758055602ba015580ad805561f060155857a840a2028b055b00a2c35b4028b055900a2c3624028b01a100a2c367c028b03dd00a2c0234028b011700a2c0774028b073900a2c33b4028b022b04534045e1736011783a98045e0456))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b81cc8056e10de015b80498056e1f06015b80ad8058600460161824c80586094a0161823480586094601618250805860d72047280adc100402b7040700adc0fd402b7040500adc102402b706b901f940556001a015582a9805561c2a015586cf80556199a0155831580556010e015581cc805560c96015580d0805560ab6015586b68055620c6) (ReplayFast.packedGroup 0 0x56e1c2a))))
def a15 : List (Nat × Nat) := [(6,0x13e09d04a0244082021), (32,0xd006002b01560a004f827412a091), (49,0x3581a80d006503001740ae056028013e09d04c024410e084), (54,0x34017609f04e8244082021), (67,0x34015c09f04e8244082021), (70,0x6502a813e09d048823810c084), (139,0x6f034019e0ca06282fc15e0a00488238118087), (141,0xd7067832c14009f04e8254122087), (161,0xff078839c1c80d606a034019e0c906302fc14c0a004f8274130091), (162,0x1a00cf06502bc1540a004f827412a091), (170,0x72834013e09d048821c082021), (173,0x7f03f01f00f007003301740b605782a013e09d04c013c08203e01e00e0060021)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e10030c051400c3006d0030c36f400c307750030c080c00c30bc10030c2ef400c300610037c251c00df06ef0037c222c00df0a870037c18b411a5006d81ce801b61c2a006d8006801b61066006d86e2801b60c96006d816d801b605ba006d8795801b60d26006d8496801b620c6006d85d3801b605c6006d867b801b60732006d85c0801b6072a006d87a6801b6058a006d8782801b6199a006d8315801b61dde006d8170801b60b12006d82c0801b60b5e006d85d2801b605ea006d8294801b61086006d8681801b6106e006d83bf801b600c2006d8049801b609c6006d827b801b617fe006d8327801b60d96006d877b801b61226006d8337801b60042006d85008105a00c30e150030c192c00c302db0030c418c00c30ba70030c0b8c00c302dd0030c33dc00c30ccd0030c18ac00c300a10030c045400c310250030c008400c30ac30030c189400c306770030c18a400c306790030c24640ce10041870a80106001a004182de801060a6a00418419801061b8a004183258010605b60041816e801061e5600418349801060732004186e08010603d2004185dc801060bb2004185c080106072a004187a680106058a0041878280106199a004183158010620c60041877780106157a004181618010605c600418170801060b12004182bd801060b02004181cb801060f22004186fc801060a52004180eb801060a8e004186de801060eda004183a780106028a004180e6801060f7600418020801861a06006181a280186106e0061845b840aa008303c30020c38540083064b0020c0b6c008310630020c2e9c008302e30020c0b7400830cf70020c33340083062b0020c3bbc008302e10020c1efc00830fe30020c0d94008300930020c395c008300a50020c0454008310250020c053c008300210561400361c2a000d81cc80036191a000d86cf8003607ba000d8323800360c96000d866680036174e000d8831800360342000d831580036001a004182c2801060af6004182ac801060ab6004182a9801061b12004186b680106075e004180208018605c2006181718018605ba006185dc801861e56006182eb801860bba006183498018600da0061867b80186010e0061808d80186072e006180e78018603a2006180e98018603d2006180ef8018616d6006186458018619fe006186b580186028a00618030801be0f22006f8798801be19de006f8049801be0142006f8052801be01ce006f803780556027a015580a780556150e01558564805560046094680a2c0f64028b09eb07d94046e0e72011b85938046e0236014580da805160f22014583d0805160a860842808dc28bc02370e1b03a74021e1c2a008786cf8021e191a008788318021e0c96008780208021e05ba008785d38021e05c6008780368021e19ee008787958021e0d26008781ee8021e001a008785dc8021e0786008782eb8021e0c8e0087815f8021e05c2008782ad8021e0732008782ac8021e1b12008781d78021e1ada008782a98021e0b12008782bd8021e199a008783158021e0342008787078021e03ce008780ee8021e035e008780d88021e0e72008785938021e1d0e008781c98021e0386008787988021e1ad6008783b98021e0f0a008780438046e04fe011b85528046e1cf2011b84288046e2036011b80498046e176e011b808a8046e02ba011b88128046e035a011b80118046e15ea011b87c08046e0c5a011b83678046e183a011b854283a2a010f0ba70043c33dc010f03af0043c0f74010f0c8b0043c1efc010f105b0043c0d8c1445006d870a801b61b3e006d8325801b607ba006d8006801b60082006d85dc801b60bb2006d8323801b6058e006d82ad801b61ada006d81cc801b60ab2006d86c4801b60342006d8831801b604fa006d80368021e1c1e008780ee8021e030e008780d88021e0e720087838c8021e0a8607628036c021c00db0d9f0036c418c00db0ba70036c003400db055b0036c385400db064b0036c0e6400db05590036c362400db027d0036c322c00db02850036c0f7400db00410036c2ee400db05e10036c177400db05d90036c0b7400db06470036c0afc00db05530036c162400db057b0036c161400db05810036c068400db006d008dc1af402370529008dc074c02370719008dc20dc02370173008dc1dfc0237023108154021e1b3e008788318021e174e008780068021e0ab60087870a8021e0c96008781cc8021e0ab2008786c48021e04fa008786458021e050a008781ee8021e0082008785dc8021e0bba0087816e8021e0c8e0087815f8021e1ada008782a98021e0af6008782c28021e0342008780ef8021e03ce0087839c8021e00da008780e18021e0a860087829c8021e1ad6008783d08021e05fe102a8036c023400db02270036c08b400db07310036c1bc40e9d0041870a801061b3e0041832580106001a004182ad801061ada004181cc801060ab2004186c4801060aa6004182c0801060342004181ee80106010e00418020801b61c1e006d85b5801b6039e006d863a801b61f7e06bc8020c0e6400830e150020c367c0083064b0020c0034008310630020c010400db00870036c051400db055b0036c156400db0d890036c0a0400db02850036c0f7400db00790036c2e9c00db006d008dc322c023703af008dc35b402370553008dc16240237057b008dc160402370ccd008dc18ac023701a1008dc191c02370c8d008dc046c02ab0d6b00aac074c02ab05d300aac172c02ab02b300aac1ce402ab06bd00aac0e4c02ab0ced00aac0e2c02ab03a700aac08c402ab0f3100aac055402b706d700adc35a402b7071b00adc0f1402b7077f00adc01f402b707ab00adc056c02db07cd00b6c0f4c02db018500b6c024c02db0b4b00b6c3e8c02db0c9f00b6c05b4094d018585d38061619160185870a80616199a01858315806160c8e0185804e80616013e018580518061602c20185831880616208e018580118061615920185833b8061616820185833a80616031a07f880b0c18b402c308d500b0c27bc11a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd410030c1b7c00c309850030c34b400c306450030c190400c305890030c15cc00c3057b0030c161400c303b30030c003400c303990030c16e400c308330030c35ac00c305250030c14ac00c3052f0030c071400c300610073c0b9c01cf02ef0073c361c01cf02e10073c0c7401cf0d3d0073c0c6c01cf02eb0073c1dac01cf073d0073c39bc01cf07cf0073c0e3401cf01ab0073c296401cf03cb0073c291401cf006d0073c1ccc01cf0c910073c31ec01cf009f0073c06cc01cf00870073c260401cf09cf0073c2ffc01cf06370073c312c01cf06530073c4234085900878513826c200df06430037c18bc00df01030037c24640cf1006d812b801b60f76006d8345801b60d1e096c8030c35ac00c301c50030c1db400c3068d0030c0b9400c302e90030c0b6c00c302b90030c1f3c00c30a5f0030c1ebc00c30d750030c0d2400c302610030c1eec00c305f1034540106001a0041870a801060b7a0041829a801061066004186e2801060c96004181708010605b600418020801860b9e076c8020c161400830e150020c0034008305bd0020c14d4008308330020c37140083064b0020c2ee4008305dd0020c15ec008300410030c05f400c307a10030c0e7400c303990030c370400c301e90030c2d8c00c302db0030c0b7400c30f2b0030c1a4c00c305e10030c0f0c00c305d90030c175c00c310630030c2e9c00c302e30030c33dc00c30b810030c0e5400c30f4d0030c0b1400c30f050030c2af400c3) (ReplayFast.packedGroup 1 0xc30e150030c3f5400c306310030c18d400c306930030c24b400c3063f0030c13ac00c30dc50030c2b9c00c3))))
def a16 : List (Nat × Nat) := [(6,0x9f04e8244082021), (32,0xd106282b813e09b04a8244082021), (48,0xe203e81ba0da06882b815409f04a8244082021), (54,0x1bc0d806b83381900b805b82c015c0a7052025810c037), (55,0x32f17e438812e06002b815804f01f00c004c021), (67,0xd5e0fe06002000e206c032014009e04101f00f0070030), (141,0x3c01d00e606f03441900c005c02b81580a4050027c1340980488238118084), (162,0xdda0f007003701980c80628254102041), (176,0x32e071426c0ba05b01d8082016)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf80d08073e039e01d380da8074e0406073480e8c35b41d3501cf80d08073e0c8a01cf83208073e0af601cf82c28073e199601cf86a88073e157201cf82ae835b2039b01a100e6c3854039b0d4100e6c1914039b064100e6c15ec039b058500e6c0e64039b03a700e6c061c039b0ccb00e6c3544039b0ab900e6c15741ad901ad8020806b607ba01ad8321806b60c8a01ad8135806b603b201ad8137806b600c201ad80ea806b61c2a01ad86e2806b61a8201ad84c2806b60c8201ad831f806b60b1201ad81c8806b60af601ad82c2806b60b0201ad81cb806b6001a01ad81cc806b6033201ad80e6806b6035a01cf81d38073e1bca01cf83178073e0c6601cf831b8073e130201cf802c83562039b01d900e6c15ec039b058500e6c08f4039b02ef00e6c0bb4039b0ccb00e6c297c039b0ab900e6c1574039b052b00e6c14bc039b0d6b00e6c1d3c039b0bdb00e6c0714039b01ed0036406b61c2a01ad87ea806b60c6201ad831a806b60d2601ad8496806b60c7e01ad8275806b6130a01ad86b0806b61a5a01ad81d9806b602e601ad863d806b6035a01cd8317807360c6601cd831b8073611c601cd80ad8073605ca01ae80d6c3854035b0c7b00d6c0454035b00a500d6c344c035b0fd500d6c18c4035b0d4100d6c1894035b063f00d6c13ac035b06df00d6c2614035b0d6100d6c34b4035b064300d6c0ecc035b062b00d6c19e4035b067700d6c00ec035b061900d6c1474035b0d7b00d6c06b4039b066b00e6c1b64039b098100e6c244c039b0ffd00e6c1aac039b0ddd0327406b61c2a01ad86a0806b60c4a01ad833c806b60c8601ad8689806b60c5601ad833b806b6007601ad8313806b6166a01ad863d806b6025201ad808a806b6014201ad804f806b61faa01ad8318806b60c6a01ad8349806b6125a01ad831f806b609d601ad836f806b6130a01ad8696806b60c8201ad844d806b6073a01ad802e806b60d5e01ad81e3806b6038601ad80e6806b605ce01ad80d68073e128e063680e6c3854039b0fd500e6c18c4039b015b032e4070e0e0a01c384478070e09ce01c383f982ffa035b063100d6c18d4035b069300d6c0b94035b02e700d6c194c035b066f00d6c183c162d0199870a806661faa01998318806660c6a0199834980666125a019986a0806660c4a0199831f8066609d60199836f80666130a019986b0806661a5a019981d980666008a019980b980666030e019980d68066618f60199817280666033201c381738070e013a01c380508070e022a01c3859d8070e035e01c383178070e20be01c380aa8070e0c5601c3833c8070e129e01c384a38070e17f201c383378070e183601c3833a8070e0c6e01c386bd8070e162e01c388398070e112e01c385a98194a035f011500d7c18cc035f08e500d7c18dc035f06d900d7c259c035f098100d7c244c035f0ffd00d7c1a84035f0d010327401161c2a004586a08011605de004580db8011605da0045859d80116008a01af86f2806be1a7201af8317806be166a01af8319806be128e06368022c3854008b0fd50022c18c4008b06350022c1a4c008b0fad0022c31ec008b004500d7c18bc035f063300d7c18dc035f094700d7c300c035f098b05d7401161c2a004587ea801160c620045831a801160d26004587d68011618f60045805080116013a004586a0801160c4a0045836f801160c8a00458321801160c7e00458315801160cf2004584a7801161f1e004583138011612320045844d80116166a0045833b80116099e00458022806be128e01af85fc806be0cde01af84ad806be148a01af855d806be0c6e01af86bd806be031e01af85e3806be0ca601af8835806be0caa01af826c80152035b0e1500d6c3f54035b063100d6c18d4035b069300d6c24b4035b0d4100d6c1894035b063f00d6c13ac035b098500d6c3584035b0d2d00d6c0ecc035b017300d6c061c035b0c7b00d6c00d4035b012900d6c052c035b066b00d6c238c035b0b3b00d6c1b64035b098100d6c18cc035b091300d6c3ff4035b062f00d6c193c035b062b00d6c19e4035b0c4300d6c41c40ce9018781d38061e1bca018786488061e0c5e018781d18061e0c66018786ac8061e13020636801ac3854006b0fd5001ac18c4006b0635001ac1a4c006b092d001ac3504006b0625001ac18fc006b04eb001ac1b7c006b0985001ac190c006b03b3001ac056c006b0637001ac18cc006b062f001ac417c006b062b001ac19e4006b094f001ac189c006b0675001ac31ec006b009d001ac0284006b0115001ac226c006b0045001ac011c006b0003001ac194c006b02eb001ac19bc006b0185001ac27f4162d0003863d8000e022a0003804e8000e0dbe0003831f8000e00aa0003884f8000e0002000382698000e00060035801a8061e0d820187830782e3a030b069300c2c19bc030b0b3d00c2c225c162d017381ec805ce0ef60ce68028c18dc00a306330028c05b400a3005100aa4056e1c2a015b87ea8056e130a015b81d98056e1302015b80ad805ce025e01738175805ce18f6017384a3805ce18060173882f805ce13160bae80b6c3f5402db063100b6c189402db063700b6c197402db063300b6c18bc02db010300b6c18ac02db067900b6c389c0ce9015b831f8056e09d6015b86b08056e1a5a015b836c8056e12ce015b84c08056e1226015b80978056e0c9e015b863d8056e022a015b87fe8056e0d420d068073c0f0401cf0e150073c3f5401cf06310073c18d401cf06930073c24b401cf0d410073c1b7c01cf09850073c0e3401cf0a590073c039c02b7077f00adc339c02b70c7b00adc028402b7015500adc18cc02b708e500adc18dc02b7021b00adc3b9c1a3901558312805560c7e0155831780556129e006e8073c385401cf0fd50073c18c401cf06350073c1a4c01cf092d0073c18fc01cf04eb0073c1b7c01cf0d2d0073c191401cf03cb0073c3ed401cf0ab70073c39bc01cf00870073c260401cf09cf0073c2ffc01cf06370073c312c01cf06530073c42340859) (ReplayFast.packedGroup 3 0x6186048018613fa01848020c0ecc0083000d0020c3854008303990020c1604008305850020c15ec008305890020c010400c303dd0030c18fc00c306430030c191400c309850030c350400c30fd50030c371400c304eb0030c09ac00c301d90030c09bc00c306250030c18c400c306350030c1a4c00c3006100d6c06b4039b02e100e6c0b8c039b0fad00e6c0734039f0c7b00e7c0274039f00a100e7c0454039f01d100e7c1574039f0dd900e7c351c039f08b700e7c073c03a70d1d00e9c18dc03a7063300e9c18bc03a7105f00e9c18ac03a7067900e9c253c03a7066f00e9c19d403a70b1700e9c302403a709fd00c24073e0c8a01cf83208073e03a201cf82ae8073e186201cf81608073e1572))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7b00d6c0274035b00a100d6c0454035b006100d6c18cc035b063700d6c1b64035b098100d6c251c035b091300d6c008c035b0b3500d6c0084035b064f00d6c18f4035b03e700d6c280c11d1006187ea801860c620061831a801860d2600618312801860c7e006183178018620be00618315801860cf2006184a7801860cde0061833a80186162e) (ReplayFast.packedGroup 1 0xd6c3854035b0fd500d6c18c4035b063500d6c1a4c035b0fad00d6c18fc035b04eb00d6c3504035b098500d6c1914035b064300d6c061c035b))))
def a17 : List (Nat × Nat) := [(1,0x1cfcba41c407c03c0180098040013c09204101800bc05200a), (26,0x7101e00d106602b815009c04c024410004f02080c0042014), (32,0x6882b813e09b04a8244082021), (34,0x7101e20d106702f015c0aa05402901380980488228082021), (40,0x35817443880cc06002b81580a802780f8060021), (48,0xcbc5d10e205c025c12807803801800ae054027013008002800e0060021), (115,0x1c407d03d01e00e106e03381980c805e02b81580a804f824411e0500278104060021), (170,0x32f174438812e06002b81580a802780f8060021), (173,0x6b10e203c01a20cc04e026012204f02080c0042014), (182,0xd605d10e204b01980c005702b0150021), (185,0x73f07d03e01e80f006e02f0102041), (194,0x1abc2500f007001a80cc06001c00c0052026), (195,0x5d10e203c01800ae0540244082031), (204,0x3880fa07a03701a20ce05e02b81540a805202701300910450104042014), (214,0xe203f81e00e005702a01380980488140082021), (215,0x65f0a083e01e00c8040014009e03c01c00c8060014), (225,0x73f0bc05c02580f807802000ec068027813407803801800bc05a02a), (232,0x3880d4067828013e091)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e90022c06dc008b02ed0022c0114031f0fad00c7c2cec031f039b00c7c039c031f0c7b00c7c0274031f009f00c7c061c031f063700c7c05b4031f063300c7c194c031f03a300c7c18bc031f000f00c7c18ac031f0055033a4061e1c2a018784a38061e18060187882f8061e13160bae8073c385401cf0d410073c379401cf0d390073c18bc01cf0b350073c18cc01cf0947031b4010602e20041870a801061faa00418318801060c6a0041834980106125a004186a0801060c4a00418321801060c8a004181378010604d600418131801061b8a004184c2801060c820041831f80106008200e781d98039e001a00e781cc8039e030e00e780738063e1702018f86198063e031e019780da8065e05ce019781758065e061a0197818c8065e062e0197818a8065e1cde0197863d8065e013a019780cb806a60c0a01a9868e806a60c6e01a98335806a60c6601a98329806a6006a01a98317806a609ca01a98315806a60cf201a9802a819d2032f01a500cbc0ed4032f098500cbc1dec032f07c700cbc06c4032f06d500cbc169c032f0b2100cbc1784032f0197038f406960df601a582bc806960b0e01a583e3806960daa01a5865a8169a031f0e1500c7c3714031f000d00c7c35d4031f0d8700d64039e1c2a00e786a08039e030e00e780b88039e1faa00e783188039e0c6a00e783498039e125a00e783218039e0c8a00e781378039e03b200e781318039e1b8a00e785738039e130a00e7837d8039e0c8200e781d98039e001a00e781cc8039e0a4a00e780c78039e0af200e782c38039e0aca00e782988039e0a5a00e783c88039e0e9e00e7852c8039e01ce01a586b580696039e01a5873780696035a01a5863d8069605ce01a5817580696013e01a5808a8069602da01a580d9806960db201a584b380696130201a58489806960d4201a586838193a01cf0e150073c350401cf01870073c3f5401cf06310073c18d401cf06930073c24b401cf0dc50073c261401cf03b30073c003401cf03b50073c06d401cf02e70073c0bac01cf01990073c31ec01cf009f0073c06c401cf01b30073c0c0401cd01998673806660602017280c7c3854031f0d4100c7c061c031f017100c7c3f54031f063100c7c18d4031f069300c7c24b4031f064300c7c1914031f026f00c7c0764031f01d500c7c09ac031f026300c7c18fc031f04eb00c7c3714031f06df00c7c2614031f0d2d00c7c1904031f004100c7c0ecc031f000d00c7c063c0333057d00ccc091c033301c500ccc06d40333019900d2c024c034b0ce700d2c0c0402e5019980068066607660199870a806661b8a019980da8066605d6019986a0806660c4a01998573806661faa019984c2806660c7e019981cc80666013a0199804f80666034a0199839e80666061a0199818c80666062a019983bd80666033201a9868e806a609ca01a9831b806a60c6601a98329806a60c5e01a98315806a60cf201a9802a819d2034b000d00d2c0ecc034b0e1500d2c3714034b01b500d2c0bac034b02e700d2c3504034b018700d2c1914034b01ab00d2c0694035301a900e6c2914039b07a300e6c06cc039b05b70073406d61c2a01b586a0806d6030e01b587ea806d60c6201b5831a806d60d2601b587d6806d2038b063f00e2c1904038b004100e2c190c038b064500e2c098c038b026b00e2c0764038b026f00e2c05c4038b018f00e2c0924038b0e1500e2c3504038b018700e2c3f54038b063100e2c18d4038b069300e2c13ac038b0dc500e2c2b9c038b06df00e2c2614038b0d2d00e2c0e5c038b03b300e2c0034038b01c500e6c3eb4039b01ad00e6c31ec039b0d7500e6c1e0c039b009d00e6c0284039b00a500e6c0454039b03cd00e6c0184039b063300e6c18dc039b06d900e6c2604039b091300e6c26c4039b07e700e6c193c039b0d67071a407160c8201c5831f80716031e01c58123807160afa01c5870a807161a8201c580c3807161faa01c58318807160c6a01c583498071615ce01c584c2807160c8a01c581d980716001a01c581cc8071605ce01c58175807161b0e01c5839e80716035601c580d280716035201c58522807160f4601c58491807160bc201c587ff807161aaa01c5863d807160ed601c5804f8071601ce01b280c7c1494031f0e1500c7c3714031f0ae700c7c1bec031f064100c7c0ecc031f000d00c7c0e64031f058b00c7c063c038b0d6b00e2c0714039b01cf00e6c06b4039b02e700e64073e038a01cf86ba8073e069201cf81308073e20a2078280e6c2b9c039b02eb00e6c361c039b073d00e6c0694039b01a9005d4063e1c2a018f86a08063e030e018f87ea8063e0c62018f831a8063e0d26018f84968063e130a018f83228063e0766018f81da8063e0c0a018f82dd8063e19ce018f863d8063e031e01cd80da8073605ce01cd8175806c2036b0e1500dac31ec036b011500dac0284036b009d00dac0ed4036b063f00dac13ac036b0d4100dac2cec036b006100dac18cc036b0baf00dac18dc036b070f04a3406c6013e01b1870a806c61faa01b18318806c60c6a01b18349806c6125a01b18673806c61a8201b18394806c602da01b184c0806c6175a0d1c80c7c063c036307a300d8c06d41489017985d68260202e3064300b8c191402e3026f00b8c098c02e30e1500b8c371402e30ae700b8c261402e306fb00b8c190402e3063f00b8c010402e303b300b8c003402e3039900b8c068402e302e100b8c0b8c02e302dd00b8c0b6c02e301d100b8c05c402f3017900d8c06b40363031300d8c1cf40363025900d8c091c0363078300d8c2b5403630d7300d8c0ce40363060500d8c15a403630cb500d8c2bec0363072d03cc405e6130a0179837d805e60c82017982b0805e60b1e017980bc806c60b1601b18303806c6017601b180d882aca02e302e300b8c0b8402e301a100b8c385402e30dc500b8c191402e3064100b8c0ecc02e3000d00b8c0e6402e30c3100b8c2ae402e30d4700b8c0b0402e301eb00b8c06b402e3020300b8c05c40e69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45870a801161faa00458318801160c6a00458349801161a8200458312801160c7e00458275801161b8a0045836f80116130a00458696801160c860045832080116001a004581cc8011617220045811e8011605de004581768011601ce004587d68011616760045863d80116013e00458050801160252004580c3801160c6e0045832e801160c6600458329801160c5e0045882f8011600de00458081801160cf2004583378011600ba0045801d801160e1a0045838280116200e004582738220a008301710020c385400830fd50020c18c4008306350020c1a4c008306450020c0754008306430020c09ac008302630020c371400830d410020c18fc0083000d0020c0e3c008300410022c0bbc008b) (ReplayFast.packedGroup 2 0x17c3854005f0fd50017c18c4005f06350017c1a4c005f0d410017c1894005f06df0017c34b4005f06430017c18fc005f0c7b0017c027c005f00a10017c0454005f01870017c18dc005f06330017c18bc005f105f0017c01bc005f01030017c19e4005f0bf90017c19bc005f002f00c7c00ec031f0d7b00c7c2c5c031f06a3071b401161a4e))))
def a18 : List (Nat × Nat) := [(23,0x1c4078038015c0ac04e02601000500278104060021), (32,0x1c406882b815009f04d8244082021), (34,0x3880f1068833815c0a904f8244082021), (115,0x7101e20e005802b81380980488104062021), (184,0x1c4068833c15c09f04d8244082021), (188,0x6b10e205041fe0f007082000a8041), (195,0xd621c40a08380138098040013c082021), (204,0xe7e0fa07c03d01e00e106a82f0102041), (210,0x3880dc06c03541980c805e0294128084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d0017c3504005f06250017c18fc005f04eb0017c3714005f09850017c0104005f000d0017c0e64005f00590017c00bc006b02e1001ac0bac006b00cd001ac31ec006b005d001ac0274006b0d27001ac00d400c3066b0030c238c00c306d90030c260400c306330030c194c00c309130030c18bc00c3064f0030c18ac00c306790030c253c00c300ef0030c19d400c308990684400d605c20035802e800d61a4e0035870a800d61a820035802c800d618f60035808a800d605d600358173800d60c4a003587ea800d6130a0035831f800d6006a006182728018602e200618317801860c560061833c8018600c2017784a7805de1bce067480b8c18cc02e3063700b8c1b6402e3096700b8c260402e3091300b8c03ec0c9d00cd8573803360c8200cd831f8033619ce00cd873780336061a00cd86ae8033604b206088030c18ac00c30e150030c350400c300590030c18fc00c304eb0030c31ec00c3005d0030c027400c30d270030c00d400c3094f0030c19d400c304e50443400be1c2a002f8083800be1b8a002f81d9800be001a002f80178018605ba0061816d80332005f0e150017c3504005f00590017c3f54005f06310017c18d4005f06930017c3eb4005f0c7b0017c0454005f00a10017c0274005f063f0017c13ac005f002f0030c2cec00c30d270030c061c00c3006100b8c18dc0c6500cd8083803361c2a00cd86a08033600b200cd87ea803360c6200cd831a803360d2600cd87d68033618f600cd80ae80336025200cd804f803361b8a00cd84c2803360c8200cd802080336076600cd800680336073200cd839480336034200cd859380336062600cd80d6803361a4e00cd8011803360c6e00cd80b8803360c6600cd858b8033620be066e8011c3854004706d90011c251c004709130011c008c019b105f0066c0084019b064f0066c2394019b03e70066c03341fa10171870a805c61faa01718318805c60c6a017186a0805c60c4a0171831f805c609d60171836f805c60c860171831b805c60cba01718319805c60c5e01718081805c60cf20171834a805c614560b688083c0104020f000d0083c3854020f03990083c191c020f064b0083c3334020f0ba70083c418c020f01710083c0684020f02c50083c0b84020f02e30083c0b74020f02db0083c18ac020f0eef0083c1cdc020f0b270083c3cac020f0cf70083c4184020f03af0083c1a4c020f018f0083c056c020f062d0083c18a4020f08d10083c234c020f06250083c237c020f04eb0083c2b0c020f00930083c0084020f00a10083c3a24020f10390083c251c020f0bf90083c3c04020f010700bbc24cc02ef0e97070240106001a0041870a80106073200418020805de0c8e01778325805de199a017785d3805de20c601778162805de05c201778171805de05ba0177816d805de0c5601778777805de1e560177867b805de20c201778349805de02b6017780b8805de031e01778316805de0c5201778468805de0c4a0177846f805de158601778010805de1d120177881c805de128e017785fc805de0cde01778780805de020e0177874b805de1af601778386805de148201778803805de09ee01778701805de18e20177808a805de11aa01778049805de157a0177851b805de02ee0a5080c7c3854031f106100c7c3cac031f069300c7c056c031f0ba700c7c3334031f064700c7c0f6c031f039900c7c2a1c031f0e9100c7c1b64031f096700c7c2604031f094700c7c1a84031f091300c7c0084031f064f00c7c2b0c031f04f700c7c3a34031f062500c7c0454031f062900c7c1c54031f03af00c7c36ec14e101718006805c61c2a01718325805c605c201718171805c605ba0171816d805c620c201718795805c60d26017180ad805c620c6017185d3805c619ee01718323805c60732017185e0805c6177a01718744805c62072017184a3805c617f201718337805c61e0201718543805c61d2e017186bd805c60d4201718812805c60c5a01718089805c60c5201718468805c611be01718520805c61242017181d7805c61b760a3680adc3ecc02b70bc1067440106076600418006801061c2a00418320801060c860041832280106130a004187ea8010615ce004186e28010604c6004180ec8010604de00418318801060c6a0041834980106125a004180b8801060082015b86938056e008a015b80178056e00ba015b81ec8056e19ce015b87378056e1a7a015b86b58056e0c0a0198802ec385400bb0d41002ec016400bb03b3002ec00bc00bb02eb002ec0b9c00bb0fd5002ec18c400bb0625002ec18fc00bb04eb002ec1b7c00bb0643002ec31ec00bb009f002ec017402b7066b00adc238c02b708c500adc1b6402b7096700adc260402b7063300adc18bc02b7010300adc19e402b7069500adc1aac16d1005d870a801761a82005d802c8017618f6005d8094801760142005d804f801761faa005d8318801760c6a005d834980176125a005d8312801760c7e005d8275801760dbe005d84c2801761a5a005d8321801760c82005d80ad801761302005d85ff801760c6e005d832e801760c66005d8329801760c5e005d8037801760206005d833c8017600ba018f801d8063e1106018f827381c1202b70e1500adc350402b7005900adc31ec02b7011500adc3f5402b7063100adc189402b7015b00c7c18dc031f065d00c7c18cc031f062f00c7c040c031f088f033c4056e1c2a015b86a08056e00b2015b863d8056e0252015b808a8056e013e015b83128056e130a015b83218056e0c7e015b81d98056e0db2015b84b38056e02b6018f84898063e09d2018f83278063e0e16018f807d8063e0c5e018f80818063e0cf2018f834a838da01f70633007dc239401f708e1007dc340401f700ef007dc1a8401f700fb041040166074e005986f2801660c5e00598319801660c6e005984c08016600b20d588017c3854005f0fd50017c18c4005f06350017c1a4c005f0fad0017c2cec005f002f00c7c3264031f002300c7c0084031f03e700c7c38fc07d5) (ReplayFast.packedGroup 3 0x9f001ac061c006b0637001ac1974006b0653001ac1c14006b0887001ac0e84006b039d05f9400be001a002f81c7800be1c2a002f8083800be0c7e002f8321800be130a002f836f800be1a82002f87ea800be1b8a002f8318800be0c6a002f8349800be005e00358171800d605de00358174800d6036e00358176800d6008a0035859d800d61f5a00358073800d618f60035804e800d6014200358094800d6030e0035831b800d600a200358319800d60ca6003581d1800d60c5e0035882f800d6001e00358315800d6129e00358337800d60cea0035844d800d60e1a0035802a800d6008e00358803800d609aa003585ee82cf2005f0e150017c041c005f0fd50017c18c4005f06350017c1a4c005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x418317801060c660041831b801061ece004184a380106030e004184748010611d60041802b82d2a006b0235001ac3854006b0fd5001ac18c4006b0635001ac1a4c006b0fad001ac18fc006b04eb001ac3a8c006b0da3001ac2c04006b0d41001ac34b4006b03a5001ac18ac006b0d31001ac3abc006b0ebb001ac3adc006b0b41001ac0274006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3587ea800d60c620035831a800d60d26003587d6800d60c7e00358275800d61d46003586d1800d60dbe00358696800d605c600358174800d605da0035859d800d6006a) (ReplayFast.packedGroup 0 0xd61c2a))))))
def a19 : List (Nat × Nat) := [(17,0x6b10e205f82f00fe07c03801900ae04e0260082021), (23,0x1a20ae04f8244082021), (26,0x7101e20e006882bc1380980488238082021), (44,0xba21c40780244082031), (102,0xe7e1c407c03c01c20a004f8268102041), (125,0x1d58e0665f0b8033019008003c81c409e030), (173,0x37683c01c009c04c8204082021), (184,0x65f0b803e01e00cc064020009e030), (199,0xcba1c507c03c01c00cc06402b813e09c02080f0060021)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef86b5803be16d600ef862c83092018700010061c0e64018703dd0061c38540187064b0061c0684018707d30061c003401870bc90061c0f6c0187002f0061c0a5401870dc10061c0ebc01870ccd0061c18ac018710630061c3bbc018706170061c00d4018710350061c0a0401870fe30061c024c018701150061c02940187009f0061c027401870ac30061c0084018706470061c0a1401870c3b0061c09f401870b7b0061c089c01870d6d0061c310401870dd30061c35bc01870b050061c0e5c018700610061c0e1c018710930061c3164018703890061c35ac018702a10061c375c01870d690061c0f240187007b0061c18b4018708d50061c01d4018706290061c234c0187051d0061c2374018708890061c318c01870f330061c00ac018703cb0061c0ca4018710430061c37c41389007b84a3801ee0c6e007b8318801ee0ca6007b8642801ee0c6a007b861c801ee0d26007b858b819ba00eb062d003ac235400eb08af0469401860fa600618612801860ea60061841e80186057a00618652801860baa006185a2835a2006b01a1001ac1f4c006b0dc1001ac35b4006b0b7b001ac3104006b0791001ac05f4006b0b73001ac315c006b0c25001ac0af4006b02bb001ac2dac006b0ba5001ac06e4006b0d6b001ac1dd4006b0739001ac0764006b0c97001ac37440f7d002f8006800be1586002f8010800be128e002f85e4800be0002002f81cc800be07ba002f870a800be0c96002f80d0800be0fa6002f8831800be0c8e002f8780800be1e56002f8744800be150e002f874b800be0d26002f881c800be17f2002f8316800be0cde002f8499800be1af6002f8350800be005e003587be800d611a200358520800d6006a006180be801861766006183a9801860d7e006185d8801861ada00618294801860a8e006182eb801860ac6006182ee80186164e0061842181aba006b08d1001ac418c006b0629001ac237c006b0001001ac0e64006b03dd001ac3854006b064b001ac0684006b07d3001ac0034006b0b61001ac2374006b0791001ac0e1c006b1093001ac4164006b0c6f001ac21ac006b0d6d0593400be20c6002f8006800be1586002f8010800be128e002f8543800be0c5a002f8314800be11be002f8780800be1c2a002f8323800be1e56002f8349800be0cde002f85fc800be1af6002f8350800be1792002f8000800be0732002f81ee800be0c96002f80d0800be0fa6002f8666800be0c56002f8777800be07b6002f881a800be11ba002f8279800be09a2002f87db800be091a002f8061800be133e002f8415800be01e6002f8088800be075e002f8633800be1006002f86e0800be0742002f81ce800be052e0dac8000c003400030e150000c0e64000303b30000c00bc0003019f0000c00d4000306470000c192c00030ccd0000c418c000302c50000c0b84000302e30000c0b74000302db0000c18ac00030eef0000c3cac000310610000c1a4c000310350000c056c000310270000c017400030ac30000c008400030e890000c40e4000309470000c2fe40003066f0000c3c0400030a870000c3a5c00030d7b0000c1a840003062d0000c18a4000308df0000c2374000304d10000c3edc000304f30000c12340003099f0000c20ac000300f30000c0444000303af0000c1ff400030dbb0000c1cf4000300010030c234c00c301bb0030c06e400c306210030c01d400c3007b0030c3c9c00c308d50030c3c7c1dfd005d870a80176199a005d831580176204e005d8830801761e56005d83498017602b6005d8313801761dde005d8323801760732005d8312801760cea005d85a0801760c52005d8279801760c5a005d8543801762062005d8748801760db2005d84b3801761302005d84a3801760d42005d848980176177a005d8010801761efe005d8327801761eaa005d808a801760222005d85088017601e2005d81d7801760ffa005d8401801761b76005d839b801760e7a005d8259801761f12005d80ec801760376005d80dc801760c42005d8793835aa006b002f001ac067c006b03b3001ac0034006b0e15001ac18fc006b0641001ac1914006b0985001ac3504006b0b01001ac368c006b0ea3001ac3f54006b0dc5001ac18c4006b0635001ac1a4c006b092d001ac00d400bb02e7002ec0bbc00bb02e1002ec0bac00bb0059002ec015c00bb0fff002ec339c00bb0e6f002ec3c741ab90057870a8015e1a820057863d8015e022a0057802b801760cea005d8315801760c5e005d83198017602e208e2802bc385400af0c7b002bc04a400af0115002bc027c00af009d002bc3f5400af0631002bc18d400af0693002bc24b400af063f002bc13ac00af0b01002bc350400af0d2d002bc190c00af0641002bc011400af0633002bc194c00af062f002bc040c00af062b002bc134400af0887002bc0e7400af002b002bc011c00af06d9002bc245400af066b002bc197400af0d7b002bc34bc00af03a1002bc010c00af06c7002bc0f3400af0f7f002bc042c00af09a905ff4011e09a2004783218011e12260047858b8011e0c9e004780798011e132e0047843483ac2008b06370022c2384008b08e30022c1b64008b09670022c2604008b06f30022c244c008b09a90327400d61c2a003587ea800d60c620035831a800d60d260035831f800d609d600358751800d61b46003586a0800d60dbe003584c2800d61a5a003581d2800d60766003587d6800d6006a0045802c8011618f60045804e80116013e0045805180116022a0045809480116008200458319801160c6e0045836c8011612ca004584b3801161556004584c080116128e004580c38011612260045859a801160c9e004584748011611d60045861b8011601e20045876380116185e00458268801161cca0045849e8403200830fd50020c18c4008306350020c1a4c008306430020c18fc0083062f0020c417c008301030020c18ac00830bf90020c19bc008306750020c2d040083070d0020c2c5c008308a10020c265c008310070020c3ac40309) (ReplayFast.packedGroup 3 0xa3881a8028e04fa00a381428028e1fc600a3861d8028e012600a3804f8028e014600c380528030e022a00c380ae8030e018600ef8318803be14ca00ef849c803be190a00ef831a803be0cda00ef8359803be128a04a48061c0f24018703db0061c18b4018708d50061c0584018706290061c234c018709ff0061c146c018708dd0061c00ac01870a3f0061c058c018703cb0061c142401870a4d0061c318c018704c10820400be001a002f85e4800be0002002f81cc800be07ba002f870a800be0c96002f80d0800be0fa6002f8831800be07b6002f80178030e0c2e00c3814a8030e188200c385bd8030e1ada00c386e08030e006a00c386e98030e044e00c38061803be0e7200ef80dd803be0372))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa380d08028e07ba00a381ed8028e052600a386b68028e000200a380bf8028e0ea600a383088028e0fa600a3835f8028e0a8e00a3839c8028e037600a381c98028e164e00a388318028e158600a380108028e0fb200a386e08028e160a00a381d78028e071200a382a58028e071600a381d88028e11b200a384a38028e199a00a383158028e1dde) (ReplayFast.packedGroup 1 0xa380178028e0c2a00a3870a8028e0c9600a3814e8028e1ad200a381e48028e0c8e00a381688028e001a00a385e48028e0732))))
def a20 : List (Nat × Nat) := [(0,0xd104f8244082021), (23,0x174038a0f0070032013e0910400104060021), (26,0xf007203801a80d006783341900c506002b81580a004f8270132091), (32,0xcbc5d10e205e025812807c03c01c00c005602a013809804000e0060021), (34,0x6890bc05c02500f807803381980b704000dc060029), (35,0x7030e205e02580f8078020009203801800b4052027), (43,0x7101f00f006703301900af05602a011c0800280104060021), (46,0x174438a0f007003781980c805602a013e09c0470140082021), (48,0x3b81c80de068033c19a0c505d02a814009c04d824411c088), (58,0x65c0e284e81740b603d00f807801a), (61,0x197438a1700780380190080035018009e030), (81,0x2e807141e00e006382bc13e0910400104060021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4388318010e1b82004380218027601de009d87be8027602fe009d814f80276054a009d814e80276054e009d83a08027616c2009d85b1802760b0a009d80e480276108606ae8021c0004008703990021c0f7400870e150021c192c008701a10021c1f4c00870dc10021c0ebc0087003f0021c191c008700210021c0b24008702d10021c00bc008706250021c18a40087062d0021c18c4008710630021c33340087062b0021c19dc0087000d0021c3bbc008710350021c09f4008702850021c0a04008706750021c3e240087067b0021c02740087009f0021c0574008700c30021c16a400870e010021c05fc0087029b0021c0a74008702270021c1d4c00870d6b0021c35a40087038b0021c28fc008703cb0021c06340087035303c9400fe1c2a003f8323800fe0c96003f8010800fe05a2003f8167800fe005e003f8312800fe0c52003f8316800fe0002003f81cc800fe07ba003f80d0800fe0fa6003f8006800fe199a003f8315800fe20c6003f8777800fe174e003f81ed800fe0c22003f830b800fe052a003f85bd800fe01de003f86e0800fe044e003f881a800fe075e003f813e800fe050a003f8140800fe0ce2003f87c4800fe0cf6003f87f1800fe013a003f8052800fe0056003f8849800fe16d6003f8030800fe037207388015c136c00570ccd0015c18ac00570b410015c19d4005703dd0015c0f6c005702950015c185c0057064b0015c191c005702c90015c0b3c005706250015c18a40057062d0015c18c4005706350015c19dc005701a10015c1f4c00570c250015c062c005703870015c3164005707950015c3d8c005707fd0015c35ac005703970015c00ac007f0dd7001fc377c007f0043001fc38ac18f100218000800860732002181ee800861c2a00218325800860342002183e98008607b60021801f80086004200f1830b803c6052a00f18620803c61ada0d8a8010c385400430ccd0010c18ac0043002f0010c0e640043064b0010c00fc004310350010c19d4004304f30010c418c00430b410010c1894004306290010c18b4004306310010c18d4004306270010c0004004303dd0010c0684004307d30010c191c004303db0010c0034004300f30010c2924004302930010c16c4004306d90010c259c004309810010c251c004310310010c3a44004301a30010c244c004300c70010c2ef4004300210078c1a8401e303890078c193c01e30f550078c3dfc01e300f10083c1b04020f01110083c1ff4020f04b30401403ce1c2a00f38666803ce0c5600f38017803ce073200f38325803ce007e00f3881a803ce0cea00f38279803ce0c4a00f38314803ce0c5a00f38000803ce07ba00f380d0803ce0fa600f38006803ce20c600f38777803ce1ada00f386e0803ce075e00f38142803ce050200f38049803ce0cf600f380ae803ce018600f386c5803ce0b5200f380bf803ce0ea600f382a581afa018703c30061c185401870afd0061c32bc018709810061c399c128d003f8017800fe0c4a003f8314800fe0c5a003f8000800fe0732003f81ee800fe1c2a003f8325800fe0342003f83e9800fe07b6003f8006800fe01de003f8308800fe02fe003f8149800fe0ea6003f835f800fe1ada003f82a3800fe164e003f81ee800fe07b6003f8017800fe0c4a003f8314800fe0c5a003f8077800fe0526003f81cc800fe02fe003f87bc800fe152a003f86b5800fe0002003f870a800fe0c96003f80d0800fe0ea6003f8006800fe0c22003f83e9800fe0d7e003f82a3800fe0a92003f86e0800fe1ada003f830a800fe007e00c386b48030e056e00c3816c8030e1ae600c383df8030e0df200c28077c003401df0e150077c333401df062b0077c418c01df0eef0077c192c01df03dd0077c0f6c01df00010077c0e6401df00a30077c185c01df0295001a400fe1c2a003f8666800fe005e003f8312800fe0cf6003f8275800fe14e2003f833c800fe0c52003f8316800fe0c62003f8831800fe0c56003f833b800fe001a003f8777800fe0c96003f81ee800fe07b6003f8000800fe0732003f82eb800fe007e00ef8051803be052a00348051c2a1c0147018f0051c2ef4128d003f81e2800fe0bae003f831a800fe0002003f81cc800fe07ba003f870a800fe0c96003f80d0800fe0fa6003f8831800fe07b6003f8006800fe0c22003f80bf800fe0526003f87bc800fe0ea6003f835f800fe16c2003f86b6800fe1b82003f854a800fe0716003f82a5800fe0a92003f82a3800fe207e003f8191800fe05b2003f86b5800fe1f72003f82f6800fe0f7e003f8357800fe0df2003f82bf800fe0ae2003f81cd800fe04e2003f87b9800fe06aa003f86078347a005f00010017c0e64005f03dd0017c3854005f064b0017c0684005f07d30017c0034005f0ccd0017c18ac005f10630017c3bbc005f06470017c0f6c005f0ac30017c2f24005f00210017c00bc007f0615001fc1844007f017f001fc1f64007f0293001fc1d4c007f06bf001fc35b4007f0dc1001fc0e2c007f054b001fc1524007f0547001fc0ebc007f0b05001fc2c9c007f0739001fc06ec007f0d6b001fc028c007f02d9001fc362c007f0ff7001fc35cc007f0791001fc1efc007f06f9001fc030c007f0d69001fc0f14007f0323001fc17b4007f06af001fc15fc007f0571001fc0e6c007f0271001fc0d54007f1047001fc18b4007f0aeb001fc234c007f04eb001fc024c007f0f73001fc027c007f0115001fc1424007f07ff001fc2324007f003f0077c195c01df06a90077c223c180d00c3870a8030e0be600c382fc8030e127600c383b38030e178200c382cf8030e0f5e00c381388030e0aea077c8051c38540147064b0051c0f74014703db0051c00bc014702930051c35b4014701a10051c0e64014700010051c003401470bc90051c05fc014707530051c1844014707d30051c1afc014705470051c2c9c014705290051c1f64014710630051c0a940147029d0051c0a9c014700a30061c3df4018707910061c210c018707410061c16140d5d) (ReplayFast.packedGroup 3 0x5d833d801761f12005d8275801761b8e005d81d78024a00870d6d0021c18a400870c310021c36d4008706710021c0ebc008702810021c38740cf1003f86b6800fe0342003f83e9800fe0536003f814f800fe0552003f8636800fe1ad6003f85af82daa0043002f0010c1894004306290010c18b40043000d0010c385400430ccd0010c18ac004310630010c3bbc0043064b0010c0684004306470010c0f74004303db0010c0e6400430021001fc0b3c007f003f0021c010c00bb0a49002ec0a4c00bb0981002ec251c00bb00a3002ec031c00bb1035002e4010e007e004380108010e005e004383128010e0c52004383168010e0002004381cc8010e07ba0043870a8010e0c96004380d08010e0fa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2183e980086001a00218831800861dde002185d3800860c8e00218017800860c4a0021833b800860c5200218316800860c620021831a800860d26002180108017620be005d84a380176166e005d85fc801760cde005d853d8017614fe005d86bd801761376005d858b801760d42005d855d8017618d6005d85e380176022a005d8089801760086) (ReplayFast.packedGroup 1 0x861c2a00218666800860c5600218313800860002002181cc8008607ba00218325800860342))))
def a21 : List (Nat × Nat) := [(16,0x1c5078038013e0910400104060021), (21,0x5d10e284e82500fe078034019a0c706002c41580aa054028013e09c048822c07c03c01d80e006e030), (31,0x6a034019e0cc064831c18a0a004f8270130091), (33,0x7563819978c6c5f92aa04b81a80cf05b828013e084032013c060004), (97,0x32e87142fc0fe07803941c00cc042020007c037)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x1270093004fc2374013f08d1004fc2974013f009f0050c0284014b00a50077c134401df0f9d0077c275401df09830077c3e9c0d81009d85778027609e6009d811e8237200770947001dc38540077064b001dc35b400770069001dc008400770001001dc0e64007703dd001dc0684007707d3001dc2e9c00770ccd001dc191c0077000d001dc18c400770bbf001dc29ec00770a7f001dc299400770635001dc0e9c0077023d001dc1a4c00770bf9001dc19bc00770d7b001dc244c0077009d001dc00ec01df04f30077c3f8c01df0f3f0077c237401df0acb0077c30c401df0d030077c2f0401df00430077c10cc01df063d0077c18ec01df015707c6402760c62009d831a802760d26009d8337802761226009d8386802761c2a009d8325802760042009d84a38027615fa009d86be802760732009d803480276177e009d811a802760002009d81ee802760342009d83e9802761b82009d86b68027620c6009d80068027607b2009d87d1802761d4e009d813f80276013a00ef873e803be176a00ef8543803be188200ef816c803be018e00ef86b5803be014600ef86b4803be108e00ef8652803be18b207528063c1664018f0a5b0063c16241ce1003b84a3800ee15fa003b853f800ee0c62003b831a800ee0d26003b8337800ee0cc6003b8489800ee0e1a003b85fc800ee1af6003b8532800ee0cbe003b870a800ee0c96003b8010800ee1afa003b8831800ee0002003b81cc800ee07ba003b80d0800ee0fa6003b8034800ee1b82003b85df800ee160a003b811a800ee047a003b81d3800ee075e003b86b6800ee001a003b8666800ee0c56003b8777800ee174e003b8323800ee0126003b804f800ee014a003b80a5800ee00e6003b8753800ee04fe003b8681800ee028e003b8338800ee013a003b831d800ee1416003b832c800ee0146003b82d7800ee0376003b8463800ee0e72003b809c800ee072e003b8457800ee0dda003b801d823b2014705db0051c0f74014701a10051c1f4c01470dc10051c09fc01470d7d0051c35b401470d6b0051c0acc014703570051c0b64014700a30063c1844018f032706514028e1ada00a380d08028e0fa600a387dc8028e0ece00a380d18028e03ae0784804ec3854013b064b004ec0084013b0afd004ec35f4013b0d6d004ec01a4013b0001004ec0e64013b03dd004ec0684013b07d3004ec0034013b0bc1004ec0db4013b0085004ec35ac013b0351004ec2d74013b0717004ec3ea4013b05ef004ec17a4013b05a9004ec3ee4013b017f03ac4021615fa008580dd80216174a0085839c802160aa2008582a78021605b20085814d802160542008585438021618420d688039c385400e7064b0039c0e6400e70dc10039c0ebc00e700930039c057400e709470039c2bf400e70a7f0039c18c400e706350039c1a4c00e7066f0039c198c00e709130039c2fe400e70d7b0039c299400e708d90039c35b400e706470039c1a4400e709430039c1fac00e709b50039c0f5400e703d30039c01cc010b066d0042c247c010b01bb0042c2e94010b0b650042c04cc010b013b0042c1ce4010b05510042c153c010b0a870042c18ec010b06590042c0ca40f2500738489801ce18ba0073808c801ce0c76007385e08193a00d300210034c385400d30ccd0034c18ac00d306270034c000400d303990034c0f7400d3064b0034c068400d307d30034c003400d310630034c3bbc00d30ba70034c191c00d30bc90034c417c00d30b370034c189400d306770034c251c00d306290034c18b400d306310034c2bf400d30a7b0034c29fc00d30a650034c18d400d30d7d0034c1a4c00d30bf90034c375400d3066f0034c35ec00d303af0034c26ec00d309130034c2aec00d30bc70034c009400d3002f0034c3cc400d30e410034c19d400d307150034c028400d3015d0034c010c00d30af30034c19ec00d306790034c09f400d302850034c19c400d3063d0034c1a4400d309430760400be047a0b9e8012c1894004b06290012c18b4004b06310012c18d4004b06930012c19bc004b070d0012c0f74004b01a10012c1f4c004b09470012c2bf4004b0d7d0012c3754004b03af0012c2fe4004b0d7b0012c29fc004b062b0012c2e9c004b03d90012c3e8c004b0ea70012c0a14004b027f0012c340c004b06790012c19c4004b067b0012c2b7c004b0c610012c19d4004b023d06df400861c2a00218666800860c5600218313800860002002181cc8008607ba00218325800860342002183e98008620c6002185d3800860c8e0021800680086005e002180108009607b200258012801a6010a006984a3801a6013a006985e4801a6166e00698312801a60cee006986b6801a60c5200698316801a60c620069857e801a614f60069853f801a60c6a00698349801a617f200698337801a61f660069873c801a61af6006984dd801a6186a00698142801a604fe00698681801a615760069833c801a60ce20069833d801a6178e0069801d801a61c3a00698050801a600d20073803983fca013b002f004ec0084013b0025004ec0004013b0399004ec0f74013b0e15004ec192c013b01a1004ec1f4c013b1063004ec0034013b015b004ec1a4c013b08f3004ec29f4013b0a8d004ec2324013b0dc1004ec18e4013b005d004ec0a14013b009d0051c18440069009d853e802760c96009d86b98027607ba009d80d0802760fa6009d8546802761b82009d8142802761ada009d87958027602fe009d83a9802760d7e009d82a5802760a52009d82a380276164e009d87dc802761efa009d85b08027605b2009d83a080276207e009d8153802760b0a009d842181e8200bb0e6f002ec2f041b71002f870a800be199a002f8315800be0c96002f80d0800be20c6002f81ee800be0002002f8006800be0732002f81d3800be1936002f85e2800be005e005d83ec8017602fa10268017c3854005f0ccd0017c18ac005f10630017c2f24005f10610017c06041c81
def a22 : List (Nat × Nat) := [(16,0x7141e00e004f8244082021), (18,0x31b174438a0f107003501a00cf050027c122081030013c08202d), (23,0xf1072035019e0c50548280122084), (29,0x65d0e283801a809f0488180082021), (46,0x39f83f81e009c04c8204082021), (52,0x7141c009f04c0244082021), (57,0xcba1c507703801a809f04e026411c08404001fc0c004101e00e0060021), (66,0x358197438a0ff07e83b81bc0d7068033c14009f04e026411c084), (73,0x65c31a17e0ba00c005d02b81580a804001fc0f404f02080f807803b01c00c005a01d), (78,0x2fc03c41a009f0488238082039), (81,0x38a0ff07e03c41d60e407003581a80d006782b81580a004f8270132091), (99,0x4001f20d7063828013e099)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2136 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2136 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2136 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2136 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2136 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2136 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2136 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2136 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2136 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2136 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2136 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2136 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2136 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2136 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2136 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2136 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2136 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2136 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2136 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2136 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2136 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2136 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2136 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2136 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2136 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2136 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2136 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2136 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2136 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2136 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2136 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2136 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2136 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2136 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2136 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2136 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2136 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2136 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2136 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2136 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2136 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2136 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2136 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2136 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2136 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2136 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2136 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2136 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2136 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2136 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2136 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2136 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2136 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2136 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2136 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2136 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2136 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2136 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2136 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2136 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2136 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2136 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2136 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2136 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2136 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2136 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2136 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2136 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2136 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2136 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2136 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2136 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2136 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2136 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2136 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2136 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2136 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2136 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2136 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2136 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2136 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2136 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2136 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2136 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2136 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2136 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2136 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2136 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2136 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2136 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2136 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2136 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2136 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2136 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2136 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2136 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2136 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2136 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2136 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2136 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2136 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2136 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2136 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2136 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2136 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2136 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2136 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2136 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2136 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2136 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2136 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2136 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2136 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2136 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2136 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2136 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2136 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2136 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2136 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2136 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2136 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2136 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2136 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2136 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2136 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2136 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2136 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2136 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2136 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2136 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2136 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2136 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2136 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2136 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2136 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2136 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2136 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2136 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2136 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2136 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2136 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2136 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2136 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2136 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2136 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2136 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2136 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2136 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2136 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2136 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2136 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2136 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2136 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2136 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2136 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2136 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2136 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2136 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2136 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2136 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2136 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2136 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2136 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2136 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2136 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2136 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2136 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2136 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2136 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2136 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2136 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2136 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 34, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2136 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11042) : outRef i%2≠0 → outRef i/2<2136 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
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
      · by_cases he21_32 : i<2048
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
          · by_cases he26_29 : i<1856
            · by_cases he26_27 : i<1728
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
        · by_cases he32_37 : i<2368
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
          · by_cases he37_40 : i<2560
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
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
        · by_cases he53_58 : i<3712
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
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
          · by_cases he58_61 : i<3904
            · by_cases he58_59 : i<3776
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
      · by_cases he64_75 : i<4800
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
          · by_cases he69_72 : i<4608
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
        · by_cases he75_80 : i<5120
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
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
          · by_cases he80_83 : i<5312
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
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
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
        · by_cases he96_101 : i<6464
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
          · by_cases he101_104 : i<6656
            · by_cases he101_102 : i<6528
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
            · by_cases he104_105 : i<6720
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
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
          · by_cases he112_115 : i<7360
            · by_cases he112_113 : i<7232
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
            · by_cases he115_116 : i<7424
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
        · by_cases he118_123 : i<7872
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
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
          · by_cases he123_126 : i<8064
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
    · by_cases he129_151 : i<9664
      · by_cases he129_140 : i<8960
        · by_cases he129_134 : i<8576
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
          · by_cases he134_137 : i<8768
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
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_148 : i<9472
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
      · by_cases he151_162 : i<10368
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
        · by_cases he162_167 : i<10688
          · by_cases he162_164 : i<10496
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11042 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11042 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11042 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11042 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11042 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11042 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11042 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11042 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11042 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11042 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11042 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11042 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11042 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11042 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11042 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11042 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11042 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11042 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11042 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11042 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11042 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11042 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11042 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11042 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11042 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11042 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11042 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11042 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11042 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11042 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<11042 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<11042 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<11042 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 24, newAt (2112+i.val)<11042 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2136) : newAt i<11042 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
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
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
